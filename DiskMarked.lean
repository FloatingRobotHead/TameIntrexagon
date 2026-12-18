module
public import FlatLoop
public import FlatDisk
public import FlatTriangles
public import FlatGraph
public import PLFace
public import CommonCells

/-!
# Marking the boundary of an embedded disk in a finite union of planes

Include tests for the individual boundary segments when triangulating the
image. The resulting barycentric charts are affine in the target coordinates.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Terminal
noncomputable section

theorem disk_marked {f : StandardDisk → R3} (cf : IsEmbedding f)
    (pl : FlatCover (range f) 2) (lines : FiniteHulls (range (f ∘ diskBoundary)) 2) :
    ∃ (D : FlatLoop diskBoundary) (v : D.V → R3),
      ∀ x : ↥D.K.points, f (D.e x) = ∑ i, x.val i • v i := by
  obtain ⟨P,fp,dp,cp⟩ := pl
  obtain ⟨L,fl,dl,cl⟩ := lines.lines
  obtain ⟨dense,op⟩ := disk_regular cf fp fl dp dl cp cl
  have cm := isCompact_range cf.continuous
  obtain ⟨I,inst,test,tests⟩ := flat_tests fp fl
  have sat := saturated_of_regular cm.isClosed dense op tests
  obtain ⟨J,inst',p,hp⟩ := union_tests lines.forget
  let A : FiniteCells R3 (I ⊕ J) :=
    { test := Sum.elim test p
      region := range f
      compact := cm
      saturated := fun x hx y pos neg => sat x hx y (fun i => pos (.inl i)) (fun i => neg (.inl i)) }
  have mark : ∀ x ∈ range (f ∘ diskBoundary), ∀ y,
      A.label x ⊆ A.label y → y ∈ range (f ∘ diskBoundary) :=
    fun x hx y h => hp x hx y (fun j => (A.sub_iff.mp h).1 (.inr j))
  letI : Fintype A.V := A.vertices
  let r : ↥A.K.points ≃ₜ ↥(range f) :=
    A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  let e := r.trans cf.toHomeomorph.symm
  have eq (x : ↥A.K.points) : f (e x) = A.point x.val :=
    congrArg Subtype.val (cf.toHomeomorph.apply_symm_apply (r x))
  have mem (x : ↥A.K.points) : e x ∈ range diskBoundary ↔ A.point x.val ∈ range (f ∘ diskBoundary) := by
    rw [← eq,range_comp]
    exact (cf.injective.mem_set_image).symm
  refine ⟨⟨A.V,A.K,e,A.vertex_used,?_,?_⟩,A.center,eq⟩
  · exact ⟨{i | A.center i ∈ range (f ∘ diskBoundary)},
      fun x => (mem x).trans (A.point_marked_iff mark x.property)⟩
  · exact fun x hx => A.cover_dim lines mark x.property ((mem x).mp hx)

namespace FlatLoop
variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem form_chart {f : StandardDisk → R3} {v : D.V → R3}
    (lin : ∀ x : ↥D.K.points, f (D.e x) = ∑ i, x.val i • v i)
    [DecidableEq D.V] (t : Overlap D.star 3) {a b c : D.V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    ∃ t : Simplicial.Chart D.mark a b c, SimplexForm (f ∘ t.f) := by
  obtain ⟨x,hx⟩ := t.property.2
  let u (w : Simplex) (i : D.V) :=
    (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
    (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0)
  have outside (w : Simplex) (i : D.V) (h : i ∉ ({a,b,c} : Set D.V)) : u w i = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
    simp [u,h.1,h.2.1,h.2.2]
  have mem (w : Simplex) : u w ∈ D.K.points := by
    apply D.K.face _ (D.e.symm x).property
    · intro i
      obtain ⟨m,n,k⟩ := w.property
      unfold u
      split <;> split <;> split <;> linarith
    · simp [u,Finset.sum_add_distrib]
      ring
    intro i h
    apply outside
    intro hi
    exact ((D.in_star_iff x i).mp (hx i (by simpa [eq] using hi))) h
  let g : Simplex → ↥D.K.points := fun w => ⟨u w,mem w⟩
  have cont : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    simp only [u]
    split <;> split <;> split <;> fun_prop
  have wa (w : Simplex) : u w a = 1 - (w.val.1 + w.val.2) := by simp [u,ab,ac]
  have wb (w : Simplex) : u w b = w.val.1 := by simp [u,ab.symm,bc]
  have wc (w : Simplex) : u w c = w.val.2 := by simp [u,ac.symm,bc.symm]
  have inject : Injective g := by
    intro w z h
    have k : u w = u z := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (by rw [← wb,k,wb]) (by rw [← wc,k,wc]))
  letI : CompactSpace Simplex := isCompact_univ_iff.mp (HalfSquare.tri_right.surjective.range_eq ▸
    isCompact_range HalfSquare.tri_cont)
  let map := D.e ∘ g
  have emb : IsEmbedding map := D.e.isEmbedding.comp (cont.isClosedEmbedding inject).isEmbedding
  have label (w : Simplex) (i : D.V) :
      i ∈ D.mark (map w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    change D.e (g w) ∈ D.star i ↔ _
    rw [D.in_star_iff,D.e.symm_apply_apply]
    change u w i ≠ 0 ↔ _
    by_cases ia : i = a
    · subst i
      rw [wa,ne_eq,sub_eq_zero,eq_comm]
      simp [ab,ac]
    by_cases ib : i = b
    · subst i
      simp [wb,ab.symm,bc]
    by_cases ic : i = c
    · subst i
      simp [wc,ac.symm,bc.symm]
    simp [u,ia,ib,ic]
  have form : SimplexForm (f ∘ map) := by
    let d (z : Plane) : R3 := (1-(z.1+z.2)) • v a + z.1 • v b + z.2 • v c
    refine ⟨d,?_,?_⟩
    · have h (A B C : ℝ) : FiniteAffine slab (fun z => (1-(z.1+z.2))*A + z.1*B + z.2*C) := by
        apply (FiniteAffine.affine slab A (B-A) (C-A)).congr
        intro z _
        ring
      exact ⟨h (v a).1 (v b).1 (v c).1,h (v a).2.1 (v b).2.1 (v c).2.1,
        h (v a).2.2 (v b).2.2 (v c).2.2⟩
    intro w
    change d w.val = f (D.e (g w))
    rw [lin]
    change d w.val = ∑ i, u w i • v i
    simp [u,d,add_smul,Finset.sum_add_distrib,ite_smul]
  refine ⟨⟨ab,ac,bc,map,emb,?_,label⟩,form⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨D.mark_nonempty _,fun i hi => ?_⟩
    exact ((label w i).mp hi).imp And.left (fun h => h.imp And.left And.left)
  intro y hy
  have sub : D.mark y ⊆ {a,b,c} := hy.2
  let z := D.e.symm y
  have out (i : D.V) (h : i ∉ ({a,b,c} : Set D.V)) : z.val i = 0 :=
    by_contra fun ne => h (sub ((D.in_star_iff y i).mpr ne))
  have sum : z.val a + (z.val b + z.val c) = 1 := by
    have e : ∑ i ∈ ({a,b,c} : Finset D.V), z.val i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => out i (by simpa using h))).trans
        (D.K.total _ z.property)
    simpa [ab,ac,bc] using e
  have nn := D.K.nonneg _ z.property
  let w : Simplex := ⟨(z.val b,z.val c),nn b,nn c,by
    change z.val b + z.val c ≤ 1
    linarith [nn a]⟩
  have val : g w = z := by
    apply Subtype.ext
    funext i
    change u w i = z.val i
    by_cases ia : i = a
    · rw [ia,wa]
      change 1 - (z.val b + z.val c) = z.val a
      linarith
    by_cases ib : i = b
    · rw [ib,wb]
    by_cases ic : i = c
    · rw [ic,wc]
    have miss : i ∉ ({a,b,c} : Set D.V) := by simp [ia,ib,ic]
    rw [outside _ _ miss,out _ miss]
  exact ⟨w,(congrArg D.e val).trans (D.e.apply_symm_apply y)⟩

end FlatLoop
end
end WeakSakuma
end
