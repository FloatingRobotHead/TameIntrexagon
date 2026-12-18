module
public import VertexLink
public import DiskMarked

/-!
# Affine charts on the face opposite a vertex

The three vertices of an overlap in the link lie in a common tetrahedron
with the chosen vertex. Realize their closed triangle by barycentric
coordinates, then restrict its codomain to the opposite face.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {m : ℤ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

private theorem projected_chart {v : D.V → R3}
    (lin : ∀ x : ↥D.K.points, P.e (H.r.q (D.e x)) = ∑ i, x.val i • v i)
    {a b c : D.V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : H.B.X) (hx : ∀ i ∈ ({a,b,c} : Set D.V), x ∈ D.star i) :
    ∃ t : Simplicial.Chart D.mark a b c, SimplexForm (P.e ∘ H.r.q ∘ t.f) := by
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
    exact ((D.in_star_iff x i).mp (hx i hi)) h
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
  have form : SimplexForm (P.e ∘ H.r.q ∘ map) := by
    let d (z : Plane) : R3 := (1-(z.1+z.2)) • v a + z.1 • v b + z.2 • v c
    refine ⟨d,?_,?_⟩
    · have h (A B C : ℝ) : FiniteAffine slab (fun z => (1-(z.1+z.2))*A + z.1*B + z.2*C) := by
        apply (FiniteAffine.affine slab A (B-A) (C-A)).congr
        intro z _
        ring
      exact ⟨h (v a).1 (v b).1 (v c).1,h (v a).2.1 (v b).2.1 (v c).2.1,
        h (v a).2.2 (v b).2.2 (v c).2.2⟩
    intro w
    change d w.val = P.e (H.r.q (D.e (g w)))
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

theorem vertex_chart (cf : Continuous F) (ad : P.Adapted m)
    (v : D.V) [DecidableEq (D.Neighbor v)]
    (t : Overlap (LinkLower.cover (linkFamily D.star v)) 3) {a b c : D.Neighbor v}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    ∃ t : Simplicial.Chart (D.linkMark v) a b c, SimplexForm (D.linkProjection v ∘ t.f) := by
  let p : D.Neighbor v → D.V := fun i => i.val.val
  have pinj : Injective p := fun _ _ h => Subtype.ext (Subtype.ext h)
  obtain ⟨x,hx⟩ := t.property.2
  have xa := hx a (by simp [eq])
  have xb := hx b (by simp [eq])
  have xc := hx c (by simp [eq])
  have nodes : ∀ i ∈ ({p a,p b,p c} : Set D.V), x ∈ D.star i := by
    intro i hi
    rcases hi with rfl|rfl|h
    · exact xa.2
    · exact xb.2
    · change i = p c at h
      exact h.symm ▸ xc.2
  obtain ⟨u,lin⟩ := (D.project_cells cf ad).1
  obtain ⟨ch,form⟩ := D.projected_chart lin (pinj.ne ab) (pinj.ne ac) (pinj.ne bc) x nodes
  have opp (w : Simplex) : ch.f w ∈ D.opposite v := by
    refine ⟨⟨x,xa.1,fun i hi => nodes i ((ch.mem w).2 hi)⟩,?_⟩
    intro hv
    have h : v ∈ ({p a,p b,p c} : Set D.V) := (ch.mem w).2 hv
    simp only [mem_insert_iff,mem_singleton_iff] at h
    exact h.elim (Ne.symm a.val.property)
      (fun h => h.elim (Ne.symm b.val.property) (Ne.symm c.val.property))
  let g : Simplex → ↥(D.opposite v) := fun w => ⟨ch.f w,opp w⟩
  have emb : IsEmbedding g := by
    letI : CompactSpace Simplex := isCompact_univ_iff.mp (HalfSquare.tri_right.surjective.range_eq ▸
      isCompact_range HalfSquare.tri_cont)
    have cont : Continuous g := ch.emb.continuous.subtype_mk _
    exact (cont.isClosedEmbedding (fun _ _ h => ch.emb.injective (congrArg Subtype.val h))).isEmbedding
  have labels (w : Simplex) (i : D.Neighbor v) :
      i ∈ D.linkMark v (g w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    change p i ∈ D.mark (ch.f w) ↔ _
    rw [ch.labels,pinj.eq_iff,pinj.eq_iff,pinj.eq_iff]
  refine ⟨⟨ab,ac,bc,g,emb,?_,labels⟩,form⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,rfl⟩
    obtain ⟨i,hi⟩ := D.mark_nonempty (g w).val
    obtain ⟨j,hj⟩ := D.neighbor_of_mem v (x := g w) hi
    refine ⟨⟨j,?_⟩,fun i hi => ?_⟩
    · change (g w).val ∈ D.star j.val.val
      rw [hj]
      exact hi
    exact ((labels w i).mp hi).imp And.left (fun h => h.imp And.left And.left)
  intro y hy
  have mem : y.val ∈ range ch.f := by
    rw [ch.image]
    refine ⟨D.mark_nonempty _,fun i hi => ?_⟩
    obtain ⟨j,rfl⟩ := D.neighbor_of_mem v (x := y) hi
    have h : j ∈ ({a,b,c} : Set (D.Neighbor v)) := hy.2 hi
    simp only [mem_insert_iff,mem_singleton_iff] at h ⊢
    exact h.imp (congrArg p) (fun e => e.imp (congrArg p) (congrArg p))
  obtain ⟨w,hw⟩ := mem
  exact ⟨w,Subtype.ext hw⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
