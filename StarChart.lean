module
public import TetraStar

/-!
# Realizing each triangular overlap by a closed simplex

The point label is the set of vertex stars containing it. In a chosen
triangle the two simplex coordinates are recovered by evaluating the
barycentric coordinates at its second and third vertices.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Terminal
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

def mark (x : H.B.X) : Set D.V := {i | x ∈ D.star i}

theorem mark_nonempty (x : H.B.X) : (D.mark x).Nonempty := D.K.star_exists D.e x

theorem star_chart [DecidableEq D.V] (t : Overlap D.star 3) {a b c : D.V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    Nonempty (Simplicial.Chart D.mark a b c) := by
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
  refine ⟨⟨ab,ac,bc,map,emb,?_,label⟩⟩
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

end
end WeakSakuma.Presentation.Rise.Triangulation
end
