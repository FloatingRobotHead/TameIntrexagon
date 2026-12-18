module
public import VertexInj
public import Pyramid
public import PeakModel

/-!
# Marked arcs in a vertex pyramid

Away from the base, the cone coordinate of the tip is positive.
On the marked curve at most one other vertex can have a nonzero
coordinate. Thus the marked set consists of the tip and finitely
many radial segments when the tip is marked, and is empty otherwise.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal HalfSquare
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

private theorem marked_ray_iff {W : Set D.V}
    (mark : ∀ y, D.e y ∈ range H.curve ↔ ∀ i, y.val i ≠ 0 → i ∈ W)
    (v : D.V) (x : ↥(D.opposite v)) (t : I) (endpt : t.val ≠ 1) :
    D.starRay v x.val x.property.1 t ∈ range H.curve ↔
      v ∈ W ∧ (t.val = 0 ∨ x.val ∈ range H.curve ∩ range D.starTip) := by
  let y := D.starRay v x.val x.property.1 t
  have mem (z : H.B.X) : z ∈ range H.curve ↔
      ∀ i, (D.e.symm z).val i ≠ 0 → i ∈ W := by
    simpa only [D.e.apply_symm_apply] using mark (D.e.symm z)
  have zero : (D.e.symm x.val).val v = 0 :=
    of_not_not ((D.in_star_iff x.val v).not.mp x.property.2)
  have tip : (D.e.symm y).val v ≠ 0 := by
    simp only [y,starRay_coord,zero,mul_zero,add_zero,ite_true,mul_one]
    exact sub_ne_zero.mpr endpt.symm
  have other (i) (hi : (D.e.symm x.val).val i ≠ 0) (ne : t.val ≠ 0) :
      (D.e.symm y).val i ≠ 0 := by
    have diff : i ≠ v := fun e => hi (e.symm ▸ zero)
    simp only [y,starRay_coord,if_neg diff,mul_zero,zero_add]
    exact mul_ne_zero ne hi
  constructor
  · intro hy
    have marked := (mem y).mp hy
    refine ⟨marked v tip,?_⟩
    by_cases ne : t.val = 0
    · exact .inl ne
    refine .inr ⟨(mem _).mpr (fun i hi => marked i (other i hi ne)),?_⟩
    obtain ⟨u,hu⟩ := D.K.star_exists D.e x.val
    have nz := (D.in_star_iff x.val u).mp hu
    have diff : v ≠ u := fun h => nz (h ▸ zero)
    have small := D.mdim (D.e.symm y) (by rw [D.e.apply_symm_apply]; exact hy)
    have inc : ({v,u} : Set D.V) ⊆ {i | (D.e.symm y).val i ≠ 0} :=
      insert_subset tip (singleton_subset_iff.mpr (other u nz ne))
    have eq := eq_of_subset_of_ncard_le inc (small.trans_eq (ncard_pair diff).symm)
    have off (i) (hi : i ≠ u) : (D.e.symm x.val).val i = 0 := by
      by_contra n
      have m : i ∈ ({v,u} : Set D.V) := eq.symm.subset (other i n ne)
      rcases m with rfl|h
      · exact n zero
      exact hi h
    have one : (D.e.symm x.val).val u = 1 := by
      have total := D.K.total _ (D.e.symm x.val).property
      rwa [Finset.sum_eq_single u (fun i _ hi => off i hi)
        (fun h => (h (Finset.mem_univ _)).elim)] at total
    refine ⟨u,D.e.symm.injective ?_⟩
    ext i
    by_cases h : i = u
    · simp [h,one]
    simp [h,off i h]
  rintro ⟨hv,hx⟩
  apply (mem y).mpr
  intro i hi
  by_cases eq : i = v
  · exact eq.symm ▸ hv
  simp only [y,starRay_coord,if_neg eq,mul_zero,zero_add] at hi
  rcases hx with h|h
  · exact (hi (by rw [h,zero_mul])).elim
  exact (mem x.val).mp h.1 i (right_ne_zero_of_mul hi)

theorem marked_rays (v : D.V) (b : Box → ↥(D.opposite v)) (inj : Injective b)
    (j : Peak → H.B.X)
    (cone : ∀ x t, j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t) :
    (∀ p : Peak, p.val.1 ≠ 1 → j p ∉ range H.curve) ∨
    ∃ R : Set Plane, R.Finite ∧ ∀ p : Peak, p.val.1 ≠ 1 → p.val.1 = ‖p.val.2‖ →
      (j p ∈ range H.curve ↔ ‖p.val.2‖ = 0 ∨ ∃ r ∈ R, p.val.2 = ‖p.val.2‖ • r) := by
  obtain ⟨W,mark⟩ := D.marked
  by_cases hv : v ∈ W
  swap
  · left
    intro p hp
    obtain ⟨x,t,rfl⟩ := cone_surj p
    rw [cone,D.marked_ray_iff mark v (b x) t hp]
    exact fun h => hv h.1
  let S := (Subtype.val ∘ b) ⁻¹' (range H.curve ∩ range D.starTip)
  have fin : S.Finite := ((finite_range D.starTip).inter_of_right _).preimage
    (Subtype.val_injective.comp inj).injOn
  refine .inr ⟨Subtype.val '' S,fin.image _,?_⟩
  intro p hp side
  obtain ⟨x,t,rfl⟩ := cone_surj p
  rw [cone,D.marked_ray_iff mark v (b x) t hp,← side,and_iff_right hv]
  change t.val = 0 ∨ x ∈ S ↔ t.val = 0 ∨
    ∃ r ∈ Subtype.val '' S, t.val • x.val = t.val • r
  by_cases h : t.val = 0
  · exact iff_of_true (.inl h) (.inl h)
  rw [or_iff_right h,or_iff_right h]
  refine ⟨fun hx => ⟨x.val,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rintro ⟨_,⟨u,hu,rfl⟩,e⟩
  exact (show x = u from Subtype.ext (smul_right_injective Plane h e)).symm ▸ hu

end
end WeakSakuma.Presentation.Rise.Triangulation
end
