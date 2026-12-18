module
public import SquarePL
public import Ambient

/-!
# From a square disk in a compact bicollar to an ambient unknot

The finite families of scalar affine formulas need not use a common
index. Taking their product gives affine maps on three-space that
ignore the transverse coordinate.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Radial Ambient
noncomputable section

theorem FiniteAffine.three {S : Set (ℝ × ℝ)} {d : ℝ × ℝ → R3}
    (h1 : FiniteAffine S (fun x => (d x).1))
    (h2 : FiniteAffine S (fun x => (d x).2.1))
    (h3 : FiniteAffine S (fun x => (d x).2.2)) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → R3) (A : ι → R3 →ₗ[ℝ] R3),
      ∀ x : R3, (x.1,x.2.1) ∈ S → ∃ i, d (x.1,x.2.1) = c i + A i x := by
  obtain ⟨I,hI,c₁,a₁,b₁,f₁⟩ := h1
  obtain ⟨K,hK,c₂,a₂,b₂,f₂⟩ := h2
  obtain ⟨L,hL,c₃,a₃,b₃,f₃⟩ := h3
  let l := fun a b : ℝ => a • p₁ + b • p₂
  refine ⟨I × K × L,inferInstance,fun i => (c₁ i.1,c₂ i.2.1,c₃ i.2.2),
    fun i => (l (a₁ i.1) (b₁ i.1)).prod
      ((l (a₂ i.2.1) (b₂ i.2.1)).prod (l (a₃ i.2.2) (b₃ i.2.2))),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := f₁ _ hx
  obtain ⟨j,hj⟩ := f₂ _ hx
  obtain ⟨k,hk⟩ := f₃ _ hx
  refine ⟨(i,j,k),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · rw [add_assoc] at hi
    exact hi
  · rw [add_assoc] at hj
    exact hj
  rw [add_assoc] at hk
  exact hk

/-- A finite-affine spanning disk with a compact bicollar gives the
ambient isotopy of the core. Only the central sheet is prescribed. -/
theorem core_bicollar_PL {F : Domain → R3} {d : ℝ × ℝ → R3}
    (h1 : FiniteAffine {x | ‖x‖ ≤ 1} (fun x => (d x).1))
    (h2 : FiniteAffine {x | ‖x‖ ≤ 1} (fun x => (d x).2.1))
    (h3 : FiniteAffine {x | ‖x‖ ≤ 1} (fun x => (d x).2.2))
    (bd : ∀ s, d (rim s) = F (s,0))
    {b : ℝ} (hb : 1 < b) {J : Cube b → R3} (hJ : IsEmbedding J)
    (inside : ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ ≤ 1 → J x ∈ interior (range J))
    (slab : ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ ≤ 1 →
      J x = d (x.val.1,x.val.2.1)) :
    AmbientIsotopic (core F) roundCircle := by
  have edge : core F = J '' {x | x.val ∈ flatSquare} := by
    ext y
    constructor
    · rintro ⟨⟨s,v⟩,hv,rfl⟩
      change v = 0 at hv
      subst v
      have m : flatRim s ∈ flatSquare := flatRim_range ▸ mem_range_self s
      have n : flatRim s ∈ Metric.closedBall (0 : R3) b := by
        rw [Metric.mem_closedBall,dist_zero_right,m.1]
        exact hb.le
      exact ⟨⟨_,n⟩,m,(slab _ m.2 m.1.le).trans (bd s)⟩
    rintro ⟨x,hx,rfl⟩
    change x.val ∈ flatSquare at hx
    have m := hx
    rw [← flatRim_range] at m
    obtain ⟨s,e⟩ := m
    refine ⟨(s,0),rfl,?_⟩
    rw [slab x hx.2 hx.1.le,← e,← bd]
    rfl
  obtain ⟨ι,hι,c,A,h⟩ := FiniteAffine.three (d := d) h1 h2 h3
  rw [edge]
  apply ambient_of_local_bicollar hb hJ inside c A
  intro x hz hx
  rw [slab x hz hx.le]
  apply h
  change ‖(x.val.1,x.val.2.1)‖ ≤ 1
  rw [Prod.norm_def]
  exact (max_le_max le_rfl (le_max_left _ _)).trans hx.le

end
end WeakSakuma
end
