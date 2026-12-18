module

public import OneActive
public import TwoSides

@[expose] public section

/-!
# Simultaneous collinear exclusions

On a listed plane consider any two distinct frame positions on the rear
line. At least one has a planar neighborhood with both strict signs of
every lateral functional arbitrarily close to the contact. All exclusions
use one countable family of compact totally disconnected sets of rear keys.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Filter
noncomputable section

/-- Both sides of the line through X and the given contact are visited
in every neighborhood, with the curve locally in P. -/
def Straddles (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  t ∈ interior (K.curve ⁻¹' P) ∧
    ∀ F : Space →ₗ[ℝ] ℝ, F (K.curve t-X) = 0 → (∃ C ∈ P, F (C-X) ≠ 0) →
      ∀ U ∈ 𝓝 t, (∃ a ∈ U, K.curve a ∈ P ∧ F (K.curve a-X) < 0) ∧
        ∃ b ∈ U, K.curve b ∈ P ∧ 0 < F (K.curve b-X)

variable {K : Knot} {P : Set Space} {X : Space} {t : ℝ} {τ w : ℝ}

theorem Straddles.inactive (h : Straddles K P X t) : K.curve t ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff]
  exact fun a => a.2 h.1

theorem active_or_weak (cp : IsClosed P) (ht : K.curve t ∈ P)
    (fail : ¬ Straddles K P X t) : K.curve t ∈ K.activeImage P ∨ WeakPlaneSide K P X t := by
  by_cases interiorHit : t ∈ interior (K.curve ⁻¹' P)
  · right
    by_contra no
    apply fail
    refine ⟨interiorHit,fun F f c U hu => ?_⟩
    have near : ∀ᶠ s in 𝓝 t, s ∈ U ∧ K.curve s ∈ P :=
      inter_mem hu (mem_interior_iff_mem_nhds.mp interiorHit)
    constructor
    · by_contra! absent
      exact no ⟨F,f,c,near.mono fun a h => ⟨h.2,absent a h.1 h.2⟩⟩
    by_contra! absent
    obtain ⟨C,hC,ne⟩ := c
    exact no ⟨-F,by simp [f],⟨C,hC,neg_ne_zero.mpr ne⟩,near.mono fun b h =>
      ⟨h.2,neg_nonneg.mpr (absent b h.1 h.2)⟩⟩
  left
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp]
  exact ⟨ht,interiorHit⟩

structure Straddling (K : Knot) (hw : 0 < w) (hs : w < 1/2) (L : Set (Set Space))
    (x : FrameBase τ) : Prop where
  good : GoodRear K hw hs x
  avoids : (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
    through K (wz K hw hs x) ∉ L
  crosses : (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
    ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K w x i ≠ vertices K w x j →
      vertices K w x i ∈ P → vertices K w x j ∈ P →
      Straddles K P (vertices K w x j) (clock w x i) ∨
        Straddles K P (vertices K w x i) (clock w x j)

theorem Straddling.atMostOne {hw : 0 < w} {hs : w < 1/2} {L : Set (Set Space)}
    {x : FrameBase τ} (s : Straddling K hw hs L x)
    (on : ∀ k, vertices K w x k ∈ through K (wz K hw hs x))
    (P : Set Space) (hp : P ∈ Support.planes K) (i j : Fin 4)
    (ij : vertices K w x i ≠ vertices K w x j)
    (hi : vertices K w x i ∈ K.activeImage P) (hj : vertices K w x j ∈ K.activeImage P) :
    False := by
  obtain ⟨A⟩ := OrientedPlane.listed hp
  rcases s.crosses on P hp i j ij (K.activeImage_subset A.closed hi)
      (K.activeImage_subset A.closed hj) with h|h
  · exact h.inactive (by rw [clock_vertices]; exact hi)
  exact h.inactive (by rw [clock_vertices]; exact hj)

theorem straddling_cover (K : Knot) (hw : 0 < w) (hs : w < 1/2) (ht : 0 < τ)
    (L : Set (Set Space)) (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, key K hw hs x ∉ ⋃₀ E → Straddling K hw hs L x := by
  obtain ⟨D,cd,sd,d⟩ := listed_lines_cover K hw hs ht
    (cl.union (show (rationalLines K).Countable from countable_range _))
  obtain ⟨E,ce,se,e⟩ := two_active_distinct_cover K hw hs ht
  obtain ⟨F,cf,sf,f⟩ := one_active_cover K hw hs ht
  obtain ⟨G,cg,sg,g⟩ := two_sides_cover K hw hs ht
  refine ⟨(D ∪ E) ∪ (F ∪ G),(cd.union ce).union (cf.union cg),?_,?_⟩
  · intro U hu
    exact hu.elim (fun h => h.elim (sd U) (se U)) (fun h => h.elim (sf U) (sg U))
  intro x miss
  simp only [sUnion_union,mem_union,not_or] at miss
  refine ⟨fun on h => miss.1.1 (d x on (Or.inr h)),
    fun on h => miss.1.1 (d x on (Or.inl h)),?_⟩
  intro on P hp i j ij hi hj
  obtain ⟨A⟩ := OrientedPlane.listed hp
  by_contra! fail
  have split (k l : Fin 4) (hk : vertices K w x k ∈ P)
      (h : ¬ Straddles K P (vertices K w x l) (clock w x k)) :
      vertices K w x k ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K w x l) (clock w x k) := by
    rw [← clock_vertices K w x k] at hk ⊢
    exact active_or_weak A.closed hk h
  rcases split i j hi fail.1 with ai|wi <;> rcases split j i hj fail.2 with aj|wj
  · exact miss.1.2 (e x on P hp i j ij ai aj)
  · exact miss.2.1 (f x on P hp i j ij ai wj)
  · exact miss.2.1 (f x on P hp j i ij.symm aj wi)
  exact miss.2.2 (g x on P ⟨A⟩ i j ij wi wj)

end
end Tame.Ray.Box.Rear
