module

public import PentagonTests

@[expose] public section

/-!
# Sign restrictions on entire intervals

The reference point used to witness noncollinearity can be changed
after the pentagon has been chosen. Thus the same two moving parameters
exclude every marker in an interval, even if the markers accumulate.
-/
namespace Tame.Triangle
open Set Filter Topology

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M N : Space}
    {p : Fin 5 → ℝ} {i j : Fin 5} {s : ℕ → Fin 5 → ℝ}

theorem Approximable.change (ap : Approximable K H d M p i j) (off : H N ≠ d) :
    Approximable K H d N p i j := by
  intro U hu
  obtain ⟨v,hv,vi,vj,plane,pen,span⟩ := ap U hu
  exact ⟨v,hv,vi,vj,plane,pen,frame_of_height (E := K.curve (v 0)) (F := K.curve (v 2))
    (G := K.curve (v 3)) (n := M-K.curve (v 0)) span (plane 0) (plane 2) (plane 3) off⟩

theorem StrictAt.approx (pent : StrictAt (K.curve ∘ p) M)
    (plane : ∀ a, H (K.curve (p a)) = d) : Approximable K H d M p i j :=
  fun _ hu => ⟨p,mem_of_mem_nhds hu,rfl,rfl,plane,pent⟩

noncomputable def Window (b : Bool) (p : Fin 5 → ℝ) : Set ℝ :=
  if b then uIoo (p 0) (p 1) else uIoo (p 1) (p 2)

noncomputable def ArmRestriction (K : Knot) : Prop :=
  ∀ (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space) (p : Fin 5 → ℝ) (i j : Fin 5),
    FiveOrder p → Approximable K H d M p i j →
    ∀ (s : ℕ → Fin 5 → ℝ), Tendsto s atTop (𝓝 p) →
    (∀ᶠ n in atTop, H (K.curve (s n i)) = d) → (∀ᶠ n in atTop, H (K.curve (s n j)) = d) →
    ∀ b : Bool, (∃ᶠ n in atTop, PairSigns b (fun x => H (K.curve x)) d i j (s n)) →
      ∀ m ∈ Window b p, H (K.curve m) ≤ d

theorem arm_restriction (no : ¬ HasTrefoilHexagon K) : ArmRestriction K := by
  intro H d M p i j order ap s conv pi pj b signs m loc
  apply le_of_not_gt
  intro above
  have ord : Inserted b m p := by
    cases b
    · exact order.marked loc
    · exact order.before loc
  exact no ((ap.change above.ne').late_test ord above conv pi pj signs)

theorem ArmRestriction.near (res : ArmRestriction K) (order : FiveOrder p)
    (ap : Approximable K H d M p 0 1) (conv : Tendsto s atTop (𝓝 p))
    (pe : ∀ᶠ n in atTop, H (K.curve (s n 0)) = d)
    (pq : ∀ᶠ n in atTop, H (K.curve (s n 1)) = d)
    (signs : ∃ᶠ n in atTop, (∃ᶠ x in 𝓝 (s n 0), d < H (K.curve x)) ∧
        (∃ᶠ x in 𝓝 (s n 1), H (K.curve x) < d)) :
    ∀ m ∈ uIoo (p 1) (p 2), H (K.curve m) ≤ d := by
  refine res H d M p 0 1 order ap s conv pe pq false ?_
  refine signs.mono fun n sn v vi vj => Or.inl ⟨?_,Or.inl ?_⟩
  · rw [vj]; exact sn.2
  · rw [vi]; exact sn.1

/-- The paired test does not depend on which side of Q contains the marker. -/
theorem ArmRestriction.both (res : ArmRestriction K) (order : FiveOrder p)
    (ap : Approximable K H d M p i j) (conv : Tendsto s atTop (𝓝 p))
    (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d)
    (signs : ∃ᶠ n in atTop, ∀ v : Fin 5 → ℝ, v i = s n i → v j = s n j →
      Paired (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4)) :
    ∀ m ∈ uIcc (p 0) (p 2), H (K.curve m) ≤ d := by
  have test (b : Bool) := res H d M p i j order ap s conv pi pj b
    (signs.mono fun _ h v hi hj => Or.inr (h v hi hj))
  have h1 : ∀ m ∈ uIoo (p 0) (p 1), H (K.curve m) ≤ d := test true
  have h2 : ∀ m ∈ uIoo (p 1) (p 2), H (K.curve m) ≤ d := test false
  have closed : IsClosed {x | H (K.curve x) ≤ d} :=
    isClosed_le (H.continuous_of_finiteDimensional.comp K.continuous) continuous_const
  have ext {a b : ℝ} (ne : a ≠ b) (bound : ∀ x ∈ uIoo a b, H (K.curve x) ≤ d) :
      uIcc a b ⊆ {x | H (K.curve x) ≤ d} := by
    rw [← closure_uIoo ne]
    exact closure_minimal (fun x hx => bound x hx) closed
  have ne : Function.Injective p :=
    order.elim (fun h => h.1.injective) (fun h => h.1.injective)
  have l := ext (ne.ne (by decide : (0 : Fin 5) ≠ 1)) h1
  have r := ext (ne.ne (by decide : (1 : Fin 5) ≠ 2)) h2
  exact fun _ hx => (uIcc_subset_uIcc_union_uIcc (b := p 1) hx).elim
    (fun h => l h) (fun h => r h)

end Tame.Triangle
