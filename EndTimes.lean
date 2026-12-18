module

public import JointData

@[expose] public section

/-! An active contact in a section interval must lift to an endpoint.
The integer part of the clock then distinguishes its lifts on a bounded window. -/
namespace Tame.Ray.Box
open Set
variable {K : Knot} {P I : Set Space}

theorem section_active_finite (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    (I ∩ K.activeImage P).Finite := by
  obtain ⟨t,_,lift,_,_⟩ := hi
  let C := connectedComponentIn (K.curve ⁻¹' P) t
  have left : {u | IsLeast C u}.Subsingleton := fun _ ha _ hb => IsLeast.unique ha hb
  have right : {u | IsGreatest C u}.Subsingleton := fun _ ha _ hb => IsGreatest.unique ha hb
  apply ((left.finite.union right.finite).image K.curve).subset
  rintro x ⟨hx,active⟩
  rw [lift] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)] at active
  refine ⟨u,?_,rfl⟩
  by_cases l : ∀ a ∈ C, u ≤ a
  · exact Or.inl ⟨hu,fun _ ha => l _ ha⟩
  by_cases r : ∀ b ∈ C, b ≤ u
  · exact Or.inr ⟨hu,fun _ hb => r _ hb⟩
  push_neg at l r
  obtain ⟨a,ha,au⟩ := l
  obtain ⟨b,hb,ub⟩ := r
  have sub : Ioo a b ⊆ K.curve ⁻¹' P :=
    Ioo_subset_Icc_self.trans ((isPreconnected_connectedComponentIn.ordConnected.out ha hb).trans
      (connectedComponentIn_subset _ _))
  exact (active.2 (interior_maximal sub isOpen_Ioo ⟨au,ub⟩)).elim

theorem section_times_finite (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    {t : ℝ | t ∈ Icc (0:ℝ) 3 ∧ K.curve t ∈ I ∩ K.activeImage P}.Finite := by
  apply ((section_active_finite hp hi).prod (finite_Icc ⌊(0:ℝ)⌋ ⌊(3:ℝ)⌋)).of_injOn
    (f := fun t => (K.curve t,⌊t⌋))
  · exact fun _ h => ⟨h.2,Int.floor_mono h.1.1,Int.floor_mono h.1.2⟩
  intro x _ y _ eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have fract : Int.fract x = Int.fract y :=
    K.embedded ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y,Int.fract_lt_one y⟩
      ((knot_fract K x).trans (e.trans (knot_fract K y).symm))
  unfold Int.fract at fract
  rw [f] at fract
  exact sub_left_inj.mp fract

end Tame.Ray.Box
