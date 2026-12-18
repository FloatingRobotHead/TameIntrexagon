module

public import MarkerIntervals
public import MarkerSplitOrder
public import MarkerZero

@[expose] public section

/-!
# Splitting a contact at the end of a planar interval

Take a negative point X on the far side of Q from the prescribed marker
position. A positive point M sufficiently close to Q lies on the required
side of X. Between M and X there is a planar contact Z approached by
negative points. Moving Q to Z reduces the split to the fixed marker test.
No isolation of a zero or control on the relative heights is needed.
-/
namespace Tame.Triangle
open Set Filter Topology

def tipTime (b : Bool) (p : Fin 5 → ℝ) : ℝ := if b then p 0 else p 2

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
  {p : Fin 5 → ℝ} {b : Bool} {j : Fin 5}

private theorem split_order {m x z : ℝ} (ord : FiveOrder p)
    (hx : x ∈ uIoo (p 0) (p 2)) (hm : m ∈ uIoo (tipTime b p) x)
    (hz : z ∈ uIoo m x) : MarkedOrder b (p 0) m z (p 2) (p 3) (p 4) := by
  apply ord.split b m z
  have chain {a c : ℝ} (ax : x ∈ uIoo a c) (am : m ∈ uIoo a x) :
      (a < m ∧ m < z ∧ z < c) ∨ (c < z ∧ z < m ∧ m < a) := by
    rw [uIoo_eq_union] at ax
    rcases ax with h | h
    · rw [uIoo_of_lt h.1] at am
      rw [uIoo_of_lt am.2] at hz
      exact Or.inl ⟨am.1,hz.1,hz.2.trans h.2⟩
    · rw [uIoo_of_gt h.2] at am
      rw [uIoo_of_gt am.1] at hz
      exact Or.inr ⟨h.1.trans hz.1,hz.2,am.2⟩
  cases b
  · rw [uIoo_comm] at hx
    exact (chain hx hm).symm
  · exact chain hx hm

private theorem tilt_q (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (plane : ∀ i, H (K.curve (p i)) = d) :
    ∀ᶠ z in 𝓝 (p 1), H (K.curve z) = d →
      Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
        (K.curve (p 3)) (K.curve (p 4))) := by
  obtain ⟨⟨mk⟩,span⟩ := pent
  let f := fun z => (K.curve (p 0), K.curve z, K.curve (p 2), K.curve (p 3), K.curve (p 4))
  have cc := K.continuous
  have co : Continuous f := by unfold f; fun_prop
  filter_upwards [(co.tendsto (p 1)).eventually (marker_open mk span off)] with z good eq
  exact (good (plane 0) eq (plane 2) (plane 3) (plane 4)).2

theorem StrictAt.split_test (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (ord : FiveOrder p) (plane : ∀ i, H (K.curve (p i)) = d)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : Partner b (fun y => H (K.curve y)) d (p 0) (p 2) (p 3) (p 4)) :
    HasTrefoilHexagon K := by
  obtain ⟨a,c,q,sub⟩ := (tilt_q pent off plane).exists_Ioo_subset
  have close : ∀ᶠ y in 𝓝 (p 1), y ∈ Ioo a c := Ioo_mem_nhds q.1 q.2
  have gap : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (p 0) (p 2) := isOpen_Ioo.mem_nhds ord.gap
  obtain ⟨x,⟨qx,nx⟩,cx,gx⟩ := (neg.and_eventually (close.and gap)).exists
  have seg : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (tipTime b p) x := isOpen_Ioo.mem_nhds qx
  obtain ⟨m,pm,cm,gm⟩ := (pos.and_eventually (close.and seg)).exists
  obtain ⟨z,hz,eq,nz⟩ := negative_boundary (h := fun u => H (K.curve u))
    (d := d) (m := m) (x := x) (H.continuous_of_finiteDimensional.comp K.continuous) pm nx
  have cz := uIoo_subset_Ioo (Ioo_subset_Icc_self cm) (Ioo_subset_Icc_self cx) hz
  have mkz : Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
    (K.curve (p 3)) (K.curve (p 4))) := sub cz eq
  obtain ⟨mk⟩ := mkz
  have sp := frame_of_height (E := K.curve (p 0)) (F := K.curve (p 2)) (G := K.curve (p 3))
    (n := M - K.curve (p 0)) pent.2 (plane 0) (plane 2) (plane 3) pm.ne'
  exact marker_contact (K := K) (b := b) (e := p 0) (m := m) (q := z) (f := p 2)
    (g := p 3) (t := p 4) (split_order ord gx gm hz) mk sp (plane 0) eq
    (plane 2) (plane 3) (plane 4) pm nz partner

private theorem same_side {a q : ℝ} {h : ℝ → Prop}
    (occurs : ∃ᶠ x in 𝓝 q, q ∈ uIoo a x ∧ h x) :
    ∀ᶠ c in 𝓝 a, ∃ᶠ x in 𝓝 q, q ∈ uIoo c x ∧ h x := by
  rcases lt_trichotomy a q with lt|eq|gt
  · filter_upwards [gt_mem_nhds lt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_lt hc ?_,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => h.2) (fun h => (lt.asymm h.2).elim)
  · obtain ⟨x,hx,_⟩ := occurs.exists
    subst a
    exact (left_notMem_uIoo hx).elim
  · filter_upwards [lt_mem_nhds gt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_gt ?_ hc,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => (gt.asymm h.1).elim) (fun h => h.1)

theorem Approximable.split_test (ap : Approximable K H d M p 1 j) (ord : FiveOrder p)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : ∀ v : Fin 5 → ℝ, v j = p j →
      Partner b (fun y => H (K.curve y)) d (v 0) (v 2) (v 3) (v 4)) :
    HasTrefoilHexagon K := by
  obtain ⟨y,hy⟩ := pos.exists
  have co : Continuous (tipTime b) := by unfold tipTime; cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have good := ord.stable.and ((co.tendsto p).eventually (same_side neg))
  obtain ⟨v,⟨order,far⟩,vq,vj,plane,pent⟩ := ap.change hy.ne' _ good
  refine pent.split_test hy.ne' order plane ?_ ?_ (partner v vj)
  · rw [vq]; exact pos
  · rw [vq]; exact far

def EndpointRestriction (K : Knot) : Prop :=
  ∀ (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space) (p : Fin 5 → ℝ) (j : Fin 5) (b : Bool),
    FiveOrder p → Approximable K H d M p 1 j →
    (∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d) →
    (∀ v : Fin 5 → ℝ, v j = p j →
      Partner b (fun y => H (K.curve y)) d (v 0) (v 2) (v 3) (v 4)) →
    ∀ᶠ y in 𝓝 (p 1), H (K.curve y) ≤ d

theorem endpoint_restriction (no : ¬ HasTrefoilHexagon K) : EndpointRestriction K := by
  intro H d M p j b ord ap neg partner
  by_contra bad
  have pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y) := by
    simpa only [Filter.Frequently, not_lt] using bad
  exact no (ap.split_test ord pos neg partner)

end Tame.Triangle
