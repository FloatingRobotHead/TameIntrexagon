module

public import Tame.FlatLift

@[expose] public section

/-!
# Straight neighborhoods at the fixed vertices

Under a signed dependence, an off-plane departure at a fixed vertex
and a planar motion away from the fixed line each give a trefoil.
Consequently every remaining fixed contact has a full parameter
neighborhood mapping into the line through either of the other two.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section

variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- A fourth sign can be used even if the initial sign assignment takes
value zero at every point outside the active triple. -/
theorem of_fourth (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {k : Fin 6} (hk : D.height k = 0) {s : ℝ} (hs : s ≠ 0) (fourth : R.Offers k s) :
    HasTrefoilHexagon K := by
  have uk : u ≠ k := by rintro rfl; exact D.ne_u hk
  have yk : y ≠ k := by rintro rfl; exact D.ne_v hk
  have zk : z ≠ k := by rintro rfl; exact D.ne_w hk
  let a (r : Fin 6) := if r = k then s else sg r
  let d' : Dependence (changed p b d v w) a u y z :=
    ⟨D.uv,D.uw,D.vw,D.a,D.b,D.c,D.pa,D.pb,D.pc,
     by simpa only [a,if_neg uk] using D.su,by simpa only [a,if_neg yk] using D.sv,
     by simpa only [a,if_neg zk] using D.sw,
     by simpa only [a,if_neg uk,if_neg yk,if_neg zk] using D.relation⟩
  exact R.four_of_exchange model hb hd sec (R.spanExchange hb hd sec rank) d' uk yk zk
    (by simpa [a] using hs) (by simpa [a,uk] using sides u D.ne_u)
    (by simpa [a,yk] using sides y D.ne_v) (by simpa [a,zk] using sides z D.ne_w)
    (by simpa [a] using fourth)

theorem planar_near_fixed (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    (no : ¬ HasTrefoilHexagon K) (m : Fin 6) (hk : D.height (cyclicIndex m) = 0) :
    ∀ᶠ x in 𝓝 (R.t m), R.H (K.curve x) = R.a := by
  have noSign (s : ℝ) (hs : s ≠ 0) : ¬ R.Occurs m s := by
    intro h
    apply no
    apply R.of_fourth model hb hd sec rank D sides hk hs
    intro r e
    exact cyclicIndex_bijective.1 e ▸ h
  have above := not_frequently.mp (noSign 1 one_ne_zero)
  have below := not_frequently.mp (noSign (-1) (by norm_num))
  filter_upwards [above,below] with x a b
  simp only [mul_one,mul_neg_one,not_lt] at a b
  linarith

theorem fixed_collinear (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ HasTrefoilHexagon K)
    {i j k : Fin 6} (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0) :
    ¬ Transverse R.P R.n i j k := by
  intro span
  apply no
  refine R.realize model hb hd D.kernel ?_ hi hj hk D.ne_u span
  intro r ne
  obtain ⟨c,hc,e⟩ := D.same_sign _ ne
  apply (sides _ ne r rfl).mono
  intro s hs
  rw [e,mul_left_comm]
  exact mul_pos hc hs

/-- When no intrexagon exists, every fixed vertex is interior to a straight
interval on the line joining the other two. The eventual assertion is over
all nearby parameters, including ones outside the original plane section. -/
theorem straight_near_fixed (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ HasTrefoilHexagon K)
    {i j : Fin 6} (m : Fin 6) (ij : i ≠ j) (ik : i ≠ cyclicIndex m) (jk : j ≠ cyclicIndex m)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height (cyclicIndex m) = 0) :
    ∀ᶠ x in 𝓝 (R.t m), K.curve x - R.P i ∈ R.Axis i j := by
  have fail := R.fixed_collinear model hb hd D sides no hi hj hk
  by_contra h
  have off := not_eventually.mp h
  have flat := R.planar_near_fixed model hb hd sec rank D sides no m hk
  apply no
  apply R.of_planar_escape model hb hd sec rank D sides m ij ik jk hi hj hk fail
  exact (off.and_eventually flat).mono fun _ h => h.symm

end
end Tame.Lift.Record
