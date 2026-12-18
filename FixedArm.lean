module

public import FixedArmShift

@[expose] public section

/-! The active nearer hit of a late mixed record belongs to the fixed
closed gap. Translate the exact departure conditions and the restrictions
they impose on earlier and later heights to this same parameter interval. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

theorem height_shift (K : Knot) {P : Set Space} (E : PlaneEquation P)
    (r : Bool) (t : ℝ) (z : ℤ) :
    height K E r (orientTime r t + (z:ℝ)) = E.H (K.curve t) - E.d := by
  rw [height,curve_shift,orientTime_twice]

theorem departure_shift (K : Knot) {P : Set Space} (E : PlaneEquation P)
    (r : Bool) (t : ℝ) (z : ℤ) (B : ℝ → Prop) :
    (∃ᶠ u in 𝓝 (orientTime r t + (z:ℝ)), B (height K E r u)) ↔
      (∃ᶠ v in 𝓝 t, B (E.H (K.curve v) - E.d)) := by
  have c : Continuous (orientTime r) := by cases r; exact continuous_id; exact continuous_neg
  have f : Tendsto (fun u => orientTime r (u-z)) (𝓝 (orientTime r t + (z:ℝ))) (𝓝 t) := by
    simpa [Function.comp_def, Pi.sub_apply] using (c.comp (continuous_id.sub (continuous_const (y := (z:ℝ))))).tendsto
      (orientTime r t + (z:ℝ))
  have g : Tendsto (fun u => orientTime r u + (z:ℝ)) (𝓝 t) (𝓝 (orientTime r t + (z:ℝ))) :=
    (c.add continuous_const).tendsto t
  constructor
  · intro h bad
    obtain ⟨u,hu,no⟩ := (h.and_eventually (f.eventually bad)).exists
    apply no
    rwa [← height_shift K E r _ z,orientTime_twice,sub_add_cancel]
  intro h bad
  obtain ⟨v,hv,no⟩ := (h.and_eventually (g.eventually bad)).exists
  apply no
  rwa [height_shift]

private theorem shift_between {s t u : ℝ} {z : ℤ}
    (h : u ∈ Ioo (orientTime rev s + z) (orientTime rev t + z)) :
    orientTime rev (u-z) ∈ uIoo s t := by
  exact orientTime_between ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem shift_height {P : Set Space} (E : PlaneEquation P)
    (K : Knot) (r : Bool) (u : ℝ) (z : ℤ) :
    height K E r u = E.H (K.curve (orientTime r (u-z))) - E.d := by
  rw [← height_shift K E r _ z,orientTime_twice,sub_add_cancel]

namespace FixedArm
variable {a : ℝ} {p : Fin 5 → ℝ} {j : Fin 6} (arm : FixedArm A E rev x y)
include arm

theorem contact_strong (c : LateMixed A E rev a p j) :
    ∃ q ∈ contacts (height K E rev) x y, (∃ z : ℤ, q = orientTime rev (p 1) + z) ∧
      K.curve (orientTime rev q) = K.curve (p 1) ∧
      (∃ᶠ u in 𝓝 q, 0 < -a * height K E rev u) ∧
      ((∃ᶠ u in 𝓝 q, height K E rev u < 0) → ∀ u ∈ Ioo x q, height K E rev u ≤ 0) ∧
      ((∃ᶠ u in 𝓝 q, 0 < height K E rev u) → ∀ u ∈ Ioo q y, 0 ≤ height K E rev u) := by
  obtain ⟨lt,gt,len⟩ := oriented_turn c.turn
  obtain ⟨z,sx,yt,front,rear⟩ := arm.enclose
    (s := orientTime rev (p 0)) (t := orientTime rev (p 2))
    (by rw [orientTime_twice]; exact c.first) (by rw [orientTime_twice]; exact c.last)
    (lt.trans gt) len
  let q := orientTime rev (p 1) + (z:ℝ)
  have leave : ∃ᶠ u in 𝓝 q, 0 < -a * height K E rev u :=
    (departure_shift K E rev (p 1) z (fun v => 0 < -a * v)).mpr c.leaves
  have off : ∃ᶠ u in 𝓝 q, K.curve (orientTime rev u) ∉ A.P := by
    refine leave.mono ?_
    intro u hu hon
    rw [E.plane] at hon
    exact hu.ne' (by rw [height,show E.H (K.curve (orientTime rev u)) = E.d from hon,
      sub_self,mul_zero])
  have lo : x ≤ q := by
    by_contra! bad
    have l : orientTime rev (p 0) + (z:ℝ) < q := add_lt_add_left lt _
    obtain ⟨u,away,l',r'⟩ := (off.and_eventually ((lt_mem_nhds l).and (gt_mem_nhds bad))).exists
    exact away (A.pin.left.on_plane (front u ⟨l'.le,r'.le⟩))
  have hi : q ≤ y := by
    by_contra! bad
    have r : q < orientTime rev (p 2) + (z:ℝ) := add_lt_add_left gt _
    obtain ⟨u,away,l',r'⟩ := (off.and_eventually ((lt_mem_nhds bad).and (gt_mem_nhds r))).exists
    exact away (A.pin.right.on_plane (rear u ⟨l'.le,r'.le⟩))
  refine ⟨q,⟨⟨lo,hi⟩,?_⟩,⟨z,rfl⟩,?_,leave,?_,?_⟩
  · unfold q
    rw [height_shift,c.plane,sub_self]
  · unfold q
    rw [curve_shift,orientTime_twice]
  · intro neg u hu
    have before := c.before (((departure_shift K E rev (p 1) z (fun v => v < 0)).mp neg).mono
      fun _ h => sub_neg.mp h)
    rw [shift_height E K rev u z]
    exact sub_nonpos.mpr (before _ (shift_between (z := z) ⟨sx.trans_lt hu.1,hu.2⟩))
  intro pos u hu
  have after := c.after (((departure_shift K E rev (p 1) z (fun v => 0 < v)).mp pos).mono
    fun _ h => sub_pos.mp h)
  rw [shift_height E K rev u z]
  exact sub_nonneg.mpr (after _ (shift_between (z := z) ⟨hu.1,hu.2.trans_le yt⟩))

theorem contact (c : LateMixed A E rev a p j) (_ha : a ≠ 0) :
    ∃ q ∈ contacts (height K E rev) x y, (∃ z : ℤ, q = orientTime rev (p 1) + z) ∧
      K.curve (orientTime rev q) = K.curve (p 1) ∧
      (∃ᶠ u in 𝓝 q, 0 < -a * height K E rev u) ∧
      (0 < a → ∀ u ∈ Ioo x q, height K E rev u ≤ 0) ∧
      (a < 0 → ∀ u ∈ Ioo q y, 0 ≤ height K E rev u) := by
  obtain ⟨q,hq,z,eq,leave,neg,pos⟩ := arm.contact_strong c
  exact ⟨q,hq,z,eq,leave,
    fun h => neg (leave.mono fun _ k => neg_of_mul_pos_right k (neg_nonpos.mpr h.le)),
    fun h => pos (leave.mono fun _ k => pos_of_mul_pos_right k (neg_nonneg.mpr h.le))⟩

end FixedArm
end
end Tame.Ray.Box.Mixed
