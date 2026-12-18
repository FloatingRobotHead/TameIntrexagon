module

public import ArmContinuum
public import FixedArm

@[expose] public section

/-! Both compact request sets consist of actual signed records. Restrict
to the same lifted arm, independently of all three array indices. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ} {m n k : ℕ}

def demands (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (x y u : ℝ) (m n k : ℕ) : Set ℝ :=
  Icc x y ∩ point K rev ⁻¹' A.target E rev u m n k

theorem demands_compact (u : ℝ) : IsCompact (demands A E rev x y u m n k) :=
  isCompact_Icc.inter_right ((A.target_compact E rev u m n k).isClosed.preimage (point_cont K rev))

namespace FixedArm
variable (arm : FixedArm A E rev x y) (acc : A.Accurate E rev m n k)
include arm acc

theorem locate {w : Space} {a : ℝ} (sg : a = 1 ∨ a = -1)
    (hw : w ∈ A.target E rev a m n k) :
    ∃ q ∈ contacts (height K E rev) x y, point K rev q = w ∧
      (∃ᶠ t in 𝓝 q, 0 < -a * height K E rev t) ∧
      (0 < a → ∀ t ∈ Ioo x q, height K E rev t ≤ 0) ∧
      (a < 0 → ∀ t ∈ Ioo q y, 0 ≤ height K E rev t) := by
  obtain ⟨z,i,j,rfl,h⟩ := acc a sg w hw
  have ne : a ≠ 0 := by rcases sg with rfl|rfl <;> norm_num
  have c : LateMixed A E rev a (A.projectFive z rev i j) (lastLabel rev i j) := h.2.2.2
  obtain ⟨q,hq,_,eq,side,neg,pos⟩ := arm.contact c ne
  rw [A.projectFive_one] at eq
  exact ⟨q,hq,eq,side,neg,pos⟩

theorem on_requests :
    Requests (height K E rev) x y (demands A E rev x y 1 m n k) (demands A E rev x y (-1) m n k) := by
  apply arm.gap.requests (demands_compact _) (demands_compact _)
  · rintro t ⟨ht,hw⟩
    obtain ⟨q,hq,eq,neg,before,_⟩ := arm.locate acc (.inl rfl) hw
    have e : q = t := arm.injective hq.1 ht eq
    subst t
    exact ⟨hq,neg.mono fun _ h => by simpa using h,before one_pos⟩
  rintro t ⟨ht,hw⟩
  obtain ⟨q,hq,eq,pos,_,after⟩ := arm.locate acc (.inr rfl) hw
  have e : q = t := arm.injective hq.1 ht eq
  subst t
  exact ⟨hq,pos.mono fun _ h => by simpa using h,after (by norm_num)⟩

end FixedArm
end
end Tame.Ray.Box.Mixed
