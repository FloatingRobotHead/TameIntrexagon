module

public import SweepThreshold

@[expose] public section

/-!
# The station inequalities

At one evaluation of the continuous fields, the nearer axis is either
the mixed one (station B) or the other one (station R). The local sign
restrictions have consequences only over the chosen open neighborhood.
The two fields may pass through zero, so the horizontal and vertical
cases are treated separately.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set

structure OrderTest (σ T₀ T R B r d : ℝ)
    (inside later redMinus bluePlus blueMinus : Prop) : Prop where
  positive : 0 < σ
  gap : σ ≤ |B - R|
  above : T₀ ≤ T
  outside : ¬inside → R + σ ≤ T ∧ B + σ ≤ T
  red : r = ramp σ (T - R)
  blue : (d = -1 ∧ (bluePlus → inside ∧ |B - T₀| < σ/4 ∧ T = T₀)) ∨
    (later ∧ d = ramp σ (T - B) ∧ ¬blueMinus)
  local_order : inside → (R < T₀ - σ/2 ∧ ¬redMinus) ∨
    (T₀ + σ/2 < R ∧ 0 ≤ r ∧ (R < B → ¬bluePlus → 0 ≤ d) ∧
      (R < B → later → ¬redMinus ∧ ¬bluePlus))
  steep : B < R → 0 < r → 0 < d → r ≤ d → blueMinus
  reverse : B < R → 0 < r → d < 0 → bluePlus
  shallow : R < B → 0 < r → 0 < d → d ≤ r → False
  opposite : R < B → 0 < r → d < 0 → False
  horizontal : R < B → 0 < r → d = 0 → redMinus
  vertical : inside → T₀ + σ/2 < R → r = 0 →
    (0 < d → blueMinus) ∧ (d < 0 → bluePlus)

namespace OrderTest
variable {σ T₀ T R B r d : ℝ} {inside later redMinus bluePlus blueMinus : Prop}
    (a : OrderTest σ T₀ T R B r d inside later redMinus bluePlus blueMinus)
include a

private theorem mixed_nearer (lt : B < R) (hr : 0 ≤ r) :
    inside ∧ |B - T₀| < σ/4 ∧ T = T₀ := by
  have hs := a.positive
  have le : R ≤ T := by
    rw [a.red] at hr
    exact sub_nonneg.mp (not_lt.mp fun h => not_lt.mpr hr ((ramp_neg hs).mpr h))
  have sep := a.gap
  rw [abs_of_neg (sub_neg.mpr lt)] at sep
  have vert : r = 0 → (0 < d → blueMinus) ∧ (d < 0 → bluePlus) := by
    intro hz
    have eq := (ramp_zero hs).mp (a.red.symm.trans hz)
    have hi : inside := by
      by_contra h
      linarith only [eq,hs,(a.outside h).1]
    rcases a.local_order hi with small|large
    · linarith only [small.1,hs,eq,a.above]
    exact a.vertical hi large.1 hz
  rcases a.blue with ⟨hd,close⟩ | ⟨_,hd,avoid⟩
  · apply close
    rcases hr.eq_or_lt with h|h
    · exact (vert h.symm).2 (by linarith only [hd])
    exact a.reverse lt h (by linarith only [hd])
  · have full := hd.trans (ramp_one hs (by linarith only [sep,hs,le]))
    exfalso
    apply avoid
    rcases hr.eq_or_lt with h|h
    · exact (vert h.symm).1 (by linarith only [full])
    apply a.steep lt h (by linarith only [full])
    rw [full,a.red]
    exact (ramp_mem _ _).2

private theorem mixed_farther (lt : R < B) (hr : r = 1) : d = 0 ∧ redMinus := by
  have pos : 0 < r := by rw [hr]; exact zero_lt_one
  rcases lt_trichotomy d 0 with h|h|h
  · exact (a.opposite lt pos h).elim
  · exact ⟨h,a.horizontal lt pos h⟩
  apply (a.shallow lt pos h _).elim
  rw [hr]
  rcases a.blue with ⟨hd,_⟩|⟨_,hd,_⟩
  · linarith only [hd]
  rw [hd]
  exact (ramp_mem _ _).2

theorem impossible : False := by
  have hs := a.positive
  have sep := a.gap
  rcases lt_trichotomy B R with lt|eq|lt
  · have hr : 0 ≤ r := by
      by_cases hi : inside
      · rcases a.local_order hi with small|large
        · rw [a.red,ramp_one hs (by linarith only [a.above,hs,small.1])]
          exact zero_le_one
        exact large.2.1
      rw [a.red,ramp_one hs (by linarith only [hs,(a.outside hi).1])]
      exact zero_le_one
    obtain ⟨_,hB,hT⟩ := a.mixed_nearer lt hr
    rw [abs_of_neg (sub_neg.mpr lt)] at sep
    rw [a.red,ramp_neg_one hs (by linarith only [hs,hT,sep,(abs_lt.mp hB).1])] at hr
    exact (by norm_num : ¬ (0:ℝ) ≤ -1) hr
  · rw [eq,sub_self,abs_zero] at sep
    exact hs.not_ge sep
  rw [abs_of_pos (sub_pos.mpr lt)] at sep
  by_cases hi : inside
  · rcases a.local_order hi with ⟨small,avoid⟩|⟨large,_,bound,clear⟩
    · have full := a.red.trans (ramp_one hs (by linarith only [hs,a.above,small]))
      exact avoid (a.mixed_farther lt full).2
    rcases a.blue with ⟨hd,close⟩|⟨later',hd,_⟩
    · have absent : ¬bluePlus := by
        intro hp
        linarith only [hs,sep,large,(abs_lt.mp (close hp).2.1).2]
      linarith only [hd,bound lt absent]
    obtain ⟨avoid,absent⟩ := clear lt later'
    have hd' := bound lt absent
    rw [hd] at hd'
    have le := not_lt.mp (fun h => hd'.not_gt ((ramp_neg hs).mpr h))
    have full := a.red.trans (ramp_one hs (by linarith only [hs,sep,le]))
    exact avoid (a.mixed_farther lt full).2
  obtain ⟨rout,bout⟩ := a.outside hi
  have full := a.red.trans (ramp_one hs (by linarith only [hs,rout]))
  have hz := (a.mixed_farther lt full).1
  rcases a.blue with ⟨hd,_⟩|⟨_,hd,_⟩
  · linarith only [hd,hz]
  rw [hd,ramp_one hs (by linarith only [hs,bout])] at hz
  exact one_ne_zero hz

end OrderTest
end Tame.Ray.Box.Mixed.Sweep
