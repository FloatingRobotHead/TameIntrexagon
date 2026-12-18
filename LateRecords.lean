module

public import LateRecord

@[expose] public section

/-!
# Both signs on every sufficiently late test

Uniformity over the two station orders and the fifteen possible
ordered pairs makes both conclusions hold at the same test index.
The two requests may be witnessed by different configurations.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}
    (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) (ready : A.Ready m)
include mix no ready

theorem axis_records (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1)
        (if ¬b ∧ i ≠ 0 then -1 else 1) i j z →
      A.mark z b < A.mark z (!b) → b = rev ∧ A.LateRecord E rev 1 i j z := by
  refine eventually_all.mpr fun b => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if b ∧ j ≠ 5 then -1 else 1)
    (if ¬b ∧ i ≠ 0 then -1 else 1)
    (fun _ z => A.mark z b < A.mark z (!b) → b = rev ∧ A.LateRecord E rev 1 i j z)
  intro c ei ej
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  by_cases dir : v = b
  case neg =>
    filter_upwards [c.station_gap_late st] with k gap earlier
    have lt := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    cases v <;> cases b <;> first | exact (dir rfl).elim | exact (lt_asymm earlier lt).elim
  subst v
  have first : (if b then (if ¬b ∧ i ≠ 0 then (-1:ℝ) else 1)
      else (if b ∧ j ≠ 5 then -1 else 1)) = 1 := by cases b <;> simp
  have last : (if b then (if b ∧ j ≠ 5 then (-1:ℝ) else 1)
      else (if ¬b ∧ i ≠ 0 then -1 else 1)) = (if firstLabel b c.i c.j = 0 then 1 else -1) := by
    rw [ei,ej]
    have mir : ∀ k, mirrorLabel k = 0 ↔ k = 5 := by decide
    cases b <;> simp [firstLabel,mir,ite_not]
  have same : b = rev := by
    by_contra h
    have e : (!b) = rev := by
      cases b <;> cases rev <;> first | exact (h rfl).elim | rfl
    have s := c.sample b ht o pen
    rw [first,last] at s
    exact s.block_start no (A.pin.right.outside A.pin.left mix.distinct.symm s.last)
      (e.symm ▸ mix.other)
  subst b
  have pass := c.late_record mix no ht o st pen one_ne_zero first last
  rw [ei,ej] at pass
  exact pass.mono fun _ h _ => ⟨rfl,h⟩

theorem opposite_records (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) i j z →
      A.LateRecord E rev (-1) i j z := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if rev then 1 else -1)
    (-(if rev then 1 else -1)) (fun _ z => A.LateRecord E rev (-1) i j z)
  intro c ei ej
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  have same : v = rev := by
    by_contra h
    have s := c.sample v ht o pen
    have pair : FiveSample K A.I A.J E v (fiveTimes c.t v) (firstLabel v c.i c.j)
        (lastLabel v c.i c.j) 1 (-1) := by
      cases v <;> cases rev <;> first | exact (h rfl).elim | simpa using s
    exact pair.block_end no (A.pin.left.outside A.pin.right mix.distinct pair.first)
      (mix.final v)
  subst v
  have pass := c.late_record mix no ht o st pen (neg_ne_zero.mpr one_ne_zero)
    (by cases rev <;> simp) (by cases rev <;> simp)
  rwa [ei,ej] at pass

theorem records (n : ℕ) :
    ∀ᶠ k in atTop, A.HasLate E rev 1 m n k ∧ A.HasLate E rev (-1) m n k := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n] with k ax op
  obtain ⟨z,b,i,j,inside,lt,ij,si,sj⟩ := A.axis_request m n k E
  obtain ⟨y,hy,l,r,lr,sl,sr,_⟩ := A.both (cell m n k) E (if rev then 1 else -1)
    (by split <;> norm_num)
  exact ⟨⟨z,i,j,(ax b i j z ⟨inside,ij,si,sj⟩ lt).2⟩,
    ⟨y,l,r,op l r y ⟨hy,lr,sl,sr⟩⟩⟩

end
end Tame.Ray.Box.MixedEnds
