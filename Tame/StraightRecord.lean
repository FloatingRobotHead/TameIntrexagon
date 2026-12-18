module

public import Tame.Annulus
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Opposite hits on the unchanged secant

The signed station coordinate on the line is zero at the second
basepoint. The two hits are strictly beyond it. In knot order the
four contacts have stations minus the base length, r, zero, s.
-/
namespace Tame.Ray
open Set Metric
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

structure Straight (K : Knot) {τ : ℝ} (z : Base τ) (a b : Time) (r s : ℝ) : Prop where
  positive : 0 < τ
  firstGap : 0 < a.val
  secondGap : a.val < z.2.val
  thirdGap : z.2.val < b.val
  fourthGap : b.val < 1
  distinct : r ≠ s
  redHit : secant K z r = travel K (z,a)
  blueHit : secant K z s = travel K (z,b)
  redProgress : 0 < progress (range K.curve) (secant K) z r
  blueProgress : 0 < progress (range K.curve) (secant K) z s

theorem straight_record (K : Knot) {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1/10)
    (he : TubularEssential K ρ) :
    ∃ (τ : ℝ) (z : Base τ) (a b : Time) (r s : ℝ), Straight K z a b r s := by
  obtain ⟨τ,σ,ht,_,hσ,h⟩ := opposite_hits K hp hs he
  obtain ⟨z,a,b,r,s,⟨h1,h2,h3,h4⟩,gap,_,_,red,blue,g,h'⟩ :=
    h (secant K) (secant_continuous K ht) (secant_periodic K) (by simp [hσ.le])
  refine ⟨τ,z,a,b,r,s,ht,by linarith,by linarith,by linarith,by linarith,
    ?_,red,blue,lt_of_lt_of_le (by positivity) g,lt_of_lt_of_le (by positivity) h'⟩
  intro e
  simp [e,not_le.mpr hσ] at gap

theorem station_segment (K : Knot) (z : Base τ) (x y : ℝ) :
    segment ℝ (secant K z x) (secant K z y) = secant K z '' uIcc x y := by
  rw [← segment_eq_uIcc,segment_eq_image',segment_eq_image',image_image]
  apply image_congr
  intro t _
  simp only [smul_eq_mul]
  unfold secant
  module

theorem station_pos (K : Knot) (ht : 0 < τ) {r : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) : 0 < r := by
  by_contra! hn
  have m := progress_mono (K := range K.curve) (secant_isometry K ht z) hn
  rw [progress_zero] at m
  exact (not_lt.mpr m) h

theorem barrier (K : Knot) (ht : 0 < τ) {r x : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) (hx : x ≤ 0) :
    ¬ segment ℝ (secant K z x) (secant K z r) ⊆ range K.curve := by
  rw [station_segment]
  intro sub
  have g := (primitive_eq_iff ((continuous_infDist_pt (range K.curve)).comp
    (secant_isometry K ht z).continuous) (fun _ => infDist_nonneg) (station_pos K ht h)).mpr
    (fun t ht' => infDist_zero_of_mem (sub (mem_image_of_mem _
      (mem_uIcc.mpr (Or.inl ⟨hx.trans ht'.1,ht'.2⟩)))))
  change progress (range K.curve) (secant K) z 0 = progress (range K.curve) (secant K) z r at g
  rw [progress_zero] at g
  exact h.ne g

def quadTimes (z : Base τ) (a b : Time) : Fin 4 → ℝ :=
  ![z.1.val,z.1.val + a.val,z.1.val + z.2.val,z.1.val + b.val]

def stations (K : Knot) (z : Base τ) (r s : ℝ) : Fin 4 → ℝ :=
  ![-‖second K z - first K z‖, r, 0, s]

theorem Straight.order (q : Straight K z a b r s) :
    StrictMono (quadTimes z a b) ∧ quadTimes z a b 3 < quadTimes z a b 0 + 1 := by
  constructor
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [quadTimes,q.firstGap,q.secondGap,q.thirdGap]
  · exact add_lt_add_right q.fourthGap _

theorem Straight.point (q : Straight K z a b r s) (i : Fin 4) :
    secant K z (stations K z r s i) = K.curve (quadTimes z a b i) := by
  fin_cases i
  · exact secant_first K q.positive z
  · exact q.redHit
  · exact secant_zero K z
  · exact q.blueHit

end
end Tame.Ray
