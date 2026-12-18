module

public import WeakSakuma

/-!
# Piecewise linear direction on a square annulus

On each square level the map adds a clipped copy of each coordinate.
A maximal coordinate reaches an outer side and the other coordinate
moves strictly monotonically. The direction agrees with doubling on
the inner rim and with the identity on the outer rim.
-/
@[expose] public section
namespace WeakSakuma
open Function
noncomputable section

def annCoord (r t : ℝ) := t + max (-r) (min r t)

def annDir (x : ℝ × ℝ) : ℝ × ℝ :=
  (annCoord (1 - ‖x‖) x.1, annCoord (1 - ‖x‖) x.2)

theorem annDir_cont : Continuous annDir := by
  have c : Continuous (fun x : ℝ × ℝ => 1 - ‖x‖) := continuous_const.sub continuous_id.norm
  exact (continuous_fst.add (c.neg.max (c.min continuous_fst))).prodMk
    (continuous_snd.add (c.neg.max (c.min continuous_snd)))

theorem annCoord_strict (r : ℝ) : StrictMono (annCoord r) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (max_le_max le_rfl (min_le_min le_rfl h.le))

theorem annDir_inj {x y : ℝ × ℝ} (e : ‖x‖ = ‖y‖) (h : annDir x = annDir y) : x = y := by
  unfold annDir at h
  rw [e] at h
  exact Prod.ext ((annCoord_strict _).injective (congrArg Prod.fst h))
    ((annCoord_strict _).injective (congrArg Prod.snd h))

theorem annCoord_le {t u : ℝ} (b : u ≤ 1) (h : |t| ≤ u) :
    |annCoord (1-u) t| ≤ 1 := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have a := le_max_left (-(1-u)) (min (1-u) t)
  have c : max (-(1-u)) (min (1-u) t) ≤ 1-u :=
    max_le (by linarith) (min_le_left _ _)
  unfold annCoord
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem annCoord_eq {t u : ℝ} (a : 1/2 ≤ u) (b : u ≤ 1) (h : |t| = u) :
    |annCoord (1-u) t| = 1 := by
  unfold annCoord
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at h
    rw [min_eq_left (by linarith : 1-u ≤ t),max_eq_right (by linarith),
      show t + (1-u) = 1 by linarith,abs_one]
  rw [abs_of_nonpos p] at h
  rw [min_eq_right (by linarith : t ≤ 1-u),max_eq_left (by linarith),
    show t + -(1-u) = -1 by linarith,abs_neg,abs_one]

theorem annDir_norm {x : ℝ × ℝ} (a : 1/2 ≤ ‖x‖) (b : ‖x‖ ≤ 1) : ‖annDir x‖ = 1 := by
  have e : max |x.1| |x.2| = ‖x‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rw [annDir,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with h|h
  · rw [max_eq_right h] at e
    rw [annCoord_eq a b e,max_eq_right (annCoord_le b (h.trans_eq e))]
  rw [max_eq_left h] at e
  rw [annCoord_eq a b e,max_eq_left (annCoord_le b (h.trans_eq e))]

theorem annCoord_half {t : ℝ} (h : |t| ≤ 1/2) : annCoord (1-1/2) t = 2*t := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [annCoord,min_eq_right (by linarith : t ≤ 1-1/2),max_eq_right (by linarith)]
  ring

theorem annDir_half {x : ℝ × ℝ} (h : ‖x‖ = 1/2) : annDir x = (2:ℝ) • x := by
  rw [annDir,h]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  obtain ⟨a,b⟩ := max_le_iff.mp h.le
  exact Prod.ext (annCoord_half a) (annCoord_half b)

theorem annDir_one {x : ℝ × ℝ} (h : ‖x‖ = 1) : annDir x = x := by
  simp [annDir,h,annCoord]

end
end WeakSakuma
end
