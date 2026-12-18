module

public import Frames

@[expose] public section
/-! Four cuts witnessed by samples on the parameter circle.
If one pair is weak, the other pair must be strict. A zero between
two strict samples on the same side accounts for a glancing contact. -/
namespace Tame.Hull
open Set
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}

def Good (h : Fin 6 → ℝ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ Wave (h i) (h j) (h k) (h l)

theorem Wave.turn {a b c d : ℝ} (w : Wave a b c d) : Wave b c d a := by
  unfold Wave at *
  tauto
theorem Wave.flip {a b c d : ℝ} (w : Wave a b c d) : Wave d c b a := by
  unfold Wave at *
  tauto

private def Around (a b c d : Fin 6) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)

private theorem shift {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (i+m) (j+m) (k+m) (l+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add] at *
  omega

private theorem reflect {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (-l+m) (-k+m) (-j+m) (-i+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add,Fin.val_neg] at *
  split_ifs <;> omega

private theorem around_good {h : Fin 6 → ℝ} {i j k l : Fin 6} (s : Around i j k l)
    (w : Wave (h i) (h j) (h k) (h l)) : Good h := by
  rcases s with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨_,_,_,_,a,b,c,w⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn.turn⟩

theorem unlabel {h : Fin 6 → ℝ} {f : Fin 6 → Fin 6}
    (ord : Order6 f) (g : Good (h ∘ f)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  simp only [Function.comp_apply] at w
  rcases ord with e|e
  · rw [e i,e j,e k,e l] at w
    exact around_good (shift a b c _) w
  · rw [e i,e j,e k,e l] at w
    exact around_good (reflect a b c _) w.flip

theorem transfer {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (g : Good (fun i => H (K.curve (t i))-s)) : FourCuts K H s := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  exact ⟨_,_,_,_,ord a,ord b,ord c,
    (ord.monotone (show l ≤ 5 by omega)).trans_lt
      (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) 1)),w⟩
end Tame.Hull
