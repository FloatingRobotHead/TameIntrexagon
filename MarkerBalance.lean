module

public import Tame.FiveContacts

@[expose] public section

/-!
# Balancing two prescribed height signs

For each available pair, choose heights that preserve the crossing at
first order and place the marker strictly below the lifted plane. All
other heights can be zero.
-/
namespace Tame.Triangle
open Filter Topology

def Paired (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  (((∃ᶠ x in 𝓝 f, d < h x) ∨ (∃ᶠ x in 𝓝 g, d < h x)) ∧
    ((∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 t, d < h x))) ∨
  ((∃ᶠ x in 𝓝 e, h x < d) ∧ (∃ᶠ x in 𝓝 t, d < h x))

theorem Paired.balance {h : ℝ → ℝ} {d e f g t : ℝ} (p : Paired h d e f g t)
    {a z w b l m : ℝ} (ha : 0 < a) (hz : 0 < z) (hw : 0 < w)
    (hb : 0 < b) (hl : 0 < l) (hm : 0 < m) :
    ∃ E F G T : ℝ,
      (E ≠ 0 → ∃ᶠ x in 𝓝 e, 0 < (h x-d)*E) ∧
      (F ≠ 0 → ∃ᶠ x in 𝓝 f, 0 < (h x-d)*F) ∧
      (G ≠ 0 → ∃ᶠ x in 𝓝 g, 0 < (h x-d)*G) ∧
      (T ≠ 0 → ∃ᶠ x in 𝓝 t, 0 < (h x-d)*T) ∧
      z*G+w*F-a*E = T ∧
      0 < (b*z+l+m*(z/(z+w)))*G+(b*w+m*(w/(z+w)))*F-b*a*E := by
  have up {s c : ℝ} (ps : ∃ᶠ x in 𝓝 s, d < h x) (hc : 0 < c) :
      c ≠ 0 → ∃ᶠ x in 𝓝 s, 0 < (h x-d)*c :=
    fun _ => ps.mono fun _ hx => mul_pos (sub_pos.mpr hx) hc
  have stay (s : ℝ) : (0 : ℝ) ≠ 0 → ∃ᶠ x in 𝓝 s, 0 < (h x-d)*0 :=
    fun h0 => (h0 rfl).elim
  have fw := mul_pos hm (div_pos hw (add_pos hz hw))
  have gz := add_pos hl (mul_pos hm (div_pos hz (add_pos hz hw)))
  rcases p with ⟨pf | pg,pe | pt⟩ | ⟨ne,pt⟩
  · refine ⟨w,a,0,0,up pe hw,up pf ha,stay g,stay t,by ring,?_⟩
    linarith only [mul_pos fw ha]
  · refine ⟨0,1,0,w,stay e,up pf zero_lt_one,stay g,up pt hw,by ring,?_⟩
    linarith only [add_pos (mul_pos hb hw) fw]
  · refine ⟨z,0,a,0,up pe hz,stay f,up pg ha,stay t,by ring,?_⟩
    linarith only [mul_pos gz ha]
  · refine ⟨0,0,1,z,stay e,stay f,up pg zero_lt_one,up pt hz,by ring,?_⟩
    linarith only [add_pos (mul_pos hb hz) gz]
  · refine ⟨-1,0,0,a,?_,stay f,stay g,up pt ha,by ring,?_⟩
    · exact fun _ => ne.mono fun _ hx =>
        mul_pos_of_neg_of_neg (sub_neg.mpr hx) (neg_lt_zero.mpr zero_lt_one)
    · linarith only [mul_pos hb ha]

end Tame.Triangle
