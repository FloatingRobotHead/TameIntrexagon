module

public import SweepFixedSlice
public import SweepTripleExtract

@[expose] public section

/-!
# A strict pentagon from a transverse alternating limit

The two rear vertices straddle the limiting line by the frame relation.
The first-order area inequality gives the required sign at the middle
contact. A fixed point E on this side therefore works for the entire
tail of the extracted sequence.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}
  {P E M : Space} {C : Set Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}


theorem Limit.fixed_position (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P) :
    P = s.A + s.a • longitudinal s.A s.W s.Z p := by
  have cp : Tendsto (fun i => (z (s.φ i)).P) atTop (𝓝 P) := by
    simp only [fixed]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique cp s.tracks.first_hit

private theorem Limit.fixed_aux (s : Limit p b μ z) {Q : ℕ → Space} (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (off : H M ≠ d) (he : H E = d) (base : H P = d)
    (plane : ∀ F ∈ C, H F = d) (on : ∀ᶠ i in atTop, H (Q i) = d ∧ H (z (s.φ i)).G = d)
    (cc : IsCompact C) (conn : IsPreconnected C) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < area l x (longitudinal s.A s.W s.Z p) (transverse s.W s.Z b))
    (converge : Tendsto Q atTop (𝓝 (s.A + s.v • longitudinal s.A s.W s.Z p)))
    (sg : ∀ᶠ i in atTop, 0 < x (E-P) * (slope l x P (Q i) - slope l x P (z (s.φ i)).G)) :
    ∀ᶠ i in atTop, ∃ F ∈ C, Triangle.StrictAt ![E,Q i,F,(z (s.φ i)).G,P] M := by
  let U := longitudinal s.A s.W s.Z p
  have lim : P = s.A + s.a • U := s.fixed_position fixed
  have axis (j : ℝ) : x (s.A + j • U - P) = 0 := by
    change x U = 0 at ax
    rw [lim]
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ax,mul_zero,add_zero,sub_self]
  have blend : x ((1-p) • s.W + p • s.Z - P) = 0 := by
    have e : s.A + (1:ℝ) • U = (1-p) • s.W + p • s.Z := by
      unfold U longitudinal
      rw [one_smul,add_sub_cancel]
    rw [← e]
    exact axis 1
  have apart : x (s.Z-s.W) ≠ 0 := by
    intro e
    unfold area at hd
    rw [ax,zero_mul,sub_zero] at hd
    cases b <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,map_neg,e,neg_zero,
      mul_zero,lt_self_iff_false] at hd
  have long (j : ℝ) : l (s.A + j • U - P) = (j-s.a)*l U := by
    rw [lim]
    simp only [map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have first : 0 < l (s.A + s.v • U - P) := by
    rw [long]
    exact mul_pos (sub_pos.mpr s.order.2.1) hl
  have second : l (s.A + s.v • U - P) < l (s.A + s.g • U - P) := by
    rw [long,long]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right s.order.2.2 _) hl
  refine fixed_pentagons off he base plane on
    cc conn (straddle_of_blend hw hz hp hs blend apart) behind converge
    s.tracks.last_hit (axis s.v) (axis s.g) first second sg

theorem Limit.fixed_cross (s : Limit p b μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (off : H M ≠ d) (he : H E = d) (base : H P = d)
    (plane : ∀ F ∈ C, H F = d) (on : ∀ᶠ i in atTop, H (z i).V = d ∧ H (z i).G = d)
    (cc : IsCompact C) (conn : IsPreconnected C) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < area l x (longitudinal s.A s.W s.Z p) (transverse s.W s.Z b))
    (pos : 0 < x (E-P)) :
    ∀ᶠ i in atTop, ∃ F ∈ C, Triangle.StrictAt ![E,(z (s.φ i)).V,F,(z (s.φ i)).G,P] M := by
  refine s.fixed_aux hp hs fixed off he base plane (s.mono.tendsto_atTop.eventually on)
    cc conn hw hz behind hl ax hd s.tracks.middle_hit ?_
  filter_upwards [s.tracks.same_side l x hl s.order.1.le s.order.2.1 s.order.2.2 hd] with i hi
  have lt := hi.2.2.2.2
  rw [fixed] at lt
  exact mul_pos pos (sub_pos.mpr lt)

/-- The opposite side uses the limiting middle point. A nonpositive anchor
forces the last hit to have strictly positive slope. -/
theorem Limit.negative_cross (s : Limit p b μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (off : H M ≠ d) (he : H E = d) (base : H P = d)
    (plane : ∀ F ∈ C, H F = d) (on : ∀ᶠ i in atTop, H (z i).V = d ∧ H (z i).G = d)
    (cc : IsCompact C) (conn : IsPreconnected C) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < area l x (longitudinal s.A s.W s.Z p) (transverse s.W s.Z b))
    (side : ∀ᶠ i in atTop, x ((z (s.φ i)).A - P) ≤ 0)
    (neg : x (E-P) < 0) :
    ∀ᶠ i in atTop, ∃ F ∈ C, Triangle.StrictAt 
      ![E,s.A + s.v • longitudinal s.A s.W s.Z p,F,(z (s.φ i)).G,P] M := by
  let U := longitudinal s.A s.W s.Z p
  let Q := s.A + s.v • U
  have late := s.mono.tendsto_atTop.eventually on
  have atQ : H Q = d := by
    apply tendsto_nhds_unique ((H.continuous_of_finiteDimensional.tendsto _).comp
      s.tracks.middle_hit)
    apply tendsto_const_nhds.congr'
    filter_upwards [late] with i hi
    exact hi.1.symm
  have qs : slope l x P Q = 0 := by
    change x U = 0 at ax
    rw [slope,s.fixed_position fixed]
    change x (s.A + s.v • U - (s.A + s.a • U)) / _ = 0
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ax,mul_zero,add_zero,sub_self,zero_div]
  refine s.fixed_aux (Q := fun _ => Q) hp hs fixed off he base plane
    (late.mono fun _ h => ⟨atQ,h.2⟩) cc conn hw hz behind hl ax hd tendsto_const_nhds ?_
  have a : ∀ᶠ i in atTop, x ((z (s.φ i)).A - (z (s.φ i)).P) ≤ 0 := by
    simpa only [fixed] using side
  filter_upwards [s.tracks.one_sided l x hl s.order.1.le s.order.2.1 s.order.2.2 hd a]
    with i hi
  have pos := hi.1
  rw [fixed] at pos
  rw [qs,zero_sub]
  exact mul_pos_of_neg_of_neg neg (neg_lt_zero.mpr pos)

end
end Tame.Ray.Box.ScaleArray.Sweep
