module

public import SweepTripleLabels
public import SweepScaleLimits

@[expose] public section

/-!
# Uniform straight-case estimates on the original sequence

Coordinate labels, a common interval of slope ratios and station gaps
are obtained before choosing the pair of scales.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

def Straight (p : ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) (P : Space) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ s : Limit p b (μ ∘ φ) (z ∘ φ),
      transverse s.W s.Z b ∉ Submodule.span ℝ {longitudinal s.A s.W s.Z p} ∧
      ∀ᶠ i in atTop, P - (z (φ (s.φ i))).A ∈ Submodule.span ℝ {longitudinal s.A s.W s.Z p}

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple} {P : Space}

theorem Limit.label_bounds (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P)
    (off : transverse s.W s.Z b ∉ Submodule.span ℝ {longitudinal s.A s.W s.Z p})
    (line : ∀ᶠ i in atTop, P - (z (s.φ i)).A ∈ Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    ∃ (ψ : ℕ → ℕ) (c C : ℝ), StrictMono ψ ∧ 0 < c ∧ c < C ∧ ∀ᶠ i in atTop,
      c * μ (ψ i) < r (z (ψ i)) b ∧ r (z (ψ i)) b < q (z (ψ i)) b ∧
      q (z (ψ i)) b < C * μ (ψ i) := by
  let U := longitudinal s.A s.W s.Z p
  let D := unitAxis U
  obtain ⟨j,hj,pos⟩ := index_limit s.tracks.transverse off
  obtain ⟨φ,mono,eq⟩ := extraction_of_frequently_atTop hj
  let l := along D
  let x := across D j
  have hl : 0 < l U := (norm_pos_iff.mpr s.nonzero).trans_eq (along_axis s.nonzero).symm
  have hx : x U = 0 := across_axis s.nonzero j
  have hd : 0 < area l x U (transverse s.W s.Z b) := by
    rw [area,hx,zero_mul,sub_zero]
    exact mul_pos hl pos
  have axis : ∀ᶠ i in atTop, x ((z (s.φ i)).A - (z (s.φ i)).P) = 0 := by
    filter_upwards [line] with i hi
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hi
    rw [fixed,← neg_sub,← ha,map_neg,map_smul,show x (longitudinal s.A s.W s.Z p) = 0 from hx,
      smul_zero,neg_zero]
  obtain ⟨c,C,hc,hcc,late⟩ := s.tracks.straight_bounds l x hl s.order.1.le
    s.order.2.1 s.order.2.2 hd axis
  refine ⟨s.φ ∘ φ,c,C,s.mono.comp mono,hc,hcc,?_⟩
  filter_upwards [mono.tendsto_atTop.eventually late,
    mono.tendsto_atTop.eventually (s.axis_const fixed line)] with i hi axis_eq
  have lab : label (z (s.φ (φ i))) b = (D,j) := by
    unfold label
    rw [fixed,axis_eq]
    exact Prod.ext rfl (eq i)
  simp only [Function.comp_apply,r,q,lab]
  exact hi

theorem Limit.station_bounds (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P)
    (line : ∀ᶠ i in atTop, P - (z (s.φ i)).A ∈ Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ i in atTop,
      c < vm (z (s.φ i)) b ∧ c < tg (z (s.φ i)) b - vm (z (s.φ i)) b ∧
      tg (z (s.φ i)) b < C := by
  let U := longitudinal s.A s.W s.Z p
  let l := along (unitAxis U)
  have hl : 0 < l U := (norm_pos_iff.mpr s.nonzero).trans_eq (along_axis s.nonzero).symm
  let v := (s.v-s.a) * l U
  let t := (s.g-s.a) * l U
  have hv : 0 < v := mul_pos (sub_pos.mpr s.order.2.1) hl
  have ht : v < t := mul_lt_mul_of_pos_right (sub_lt_sub_right s.order.2.2 _) hl
  have cv : Tendsto (fun i => vm (z (s.φ i)) b) atTop (𝓝 v) := by
    apply (s.tracks.long_middle l).congr'
    filter_upwards [s.axis_const fixed line] with i hi
    simp only [vm,label,fixed,hi]
    rfl
  have ct : Tendsto (fun i => tg (z (s.φ i)) b) atTop (𝓝 t) := by
    apply (s.tracks.long_last l).congr'
    filter_upwards [s.axis_const fixed line] with i hi
    simp only [tg,label,fixed,hi]
    rfl
  let c := min v (t-v) / 2
  have pc : 0 < c := half_pos (lt_min hv (sub_pos.mpr ht))
  have lo := half_lt_self (lt_min hv (sub_pos.mpr ht))
  have first : c < v := lo.trans_le (min_le_left _ _)
  have gap : c < t-v := lo.trans_le (min_le_right _ _)
  exact ⟨c,t+1,pc,first.trans (ht.trans (lt_add_one _)),(cv.eventually_const_lt first).and
    (((ct.sub cv).eventually_const_lt gap).and (ct.eventually_lt_const (lt_add_one t)))⟩

theorem straight_data (pos : ∀ i, 0 < μ i) (fixed : ∀ i, (z i).P = P)
    (ok : Straight p b μ z P) :
    (range fun i => label (z i) b).Finite ∧
    (∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ i in atTop,
      c * μ i < r (z i) b ∧ r (z i) b < q (z i) b ∧ q (z i) b < C * μ i) ∧
    (∃ δ M : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      δ ≤ vm (z i) b ∧ vm (z i) b + δ ≤ tg (z i) b ∧ tg (z i) b ≤ M) := by
  refine ⟨finite_labels (p := p) (μ := μ) fixed ?_,Triangle.uniform_slope_bounds pos ?_,?_⟩
  · intro φ hφ
    obtain ⟨s,_,line⟩ := ok φ hφ
    exact ⟨s,line⟩
  · intro φ hφ
    obtain ⟨s,off,line⟩ := ok φ hφ
    exact s.label_bounds (fun i => fixed (φ i)) off line
  · let v i := vm (z i) b
    let t i := tg (z i) b
    have sub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (c C : ℝ),
        StrictMono ψ ∧ 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
          c * 1 < min (v (φ (ψ n))) (t (φ (ψ n)) - v (φ (ψ n))) ∧
          min (v (φ (ψ n))) (t (φ (ψ n)) - v (φ (ψ n))) < t (φ (ψ n)) ∧
          t (φ (ψ n)) < C * 1 := by
      intro φ hφ
      obtain ⟨s,_,line⟩ := ok φ hφ
      obtain ⟨c,C,hc,hC,late⟩ := s.station_bounds (fun i => fixed (φ i)) line
      refine ⟨s.φ,c,C,s.mono,hc,hC,?_⟩
      filter_upwards [late] with i hi
      rw [mul_one,mul_one]
      exact ⟨lt_min hi.1 hi.2.1,(min_le_left _ _).trans_lt (sub_pos.mp (hc.trans hi.2.1)),hi.2.2⟩
    obtain ⟨c,C,hc,_,late⟩ := Triangle.uniform_slope_bounds (μ := fun _ => 1)
      (q := t) (r := fun i => min (v i) (t i - v i)) (fun _ => one_pos) sub
    refine ⟨c,C,hc,?_⟩
    filter_upwards [late] with i hi
    rw [mul_one,mul_one,lt_min_iff] at hi
    exact ⟨hi.1.1.le,(le_sub_iff_add_le'.mp hi.1.2.le),hi.2.2.le⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
