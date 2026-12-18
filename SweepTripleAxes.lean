module

public import SweepTripleExtract

@[expose] public section

/-!
# Finitely many oriented axes in the straight case

If every extracted limit has a straight neighborhood of its anchor,
then the normalized directions are eventually constant on a further
subsequence of every subsequence. This forces the full set of directions
to be finite. Including the finitely many early indices permits coloring
the unthinned sequence directly.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem finite_range_of_extractions {α : Type*} (f : ℕ → α)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (a : α), StrictMono ψ ∧
      ∀ᶠ i in atTop, f (φ (ψ i)) = a) : (range f).Finite := by
  by_contra bad
  have often (n : ℕ) : ∃ᶠ i in atTop, f i ∉ f '' Iic n := by
    intro fail
    obtain ⟨N,hN⟩ := eventually_atTop.mp fail
    apply bad
    apply ((finite_Iic (max n N)).image f).subset
    rintro _ ⟨i,rfl⟩
    rcases le_total i N with hi|hi
    · exact ⟨i,hi.trans (le_max_right _ _),rfl⟩
    obtain ⟨j,hj,eq⟩ := not_not.mp (hN i hi)
    exact ⟨j,mem_Iic.mpr ((mem_Iic.mp hj).trans (le_max_left n N)),eq⟩
  obtain ⟨φ,hφ,avoid⟩ := extraction_forall_of_frequently often
  obtain ⟨ψ,a,hψ,late⟩ := h φ hφ
  obtain ⟨i,hi⟩ := late.exists
  obtain ⟨j,hj,le⟩ := (late.and (hψ.tendsto_atTop.eventually (eventually_ge_atTop (φ (ψ i))))).exists
  exact avoid (ψ j) ⟨φ (ψ i),le,hi.trans hj.symm⟩

def unitAxis (U : Space) := ‖U‖⁻¹ • U

theorem axis_const {X : ℕ → Space} {U : Space} {a : ℝ}
    (hu : U ≠ 0) (ha : 0 < a) (cx : Tendsto X atTop (𝓝 (a • U)))
    (line : ∀ᶠ i in atTop, X i ∈ Submodule.span ℝ {U}) :
    ∀ᶠ i in atTop, unitAxis (X i) = unitAxis U := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  have cl : Tendsto (fun i => l (X i)) atTop (𝓝 a) := by
    simpa only [Function.comp_def,map_smul,smul_eq_mul,hl,mul_one] using
      (l.continuous_of_finiteDimensional.tendsto _).comp cx
  filter_upwards [line,cl.eventually_const_lt ha] with i hi pos
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  have pr : 0 < r := by simpa only [← hr,map_smul,smul_eq_mul,hl,mul_one] using pos
  unfold unitAxis
  rw [← hr,norm_smul_of_nonneg pr.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ pr.ne',mul_one]

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple} {P : Space}

theorem Limit.axis_const (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P)
    (line : ∀ᶠ i in atTop, P - (z (s.φ i)).A ∈
      Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    ∀ᶠ i in atTop, unitAxis (P - (z (s.φ i)).A) = unitAxis (longitudinal s.A s.W s.Z p) := by
  have ct := s.tracks.first_hit.sub s.ca
  simp only [fixed,add_sub_cancel_left] at ct
  exact Sweep.axis_const s.nonzero (zero_lt_one.trans s.order.1) ct line

theorem finite_axes (fixed : ∀ i, (z i).P = P)
    (straight : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ s : Limit p b (μ ∘ φ) (z ∘ φ), ∀ᶠ i in atTop,
        P - (z (φ (s.φ i))).A ∈ Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    (range fun i => unitAxis (P - (z i).A)).Finite := by
  apply finite_range_of_extractions
  intro φ hφ
  obtain ⟨s,line⟩ := straight φ hφ
  exact ⟨s.φ,_,s.mono,s.axis_const (fun i => fixed (φ i)) line⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
