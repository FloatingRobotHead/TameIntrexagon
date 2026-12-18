module

public import SweepTripleAxes
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Choosing a transverse sign without changing the sequence of scales

Subtract the longitudinal part from each coordinate projection. Among
the three resulting linear forms and their negatives, choose one with
largest value on the rear direction. A constant choice along a subsequence
stays positive whenever the limiting frame is noncollinear.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology Set
noncomputable section

abbrev SideIndex := Fin 3 × Bool

def along (D : Space) : Space →ₗ[ℝ] ℝ := by
  classical
  exact if h : D ≠ 0 then Classical.choose (Module.Projective.exists_dual_eq_one ℝ h) else 0

theorem along_one {D : Space} (h : D ≠ 0) : along D D = 1 := by
  rw [along,dif_pos h]
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℝ h)

theorem along_axis {U : Space} (h : U ≠ 0) : along (unitAxis U) U = ‖U‖ := by
  have pos := norm_pos_iff.mpr h
  have e : unitAxis U ≠ 0 := smul_ne_zero (inv_pos.mpr pos).ne' h
  have he : ‖U‖ • unitAxis U = U := by rw [unitAxis,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  calc
    _ = along (unitAxis U) (‖U‖ • unitAxis U) := by rw [he]
    _ = _ := by rw [map_smul,along_one e,smul_eq_mul,mul_one]

def across (D : Space) (j : SideIndex) : Space →ₗ[ℝ] ℝ :=
  let f := EuclideanSpace.projₗ j.1 - (D j.1) • along D
  if j.2 then f else -f

theorem across_axis {U : Space} (h : U ≠ 0) (j : SideIndex) : across (unitAxis U) j U = 0 := by
  obtain ⟨i,b⟩ := j
  have pos := norm_pos_iff.mpr h
  have eq : (unitAxis U) i * ‖U‖ = U i := by
    change (‖U‖⁻¹ * U i) * ‖U‖ = _
    field_simp
  cases b <;> simp [across,along_axis h,eq,EuclideanSpace.projₗ]

theorem max_index (D T : Space) :
    ∃ j : SideIndex, ∀ k : SideIndex, across D k T ≤ across D j T := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => across D k T)
    Finset.univ_nonempty
  exact ⟨j,fun k => hj k (Finset.mem_univ _)⟩

def index (D T : Space) : SideIndex := Classical.choose (max_index D T)
def label (z : Triple) (b : Bool) := (unitAxis (z.P-z.A),index (unitAxis (z.P-z.A)) (z.T b))

theorem finite_labels {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple} {P : Space}
    (fixed : ∀ i, (z i).P = P)
    (straight : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ s : Limit p b (μ ∘ φ) (z ∘ φ), ∀ᶠ i in atTop,
        P - (z (φ (s.φ i))).A ∈ Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    (range fun i => label (z i) b).Finite := by
  apply ((finite_axes fixed straight).prod (finite_univ (α := SideIndex))).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i,by simp [label,fixed]⟩,mem_univ _⟩

theorem largest_pos {U T : Space} (off : T ∉ Submodule.span ℝ {U}) (j : SideIndex)
    (max : ∀ k, across (unitAxis U) k T ≤ across (unitAxis U) j T) :
    0 < across (unitAxis U) j T := by
  by_contra! bad
  apply off
  let D := unitAxis U
  have eq : T = (along D T) • D := by
    ext i
    have p := (max (i,true)).trans bad
    have n := (max (i,false)).trans bad
    change T i - D i * along D T ≤ 0 at p
    change -(T i - D i * along D T) ≤ 0 at n
    change T i = along D T * D i
    linarith
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))

theorem index_limit {U T : Space} {w : ℕ → Space} (ct : Tendsto w atTop (𝓝 T))
    (off : T ∉ Submodule.span ℝ {U}) :
    ∃ j : SideIndex, (∃ᶠ i in atTop, index (unitAxis U) (w i) = j) ∧
      0 < across (unitAxis U) j T := by
  have often : ∃ᶠ i in atTop, ∃ j, index (unitAxis U) (w i) = j :=
    Frequently.of_forall fun i => ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp often
  obtain ⟨φ,mono,sub⟩ := extraction_of_frequently_atTop hj
  have lim (k : SideIndex) : Tendsto (fun i => across (unitAxis U) k (w (φ i))) atTop
      (𝓝 (across (unitAxis U) k T)) :=
    ((across (unitAxis U) k).continuous_of_finiteDimensional.tendsto _).comp
      (ct.comp mono.tendsto_atTop)
  refine ⟨j,hj,largest_pos off j (fun k => le_of_tendsto_of_tendsto' (lim k) (lim j) ?_)⟩
  intro i
  rw [← sub i]
  exact Classical.choose_spec (max_index _ _) k

def q (z : Triple) (b : Bool) :=
  slope (along (label z b).1) (across (label z b).1 (label z b).2) z.P z.V

def r (z : Triple) (b : Bool) :=
  slope (along (label z b).1) (across (label z b).1 (label z b).2) z.P z.G

def vm (z : Triple) (b : Bool) := along (label z b).1 (z.V - z.P)
def tg (z : Triple) (b : Bool) := along (label z b).1 (z.G - z.P)

end
end Tame.Ray.Box.ScaleArray.Sweep
