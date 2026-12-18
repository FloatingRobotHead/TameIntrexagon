module

public import Tame.Statement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Small cells and paths in the parameter cube

The index certifying local constancy can vary from cell to cell. A
Lebesgue number gives a common spacing in every coordinate. The grid
is defined on all natural indices by stopping at the upper face.
-/
namespace Tame.Grid
open Set Filter Topology
variable {ι : Type} [Fintype ι]

theorem mesh_monotone (g : ι → (ι → Time) → ZMod 2)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ Monotone t ∧ (∀ n ≥ N, t n = 1) ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  choose idx hidx using locality
  let U (x : ι → Time) := interior {y | g (idx x) y = g (idx x) x}
  have cover : univ ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hidx x)⟩
  obtain ⟨δ,pos,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => isOpen_interior) cover
  have h : (0:ℝ) ≤ 1 := zero_le_one
  have step := half_pos pos
  let t := Icc.addNSMul h (δ / 2)
  have mono : Monotone t := Icc.monotone_addNSMul h step.le
  obtain ⟨N,stop⟩ := Icc.addNSMul_eq_right h step
  refine ⟨N,t,Subtype.ext (Icc.addNSMul_zero h),mono,
    fun n hn => Subtype.ext (stop n hn),?_⟩
  intro p
  obtain ⟨x,sub⟩ := ball (t ∘ p) trivial
  have eq (y) (hy : dist y (t ∘ p) < δ) : g (idx x) y = g (idx x) x :=
    show y ∈ {z | g (idx x) z = g (idx x) x} from interior_subset (sub (Metric.mem_ball.mpr hy))
  refine ⟨idx x, fun q hq => (eq (t ∘ q) ?_).trans (eq _ (by simpa using pos)).symm⟩
  apply (dist_pi_lt_iff pos).mpr
  intro j
  have range : t (q j) ∈ Icc (t (p j)) (t (p j + 1)) :=
    ⟨mono (hq j).1,mono (hq j).2⟩
  exact (Icc.abs_sub_addNSMul_le h step.le _ range).trans_lt (half_lt_self pos)

theorem mesh (g : ι → (ι → Time) → ZMod 2)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ t N = 1 ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  obtain ⟨N,t,ht,_,stop,cell⟩ := mesh_monotone g locality
  exact ⟨N,t,ht,stop N le_rfl,cell⟩

/-- Coordinate interpolation stays in every open ball about its starting point
that contains its target, including at the boundary of the parameter cube. -/
theorem local_join {U : Set (ι → Time)} (op : IsOpen U) {x : ι → Time} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, JoinedIn U x y := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x pos] with y hy
  let f (t : unitInterval) (i : ι) := Icc.convexComb (x i) (y i) t
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    unfold f Icc.convexComb
    fun_prop
  let path : Path x y := ⟨⟨f,cf⟩,by ext i; simp [f],by ext i; simp [f]⟩
  refine ⟨path,fun t => sub (Metric.mem_ball.mpr ?_)⟩
  apply (dist_pi_lt_iff pos).mpr
  intro i
  have close := (dist_pi_lt_iff pos).mp (Metric.mem_ball.mp hy) i
  change dist (Icc.convexComb (x i) (y i) t) (x i) < δ
  rw [Subtype.dist_eq,Real.dist_eq,Icc.coe_convexComb,
    show (1 - (t:ℝ)) * (x i : ℝ) + (t:ℝ) * (y i : ℝ) - (x i : ℝ) =
      (t:ℝ) * ((y i : ℝ) - (x i : ℝ)) by ring,
    abs_mul,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt close

end Tame.Grid
