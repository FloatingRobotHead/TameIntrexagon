module

public import ClosedTests

@[expose] public section

/-!
# Comparing gap coordinates at two widths

Re-express both gaps in the coordinates of a fixed box. Clamping gives a
continuous map on the whole incoming box. Where both physical gaps fit in
the fixed box, this map preserves the four vertices and every raw equation
provided the multipliers and perturbations agree at the two records.
-/

namespace Tame.Ray.Box
open Set
noncomputable section

variable {τ w : ℝ}

/-- The initial parameter and the separation of the two basepoints stay fixed. -/
def retrim (_hs : w < 1/2) (v : ℝ) (x : FrameBase τ) : FrameBase τ :=
  (x.1, fun i => projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w)))

theorem retrim_continuous (hs : w < 1/2) (v : ℝ) :
    Continuous (retrim (τ := τ) hs v) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    continuous_projIcc.comp (((gap_continuous v i).sub continuous_const).div_const _))

theorem retrim_seam (hs : w < 1/2) (v : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    ∃ u', retrim hs v (topEdge d,u) = (topEdge d,u') ∧
      retrim hs v (bottom d,u) = (bottom d,u') :=
  ⟨(retrim hs v (topEdge d,u)).2,rfl,rfl⟩

theorem retrim_gap (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    gap w (retrim hs v x) i = gap v x i := by
  have pos : 0 < 1 - 2*w := by linarith
  have bounds : (gap v x i - w) / (1 - 2*w) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (mem i).1) pos.le,
      (div_le_iff₀ pos).mpr (by linarith [(mem i).2])⟩
  change w + (1 - 2*w) * (projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w))).val =
    gap v x i
  rw [projIcc_of_mem _ bounds]
  dsimp
  rw [mul_div_cancel₀ _ pos.ne', add_sub_cancel]

theorem retrim_congr (hs : w < 1/2) {v v' : ℝ} {x y : FrameBase τ}
    (base : x.1 = y.1) (g : ∀ i, gap v x i = gap v' y i) :
    retrim hs v x = retrim hs v' y := by
  unfold retrim
  simp only [base,g]

theorem retrim_vertices (K : Knot) (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) :
    vertices K w (retrim hs v x) = vertices K v x := by
  unfold vertices
  rw [retrim_gap hs mem,retrim_gap hs mem]
  rfl

theorem retrim_growth (K : Knot) (hw : 0 < w) (hs : w < 1/2) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1/2) {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    growth K hw hs (retrim hs v x) i = growth K hv hv' x i := by
  have same : chord K w (retrim hs v x) = chord K v x := by
    unfold chord
    rw [retrim_gap hs mem]
    rfl
  unfold growth increase
  rw [wz_line,wz_line,same,retrim_gap hs mem]
  rfl

end
end Tame.Ray.Box

namespace Tame.Ray.Split
open Set Box
noncomputable section

theorem raw_retrim {K : Knot} {τ w v : ℝ} {hv : 0 < v} {hv' : v < 1/2}
    {ρ σ c η p μ : ℝ} {κ : Time} {E E' : Errors τ} {C C' : Bool → FrameBase τ → ℝ}
    {l : Bool → ℝ} {z : TestPoint τ} (hw : 0 < w) (hs : w < 1/2)
    (hz : z ∈ RawTest K hv hv' ρ σ c η p μ κ E C l)
    (mem : ∀ i, gap v z.1 i ∈ Icc w (1-w))
    (ce : ∀ i, C' i (retrim hs v z.1) = C i z.1)
    (ee : ∀ i r, E' i (retrim hs v z.1) r = E i z.1 r) :
    (retrim hs v z.1,z.2) ∈ RawTest K hw hs ρ σ c η p μ κ E' C' l ∧
    vertices K w (retrim hs v z.1) = vertices K v z.1 := by
  have e (i) : offset hw hs (retrim hs v z.1) i = offset hv hv' z.1 i :=
    Subtype.ext (retrim_gap hs mem i)
  have same (i r) : pair K hw hs c η p μ κ E' i (retrim hs v z.1) r =
      pair K hv hv' c η p μ κ E i z.1 r := by
    unfold pair
    rw [e,e,ee]
    rfl
  obtain ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩ := hz
  refine ⟨⟨?_,gaps,apart,hr,hs',?_,?_,pr,ps⟩,retrim_vertices K hs mem⟩
  · intro i
    exact (congrArg₂ (· * ·) (retrim_growth K hw hs hv hv' mem i) (ce i)).trans (levels i)
  · exact (same false _).trans red
  exact (same true _).trans blue

end
end Tame.Ray.Split
