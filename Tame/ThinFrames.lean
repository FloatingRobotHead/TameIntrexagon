module

public import Tame.FrameImage
public import Tame.ActiveImage
public import Tame.AvoidLevels

@[expose] public section

/-!
# Choosing a weight to exclude countably many sets of frames

For a closed spatial set its active contacts form a compact totally
disconnected set. Whenever all four vertices of a frame are active,
each coordinate of a connected family of such frames must be constant.
One weight can therefore exclude all these frames at a fixed positive
level, simultaneously for a countable collection of closed sets.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w L : ℝ} {ι : Type*} [Countable ι]

/-- A compact set of frames whose four vertices lie in one prescribed
totally disconnected set is totally disconnected. -/
theorem thin_frames (τ w : ℝ) {A : Set Space} (hc : IsCompact A)
    (hd : IsTotallyDisconnected A) :
    let S := {v : range (vertices K (τ := τ) w) | ∀ j, v.val j ∈ A}
    IsCompact S ∧ IsTotallyDisconnected S := by
  let B := range (vertices K (τ := τ) w)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_range (vertices_continuous K w))
  have ev (j : Fin 4) : Continuous (fun v : B => v.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  constructor
  · change IsCompact {v : B | ∀ j, v.val j ∈ A}
    rw [setOf_forall]
    exact (isClosed_iInter fun j => hc.isClosed.preimage (ev j)).isCompact
  intro T sub conn x hx y hy
  apply Subtype.ext
  funext j
  let f : B → Space := fun v => v.val j
  have inc : f '' T ⊆ A := by
    rintro _ ⟨v,hv,rfl⟩
    exact sub hv j
  exact hd _ inc (conn.image f (ev j).continuousOn) (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- The active-contact conclusion requires no restriction on planar or
straight subarcs. The weight sees only the physical frame. -/
theorem avoid_active_frames (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (P : ι → Set Space) (closed : ∀ i, IsClosed (P i)) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x false * C x = L →
        ∀ i, ¬ ∀ j, vertices K w x j ∈ K.activeImage (P i) := by
  obtain ⟨g,descend⟩ := growth_on_vertices K ht hw hs
  let B := range (vertices K (τ := τ) w)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_range (vertices_continuous K w))
  let S (i : ι) := {v : B | ∀ j, v.val j ∈ K.activeImage (P i)}
  have small (i : ι) : IsCompact (S i) ∧ IsTotallyDisconnected (S i) :=
    thin_frames K τ w (K.activeImage_compact (P i))
      (K.activeImage_totallyDisconnected (closed i))
  obtain ⟨f,bounds,avoid⟩ := avoid_levels g g.continuous hL S
    (fun i => (small i).1) (fun i => (small i).2)
  let π : FrameBase τ → B := rangeFactorization (vertices K w)
  have cπ : Continuous π := (vertices_continuous K w).subtype_mk _
  refine ⟨f ∘ π, f.continuous.comp cπ, ?_, fun x => bounds (π x), ?_⟩
  · intro d u
    exact congrArg f (show π (topEdge d,u) = π (bottom d,u) from
      Subtype.ext (vertices_seam K w d u))
  intro x eq i hits
  apply avoid i (π x) hits
  exact (congrArg (fun z => z * f (π x)) (descend x)).trans eq

/-- Every contact is active if no nontrivial parameter interval maps into P. -/
theorem active_of_thin {P : Set Space} (closed : IsClosed P)
    (thin : ∀ a b : ℝ, a < b → ∃ t ∈ Icc a b, K.curve t ∉ P)
    {v : Space} (hv : v ∈ range K.curve) (hp : v ∈ P) : v ∈ K.activeImage P := by
  obtain ⟨t,rfl⟩ := hv
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
  refine ⟨hp,?_⟩
  intro ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s,⟨a,b⟩,out⟩ := thin t (t+ε/2) (by linarith)
  apply out
  refine sub (show s ∈ Metric.ball t ε from ?_)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem vertices_mem (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    vertices K w x j ∈ range K.curve := by
  fin_cases j
  · exact ⟨x.1.1.val,rfl⟩
  · exact ⟨x.1.1.val + gap w x false,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val + gap w x true,rfl⟩

/-- A countable family of closed sets, each containing no arc of the
given curve, can be excluded at a positive level of the first gap. -/
theorem avoid_frames (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (P : ι → Set Space) (closed : ∀ i, IsClosed (P i))
    (thin : ∀ i (a b : ℝ), a < b → ∃ t ∈ Icc a b, K.curve t ∉ P i) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x false * C x = L →
        ∀ i, ¬ ∀ j, vertices K w x j ∈ P i := by
  obtain ⟨C,cont,seam,bound,avoid⟩ := avoid_active_frames K ht hw hs hL P closed
  refine ⟨C,cont,seam,bound,?_⟩
  intro x eq i hits
  exact avoid x eq i fun j =>
    active_of_thin K (closed i) (thin i) (vertices_mem K w x j) (hits j)

end
end Tame.Ray.Box
