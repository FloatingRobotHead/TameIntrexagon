module
public import Relative

/-!
# Lifting the winding-one disk through a compact exterior

The bound R is chosen after the continuous disk. The conclusion applies
to every presentation of the compact exterior by a finite three-dimensional
complex. No triangulation of the original continuous disk is required.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Metric
noncomputable section

def exterior (F : Domain → R3) (R : ℝ) :=
  closedBall (0 : R3) R \ F '' OpenTube

def inside (F : Domain → R3) (R : ℝ) :=
  ball (0 : R3) R \ F '' Tube

variable {F : Domain → R3} {R : ℝ} {m : ℤ} {f : StandardDisk → R3}

theorem inside_open (cf : Continuous F) (R : ℝ) : IsOpen (inside F R) :=
  isOpen_ball.sdiff (compact_tube.image cf).isClosed

theorem slope_in (F : Domain → R3) (m : ℤ) (t : T) : slope F m t ∈ F '' Tube :=
  ⟨(t,rim (m • t)),by simp [Tube],rfl⟩

theorem slope_out (hi : InjOn F DoubleTube) (m : ℤ) (t : T) :
    slope F m t ∉ F '' OpenTube := by
  rintro ⟨x,hx,e⟩
  have h : ‖x.2‖ < 1 := hx
  have eq : x = (t,rim (m • t)) := unit_inj F hi h.le (by simp [Tube]) e
  rw [eq,rim_norm] at h
  exact lt_irrefl _ h

theorem ProperMap.in_exterior (h : ProperMap F m f) (hi : InjOn F DoubleTube)
    (bound : range f ⊆ ball (0 : R3) R) : range f ⊆ exterior F R := by
  rintro _ ⟨z,rfl⟩
  refine ⟨ball_subset_closedBall (bound (mem_range_self z)),?_⟩
  rcases disk_cases z with ⟨s,rfl⟩|hz
  · rw [h.boundary]
    exact slope_out hi m s
  rintro ⟨x,hx,e⟩
  exact h.proper z hz ⟨x,le_of_lt (show ‖x.2‖ < 1 from hx),e⟩

theorem ProperMap.inside_iff (h : ProperMap F m f) (bound : range f ⊆ ball (0 : R3) R)
    (z : StandardDisk) : f z ∈ inside F R ↔ ‖z.val‖ < 1 := by
  refine ⟨fun hz => ?_,fun hz => ⟨bound (mem_range_self _),h.proper z hz⟩⟩
  rcases disk_cases z with ⟨s,rfl⟩|hlt
  · exact False.elim (hz.2 (by rw [h.boundary]; exact slope_in F m s))
  exact hlt

/-- A realization of the compact exterior. The dimension bound is
expressed by the number of nonzero barycentric coordinates. -/
structure Presentation (F : Domain → R3) (R : ℝ) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4
  e : ↥K.points → R3
  emb : IsEmbedding e
  image : range e = exterior F R

attribute [instance] Presentation.finite

namespace Presentation

variable (P : Presentation F R)

def openPart := P.e ⁻¹' inside F R

theorem op (cf : Continuous F) : IsOpen P.openPart :=
  (inside_open cf _).preimage P.emb.continuous

theorem coordinates (cf : Continuous f) (sub : range f ⊆ exterior F R) :
    ∃ g : StandardDisk → ↥P.K.points, Continuous g ∧ ∀ z, P.e (g z) = f z := by
  rw [← P.image] at sub
  choose g hg using fun z => sub (mem_range_self (f := f) z)
  exact ⟨g,P.emb.continuous_iff.mpr ((show P.e ∘ g = f from funext hg).symm ▸ cf),hg⟩

structure Rise (f : StandardDisk → R3) where
  g : StandardDisk → ↥P.K.points
  cg : Continuous g
  down : ∀ z, P.e (g z) = f z
  n : ℕ
  L : StarGraph P.K g (1/8) n
  B : Stage ↥L.block
  j : ℕ
  last : L.Last B j
  r : Projection L.stage B

theorem rise (cf : Continuous f) (sub : range f ⊆ exterior F R) :
    Nonempty (P.Rise f) := by
  obtain ⟨g,cg,hg⟩ := P.coordinates cf sub
  obtain ⟨n,⟨L⟩⟩ := StarGraph.exists_of_three (K := P.K) (a := 1/8) cg
    (by norm_num) (by norm_num) P.dim
  obtain ⟨B,j,last⟩ := L.lift cg
  obtain ⟨r,_⟩ := last.projection
  exact ⟨⟨g,cg,hg,n,L,B,j,last,r⟩⟩

namespace Rise
variable {P} (H : P.Rise f)

def disk := H.B.f ∘ H.L.graph
def curve := H.disk ∘ diskBoundary
def interiorSet := regularPart H.r.q P.openPart

theorem down_disk (z : StandardDisk) : P.e (H.r.q (H.disk z)) = f z := by
  change P.e (H.r.q (H.B.f (H.L.graph z))) = _
  rw [H.r.proj]
  exact H.down z

theorem locally : IsLocalHomeomorphOn H.r.q (range H.disk) :=
  H.L.graph_charts H.last.full H.last.tracks H.r

theorem interior_open (cf : Continuous F) : IsOpen H.interiorSet :=
  regularPart_open H.r.cont (P.op cf)

theorem proper (h : ProperMap F m f) (bound : range f ⊆ ball (0 : R3) R)
    (z : StandardDisk) : H.disk z ∈ H.interiorSet ↔ ‖z.val‖ < 1 := by
  have eq : H.r.q (H.disk z) ∈ P.openPart ↔ ‖z.val‖ < 1 := by
    change P.e (H.r.q (H.disk z)) ∈ inside F R ↔ _
    rw [H.down_disk,h.inside_iff bound]
  exact ⟨fun hx => eq.mp hx.1,fun hz => ⟨eq.mpr hz,H.locally _ (mem_range_self _)⟩⟩

theorem embedded (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m)) :
    IsClosedEmbedding H.curve := by
  apply H.last.closed_boundary
  have cb : Continuous diskBoundary :=
    diskPoint_spans.1.comp (continuous_id.prodMk continuous_const)
  apply (H.cg.comp cb).isClosedEmbedding
  intro s t eq
  apply em.injective
  rw [← h.boundary,← h.boundary,← H.down,← H.down]
  exact congrArg P.e eq

theorem collar (h : ProperMap F m f) (z w : StandardDisk) (hz : 1/2 < ‖z.val‖)
    (eq : H.disk z = H.disk w) : z = w :=
  h.isolated z w hz ((H.down_disk z).symm.trans
    ((congrArg (P.e ∘ H.r.q) eq).trans (H.down_disk w)))

theorem top_disk (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (M : MarkedCut H.curve)
    (charts : HasHalfBoxes H.interiorSetᶜ) : Spans H.curve H.interiorSet := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : CompactSpace H.B.X := H.last.full.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  exact M.proper H.last.terminal.1 (H.embedded h em).isEmbedding (H.interior_open cf) charts

end Rise
end Presentation

/-- The radius works for every larger box. Compactness is used only
after obtaining the ordinary-space disk with its isolated collar. -/
theorem winding_one_exterior (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    TotalOne (OnePoint.some ∘ F) ↔
    ∃ m f, ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, F '' Tube ∪ range f ⊆ ball (0 : R3) R ∧
      range f ⊆ exterior F R ∧ ∀ P : Presentation F R, Nonempty (P.Rise f) := by
  constructor
  · intro h
    obtain ⟨m,em,f,hf⟩ := (winding_one_disk r3_dim cf hi ho).mp h
    obtain ⟨R₀,b⟩ := ((compact_tube.image cf).union
      (isCompact_range hf.cont)).isBounded.subset_ball 0
    refine ⟨m,f,hf,em,R₀,fun R hR => ?_⟩
    have s := b.trans (ball_subset_ball hR)
    have u := hf.in_exterior hi (subset_union_right.trans s)
    exact ⟨s,u,fun P => P.rise hf.cont u⟩
  rintro ⟨m,f,h,em,_⟩
  exact (winding_one_disk r3_dim cf hi ho).mpr ⟨m,em,f,h⟩

end
end WeakSakuma
end
