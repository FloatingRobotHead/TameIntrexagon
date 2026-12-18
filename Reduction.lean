module
public import Descent

/-!
# What a counterexample to the exterior disk conclusion must do

The conclusion below is topological. Each geometric hypothesis is
separate. In particular, the finite crossing charts for the projected
disk are not obtained from local injectivity alone.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

def ExteriorDisk (F : Domain → R3) (m : ℤ) :=
  Spans (slope F m) (F '' Tube)ᶜ

def CoreDisk (F : Domain → R3) : Prop :=
  ∃ g : StandardDisk → R3, IsClosedEmbedding g ∧ ∀ s, g (diskBoundary s) = F (s,0)

/-- A relative perturbation in the full cover, supported away from
the prescribed rim. The conclusion concerns the old immersed sheets
and their transverse neighborhoods, before any surgery. -/
def CanPerturb {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
    {a : T → X} {U : Set X} (D : Upstairs p a U) : Prop :=
  ∀ W : Set C(StandardDisk, p.E), IsOpen W → (⟨D.d,D.emb.continuous⟩ : C(StandardDisk, p.E)) ∈ W →
    ∃ E : Upstairs p a U, (⟨E.d,E.emb.continuous⟩ : C(StandardDisk, p.E)) ∈ W ∧
      (∃ b : ℝ, b < 1 ∧ ∀ z : StandardDisk, b < ‖z.val‖ → E.d z = D.d z) ∧
      Nonempty (BandProjection E.shadow U)

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R}

theorem core_of_exterior (cf : Continuous F) (hi : InjOn F DoubleTube)
    (h : ProperMap F m f) (d : ExteriorDisk F m) : CoreDisk F := by
  obtain ⟨g,eg,bg,og⟩ := d
  exact core_of_one_disk cf hi h eg.isEmbedding (fun s => (bg s).trans (h.boundary s).symm) og

namespace Presentation.Rise
variable (H : P.Rise f)

def rimSource := H.L.graph ∘ diskBoundary

abbrev Breakdown := Failure H.L.stage H.B H.j H.rimSource P.openPart

theorem exterior_or_failure (h : ProperMap F m f)
    (top : Spans H.curve H.interiorSet) : ExteriorDisk F m ∨ Nonempty H.Breakdown := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  refine (descend_or_fail H.last.chain H.rimSource P.openPart H.r top).imp_left ?_
  rintro ⟨d,ed,bd,od⟩
  refine ⟨P.e ∘ d,(P.emb.continuous.comp ed.continuous).isClosedEmbedding
    (P.emb.injective.comp ed.injective),fun s => ?_,fun z hz => (od z hz).2⟩
  exact (congrArg P.e (bd s)).trans ((H.down _).trans (h.boundary s))

theorem at_failure (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (W : H.Breakdown) :
    W.i < H.j ∧ H.j ≤ H.n.choose 2 ∧
    (collisions W.up.shadow).Nonempty ∧ IsCompact (collisions W.up.shadow) ∧
    AtMostTwo W.up.shadow ∧ IsLocallyInjective W.up.shadow ∧
    (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z w : StandardDisk, r < ‖z.val‖ →
      W.up.shadow z = W.up.shadow w → z = w) ∧
    IsEmpty (BandProjection W.up.shadow (regularPart W.r.q P.openPart)) ∧
    ¬ CanPerturb W.up := by
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have inj : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  obtain ⟨ia,oa⟩ := rim_at_level W.r H.rimSource P.openPart inj out
  obtain ⟨a,b,c,d,e,g⟩ := W.up.obstruction W.two ia oa W.bad
  refine ⟨by have := W.count; omega,H.last.bound,a,b,c,d,e,g,?_⟩
  intro possible
  obtain ⟨D,_,_,⟨data⟩⟩ := possible univ isOpen_univ (mem_univ _)
  exact W.bad (D.resolved W.two data)

/-- A tower of height zero needs no transversality argument. -/
theorem zero (h : ProperMap F m f) (top : Spans H.curve H.interiorSet)
    (hj : H.j = 0) : ExteriorDisk F m := by
  rcases H.exterior_or_failure h top with yes | rest
  · exact yes
  obtain ⟨W⟩ := rest
  have := W.count
  omega

/-- The crossing condition is requested only for steps between these
end levels with the original projected rim. -/
def TransverseSteps : Prop :=
  ∀ (i k : ℕ), i + k + 1 = H.j → ∀ (A C : Stage ↥H.L.block),
    Chain DoubleStep (imageStage H.L.stage) A i →
    Chain DoubleStep C H.B k →
    ∀ (r : Projection H.L.stage A) (p : ConnectedCover A.X), p.Two →
    ∀ u : C.X → p.E, Continuous u → Injective u →
    (∀ x, p.q (u (C.f x)) = A.f x) →
    ∀ D : Upstairs p (A.f ∘ H.rimSource) (regularPart r.q P.openPart),
      range D.d ⊆ range u → (collisions D.shadow).Nonempty → CanPerturb D

theorem descend (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (top : Spans H.curve H.interiorSet) (trans : H.TransverseSteps) : ExteriorDisk F m := by
  rcases H.exterior_or_failure h top with yes | rest
  · exact yes
  obtain ⟨W⟩ := rest
  obtain ⟨_,_,ne,_,_,_,_,_,no⟩ := H.at_failure h em W
  exact (no (trans W.i W.k W.count W.A W.C W.start W.finish W.r W.p W.two W.u
    W.cu W.iu W.projects W.up W.retained ne)).elim

theorem disks (cf : Continuous F) (hi : InjOn F DoubleTube)
    (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (M : MarkedCut H.curve) (charts : HasHalfBoxes H.interiorSetᶜ)
    (trans : H.TransverseSteps) : ExteriorDisk F m ∧ CoreDisk F := by
  have d := H.descend h em (H.top_disk cf h em M charts) trans
  exact ⟨d,core_of_exterior cf hi h d⟩

end Presentation.Rise

end
end WeakSakuma
end
