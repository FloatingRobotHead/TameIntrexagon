module
public import Sakuma
public import PLThree

/-!
# The requested winding-one statement

The proposition WindingOnePL is the target, not a declaration of an
axiom or a proof. The results below separate the outstanding exterior
and neighborhood constructions. The implication back to winding one,
the transfer between the two polygonal fillings, and the isotopy in a
bicollar are proved.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ}

/-- The proper PL disk sought in the exterior, in square coordinates. -/
abbrev SlopeSquare (F : Domain → R3) (m : ℤ) :=
  SquareFilling (slope F m) (F '' Tube)ᶜ

abbrev CoreSquare (F : Domain → R3) := SquareFilling (fun s => F (s,0)) univ

def Conclusion (F : Domain → R3) : Prop :=
  (∃ m : ℤ, IsClosedEmbedding (slope F m) ∧ Nonempty (SlopeSquare F m)) ∧
    Nonempty (CoreSquare F) ∧ AmbientIsotopic (core F) roundCircle

/-- Open target. Only the restriction of the chart to the unit tube
has to be specified by finitely many affine formulas. -/
def WindingOnePL : Prop :=
  ∀ F : Domain → R3, Continuous F → InjOn F DoubleTube → IsOpen (F '' OpenDouble) →
    ChartFormulas F → TotalOne (OnePoint.some ∘ F) → Conclusion F

theorem square_model :
    ∃ e : StandardDisk ≃ₜ ↥slab, (∀ s, (e (diskBoundary s)).val = rim s) ∧
      ∀ z, ‖z.val‖ < 1 → ‖(e z).val‖ < 1 := by
  have eq : Metric.closedBall (0 : Plane) 1 = slab := by
    ext x; simp [slab,Metric.mem_closedBall]
  obtain ⟨e,h⟩ := Terminal.HalfSquare.square_disk
  let g := e.trans (Homeomorph.setCongr eq)
  have bg (s) : (g (diskBoundary s)).val = rim s := congrArg Subtype.val (h s)
  refine ⟨g,bg,fun z hz => ?_⟩
  have le : ‖(g z).val‖ ≤ 1 := (g z).property
  apply le.lt_of_ne
  intro he
  have pos : 0 < ‖(g z).val‖ := by linarith
  have same : diskBoundary (angle (g z).val pos) = z := by
    apply g.injective
    apply Subtype.ext
    rw [bg,rim_angle,he,inv_one,one_smul]
  rw [← same,diskBoundary,diskPoint_norm] at hz
  simp at hz

theorem SquareFilling.spans {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    Spans a U := by
  obtain ⟨e,bg,inside⟩ := square_model
  refine ⟨slab.domRestrict D.d ∘ e,D.embedding.comp e.isClosedEmbedding,fun s => ?_,
    fun z hz => D.inside _ (inside z hz)⟩
  exact (congrArg D.d (bg s)).trans (D.edge s)

theorem necessary (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (d : ExteriorDisk F m) :
    TotalOne (OnePoint.some ∘ F) := by
  obtain ⟨g,eg,bg,og⟩ := d
  exact (winding_one_disk r3_dim cf hi ho).mpr
    ⟨m,slope_embedding cf (unit_inj F hi) m,g,eg.continuous,bg,og,
      fun _ _ _ h => eg.injective h⟩

/-- Both maps have finite covers by compact intersections of closed
halfplanes. The output maps its square rim to the core pointwise. -/
theorem core_square_polyhedral (cf : Continuous F) (hi : InjOn F DoubleTube)
    (pl : ChartFormulas F) (d : SlopeSquare F m) :
    PolyhedralMap d.d ∧ ∃ g : CoreSquare F, PolyhedralMap g.d ∧
      IsClosedEmbedding (slab.domRestrict g.d) ∧ (∀ s, g.d (rim s) = F (s,0)) ∧
      (Bicollared g → AmbientIsotopic (core F) roundCircle) := by
  obtain ⟨g⟩ := core_square cf hi pl d
  exact ⟨d.polyhedral,g,g.polyhedral,g.embedding,g.edge,square_to_round g⟩

theorem conclusion_of_square (cf : Continuous F) (hi : InjOn F DoubleTube)
    (pl : ChartFormulas F) (d : SlopeSquare F m)
    (collar : ∀ g : CoreSquare F, Bicollared g) : Conclusion F := by
  obtain ⟨g⟩ := core_square cf hi pl d
  exact ⟨⟨m,slope_embedding cf (unit_inj F hi) m,⟨d⟩⟩,⟨g⟩,square_to_round g (collar g)⟩

/-- The remaining geometric inputs, separated for inspection. -/
def ExteriorGeometry (F : Domain → R3) : Prop :=
  ∀ m f, ProperMap F m f → IsClosedEmbedding (slope F m) →
    ∀ R₀ : ℝ, (∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧ range f ⊆ exterior F R) →
    ∃ R ≥ R₀, ∃ P : Presentation F R, Frontier.SimplicialLinks P.K P.openPartᶜ ∧
      ∃ H : P.Rise f, Nonempty (MarkedCut H.curve) ∧ H.StepGeometry

/-- Conditional only. The second and third geometric inputs concern
PL realization of the embedded disk and the normal neighborhood of
the square. No application of either is concealed in the tower. -/
theorem winding_one_of_geometry (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (tower : ExteriorGeometry F)
    (realize : ∀ m, ExteriorDisk F m → Nonempty (SlopeSquare F m))
    (collar : ∀ g : CoreSquare F, Bicollared g) : Conclusion F := by
  obtain ⟨⟨m,_,disk⟩,_⟩ := winding_one_disks cf hi ho total tower
  exact conclusion_of_square cf hi pl (realize m disk).some collar

end
end WeakSakuma
end
