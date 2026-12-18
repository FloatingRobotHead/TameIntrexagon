module

public import SakumaIV
public import MeshDescent

/-!
# Removing the chart hypothesis from the step condition

On every retained cover step, the previous geometric condition is
equivalent to finding a triangulated representative. The equivalence
also covers towers in which descent never fails.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Tower Function Radial Position
noncomputable section

theorem local_crossings_of_mesh {X : Type} [TopologicalSpace X] [T2Space X]
    {p : ConnectedCover X} {a : T → X} {U : Set X} {q : X → R3}
    {D : Upstairs p a U} (M : Mesh q D) (two : p.Two) (loc : IsLocallyInjective q)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) : LocalCrossings M := by
  obtain ⟨N,on',dn,safe⟩ := clear_near two D M.clear
  refine ⟨N,on',dn,fun E e pos => ?_⟩
  exact pos.transverse (safe _ e E.emb.injective) two loc home op

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    (H : P.Rise f)

/-- Only retained disks with a nonempty collision set require replacement.
The lift of their boundary stays fixed. -/
def TriangulatedSteps : Prop :=
  ∀ (i k : ℕ), i + k + 1 = H.j → ∀ (A C : Stage ↥H.L.block),
    Chain DoubleStep (imageStage H.L.stage) A i → Chain DoubleStep C H.B k →
    ∀ (r : Projection H.L.stage A) (p : ConnectedCover A.X), p.Two →
    ∀ u : C.X → p.E, Continuous u → Injective u → (∀ x, p.q (u (C.f x)) = A.f x) →
    ∀ D : Upstairs p (A.f ∘ H.rimSource) (regularPart r.q P.openPart),
      range D.d ⊆ range u → (collisions D.shadow).Nonempty →
    ∃ E : Upstairs p (A.f ∘ H.rimSource) (regularPart r.q P.openPart),
      (∀ s, E.d (diskBoundary s) = D.d (diskBoundary s)) ∧
      Nonempty (TriangleMap (P.e ∘ r.q ∘ E.shadow))

theorem step_iff_triangulated (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) :
    H.StepGeometry ↔ H.TriangulatedSteps := by
  constructor
  · intro steps i k e A C l t r p two u cu iu eq D sub ne
    obtain ⟨E,b,M,_⟩ := steps i k e A C l t r p two u cu iu eq D sub ne
    exact ⟨E,b,⟨⟨M.V,M.K,M.dim,M.coord,M.v,M.linear⟩⟩⟩
  intro steps i k e A C l t r p two u cu iu eq D sub ne
  obtain ⟨E,b,⟨T⟩⟩ := steps i k e A C l t r p two u cu iu eq D sub ne
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have ia : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro d
    exact d.2 ((base s).symm ▸ slope_in F m s)
  obtain ⟨ia',oa⟩ := rim_at_level r H.rimSource P.openPart ia out
  obtain ⟨M⟩ := TriangleMap.mesh (q := P.e ∘ r.q) (D := E) T two ia' oa
  have li := local_image l (l.good (imageStage_full _)) r
  exact ⟨E,b,M,local_crossings_of_mesh M two (li.comp_left P.emb.injective)
    (P.local_projection cf r.q) (regularPart_open r.cont (P.op cf))⟩

theorem exterior_from_triangulated (cf : Continuous F) (hi : InjOn F DoubleTube) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (top : H.TerminalResult m)
    (steps : H.TriangulatedSteps) : ExteriorDisk F m ∧ CoreDisk F := by
  have d := H.descend_steps cf h em top.proper ((H.step_iff_triangulated cf h em).mpr steps)
  exact ⟨d,core_of_exterior cf hi h d⟩

end
end WeakSakuma.Presentation.Rise
end
