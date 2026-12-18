module
public import TriangulatedSteps
public import SetBoundary

/-!
# Winding one and the remaining PL realization problem

The failed-step alternative now excludes every triangulated
representative upstairs. No hypothesis about double curves, transverse
coordinates or surgery is used. The two remaining cases concern the
existence of an embedded PL disk with a given boundary set.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}

/-- An actual discrepancy between an embedded topological disk
and the existence of a PL square with the same boundary set.
The projection gives Euclidean coordinates on the open part. -/
structure RealizationGap (F : Domain → R3) (m : ℤ)
    {X : Type} [TopologicalSpace X] (q : X → R3) (a : T → X) (U : Set X) : Prop where
  cont : Continuous q
  loc : IsLocallyInjective q
  op : IsOpen U
  charts : IsLocalHomeomorphOn q U
  slope_eq : q ∘ a = slope F m
  embedded : IsEmbedding a
  outside : ∀ s, a s ∉ U
  spans : Spans a U
  missing : ¬ LooseDisk q (range a) U

theorem conclusion_iff_loose (cf : Continuous F) (hi : InjOn F DoubleTube)
    (pl : ChartFormulas F) :
    Conclusion F ↔ ∃ m, LooseDisk id (range (slope F m)) (F '' Tube)ᶜ := by
  rw [conclusion_iff_square cf hi pl]
  constructor
  · rintro ⟨m,⟨d⟩⟩
    exact ⟨m,d.d,d.cont,d.inj,d.form,congrArg range
      (show d.d ∘ rim = slope F m from funext d.edge),d.inside⟩
  rintro ⟨m,D⟩
  have em := slope_embedding cf (unit_inj F hi) m
  obtain ⟨g,gf,edge⟩ := rim_slope pl m
  obtain ⟨d,c,i,l,b,o⟩ := D.prescribe em.isEmbedding em.injective gf edge
  exact ⟨m,⟨⟨d,c,i,l,b,o⟩⟩⟩

namespace Presentation.Rise
variable {H : P.Rise f}

/-- The boundary need only project to the given rim. The candidate
may use a different lift and different disk from the witness W.up. -/
def TriangulatedDisk (W : H.Breakdown) : Prop :=
  ∃ D : OverDisk W, Nonempty (TriangleMap (P.e ∘ W.r.q ∘ D.shadow))

theorem no_triangulated_disk (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) :
    ¬ TriangulatedDisk W := by
  rintro ⟨D,⟨M⟩⟩
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have ia : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  obtain ⟨ia',oa⟩ := rim_at_level W.r H.rimSource P.openPart ia out
  have li := local_image W.start (W.start.good (imageStage_full _)) W.r
  exact W.bad (TriangleMap.descend (q := P.e ∘ W.r.q) (D := D) M W.two
    (P.emb.continuous.comp W.r.cont) (li.comp_left P.emb.injective)
    (P.local_projection cf W.r.q) (regularPart_open W.r.cont (P.op cf)) ia' oa)

theorem no_triangle_replace (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) : ¬ TriangleReplace W := by
  rintro ⟨D,_,tri⟩
  exact no_triangulated_disk cf h em W ⟨D,tri⟩

theorem no_cover_replace (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) : ¬ CoverReplace W := by
  intro rep
  exact no_triangle_replace cf h em W (triangle_of_square h em W rep)

def CoverGap (m : ℤ) (W : H.Breakdown) : Prop :=
  RealizationGap F m (P.e ∘ W.r.q ∘ W.p.q) (W.up.d ∘ diskBoundary)
    (W.p.q ⁻¹' regularPart W.r.q P.openPart)

theorem cover_gap (cf : Continuous F) (pl : ChartFormulas F)
    (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) :
    CoverGap m W := by
  have li := local_image W.start (W.start.good (imageStage_full _)) W.r
  have eq : (P.e ∘ W.r.q ∘ W.p.q) ∘ (W.up.d ∘ diskBoundary) = slope F m := by
    funext s
    simp only [comp_apply,W.up.edge,W.r.proj]
    exact (H.down _).trans (h.boundary s)
  have emb := W.up.emb.isEmbedding.comp boundary_emb
  refine ⟨P.emb.continuous.comp (W.r.cont.comp W.p.cov.continuous),
    local_comp (f := W.p.q) (g := P.e ∘ W.r.q) W.p.cov.continuous W.p.cov.isLocalHomeomorph.isLocallyInjective
      (li.comp_left P.emb.injective),
    (regularPart_open W.r.cont (P.op cf)).preimage W.p.cov.continuous,
    P.local_cover cf W.r.q W.p,eq,emb,?_,⟨W.up.d,W.up.emb,fun _ => rfl,W.up.inside⟩,
    fun D => no_cover_replace cf h em W (D.slope_replace emb pl em eq)⟩
  intro s hs
  apply hs.1.2
  change ((P.e ∘ W.r.q ∘ W.p.q) ∘ W.up.d ∘ diskBoundary) s ∈ F '' Tube
  rw [eq]
  exact slope_in F m s

end Presentation.Rise

open Presentation.Rise

/-- A counterexample forces failure of relative PL realization for one
of two specific disks in the original construction. -/
theorem winding_one_cases_V (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    Conclusion F ∨ ∃ (m : ℤ) (f : StandardDisk → R3) (R : ℝ)
      (P : Presentation F R) (H : P.Rise f),
      ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
      F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧ P.Adapted m ∧ H.TerminalResult m ∧
      ¬ Nonempty (SlopeSquare F m) ∧
      ((CoreDisk F ∧ RealizationGap F m id (slope F m) (F '' Tube)ᶜ) ∨
        (0 < H.j ∧ ¬ ExteriorDisk F m ∧ ∃ W : H.Breakdown,
          CoverGap m W ∧ ¬ TriangulatedDisk W)) := by
  by_cases c : Conclusion F
  · exact .inl c
  obtain ⟨m,f,h,em,R,r⟩ := winding_one_terminal cf hi ho pl total
  obtain ⟨b,_,P,ad,⟨H⟩,a⟩ := r R le_rfl
  refine .inr ⟨m,f,R,P,H,h,em,b,ad,a H,
    fun x => c ((conclusion_iff_square cf hi pl).mpr ⟨m,x⟩),?_⟩
  by_cases d : ExteriorDisk F m
  · refine .inl ⟨core_of_exterior cf hi h d,continuous_id,?_,?_,?_,rfl,em.isEmbedding,
      fun s e => e (slope_in F m s),d,
      fun D => c ((conclusion_iff_loose cf hi pl).mpr ⟨m,D⟩)⟩
    · exact fun x => ⟨univ,isOpen_univ,mem_univ _,injective_id.injOn⟩
    · exact (compact_tube.image cf).isClosed.isOpen_compl
    · exact fun x _ => ⟨OpenPartialHomeomorph.refl _,mem_univ _,rfl⟩
  obtain ⟨W⟩ := (H.exterior_or_failure h (a H).proper).resolve_left d
  have lt := (H.at_failure h em W).1
  exact .inr ⟨by omega,d,W,cover_gap cf pl h em W,no_triangulated_disk cf h em W⟩

/-- An unparametrized PL square is sufficient at both kinds of occurrence.
At a cover step it suffices to find any triangulated representative
with the same projected rim. -/
theorem winding_one_V (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (cover : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.TerminalResult m → 0 < H.j → ¬ ExteriorDisk F m →
      ∀ W : H.Breakdown, TriangulatedDisk W ∨
        LooseDisk (P.e ∘ W.r.q ∘ W.p.q) (range (W.up.d ∘ diskBoundary))
          (W.p.q ⁻¹' regularPart W.r.q P.openPart))
    (base : ∀ m, ExteriorDisk F m → LooseDisk id (range (slope F m)) (F '' Tube)ᶜ) :
    Conclusion F := by
  rcases winding_one_cases_V cf hi ho pl total with c|⟨m,f,R,P,H,h,_,_,ad,t,_,o⟩
  · exact c
  exfalso
  rcases o with ⟨_,g⟩|⟨j,n,W,g,p⟩
  · exact g.missing (base m g.spans)
  exact (cover m f R P H h ad t j n W).elim p (RealizationGap.missing g)

/-- A positive version of the reduction. Neither input refers to a
failure of descent. The cover input involves only triangulations. -/
theorem winding_one_from_triangulated_steps (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (cover : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.TerminalResult m → 0 < H.j → H.TriangulatedSteps)
    (base : ∀ m, ExteriorDisk F m → LooseDisk id (range (slope F m)) (F '' Tube)ᶜ) :
    Conclusion F := by
  obtain ⟨m,f,h,em,R,r⟩ := winding_one_terminal cf hi ho pl total
  obtain ⟨_,_,P,ad,⟨H⟩,t⟩ := r R le_rfl
  have d : ExteriorDisk F m := by
    rcases Nat.eq_zero_or_pos H.j with z|j
    · exact H.zero h (t H).proper z
    exact (H.exterior_from_triangulated cf hi h em (t H) (cover m f R P H h ad (t H) j)).1
  exact (conclusion_iff_loose cf hi pl).mpr ⟨m,base m d⟩

end
end WeakSakuma
end
