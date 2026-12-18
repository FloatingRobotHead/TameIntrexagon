module

public import Mathlib.Analysis.Analytic.Uniqueness
public import NonPlanar
public import RegularPolygon
public import SakumaVI
public import IntervalReduction

@[expose] public section

/-!
# Intrexagons for regular analytic knots

We use weak Sakuma on a polygonal representative obtained by isotopy.
The original knot supplies every vertex of the final hexagon.
-/
namespace Tame
open Set Filter Ray Ray.Box Topology

variable {K : Knot}

theorem PolygonalByIsotopy.uniform_hits (p : PolygonalByIsotopy K)
    (ne : ¬ IsUnknot (range K.curve)) : UniformManyHits K := by
  by_contra miss
  obtain ⟨n,v,inj,iso⟩ := p
  obtain ⟨H,cf,ci,id0,e⟩ := iso
  have un := polygon_unknot_of_no_uniform WeakSakuma.winding_one_pl miss v (H 1) inj e
  have motion : AmbientIsotopic (range K.curve) (H 1 '' range K.curve) :=
    ⟨H,cf,ci,id0,rfl⟩
  exact ne (motion.trans un)

theorem regular_uniform_hits (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) : UniformManyHits K :=
  (regular_polygon h nz).uniform_hits ne

theorem regular_thin_intrexagon (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  continuous_thin_intrexagon ((regular_uniform_hits h nz ne).hits Bool) thin

theorem regular_no_planar_arc (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) (thin : NoPlanarArc K) : HasTrefoilHexagon K :=
  regular_thin_intrexagon h nz ne thin.straight.thin

theorem homeomorphic_thin (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (thin : ThinPlanarParts K) : HasTrefoilHexagon K :=
  continuous_thin_intrexagon ((tame.uniform_many_hits WeakSakuma.winding_one_pl ne).hits Bool) thin

theorem analytic_of_hits (h : AnalyticOnNhd ℝ K.curve univ)
    (hits : UniformManyHits K) : HasTrefoilHexagon K := by
  apply continuous_thin_intrexagon (hits.hits Bool)
  suffices StraightPlanarParts K from this.thin
  rintro _ ⟨H,d,hn,rfl⟩
  refine ⟨0,0,?_⟩
  intro x hx
  exfalso
  let f := H.toContinuousLinearMap
  have hf : AnalyticOnNhd ℝ (f ∘ K.curve) univ :=
    fun t ht => (f.analyticAt _).comp (h t ht)
  have eq : (f ∘ K.curve) =ᶠ[𝓝 x] fun _ => d := mem_interior_iff_mem_nhds.mp hx
  have gl := hf.eq_of_eventuallyEq analyticOnNhd_const eq
  apply hits.not_planar (P := {y | H y = d}) ⟨H,d,hn,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact congrFun gl t

theorem analytic_of_tame (h : AnalyticOnNhd ℝ K.curve univ)
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) : HasTrefoilHexagon K :=
  analytic_of_hits h (tame.uniform_many_hits WeakSakuma.winding_one_pl ne)

theorem analytic_intrexagon (h : AnalyticOnNhd ℝ K.curve univ)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K :=
  analytic_of_hits h (regular_uniform_hits h.contDiff nz ne)

theorem analytic_six_points (h : AnalyticOnNhd ℝ K.curve univ)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  (analytic_intrexagon h nz ne).unpack

end Tame
