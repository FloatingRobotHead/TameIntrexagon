module

public import FaryMilnor
public import SixPoints
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Inscribed trefoils in nontrivial tame knots

Every nontrivial tame knot in Euclidean three-space has six points in cyclic
order whose consecutive straight chords form an embedded trefoil of either
handedness. The given embedding is continuous; no analytic or differentiable
parametrization is required. Tameness is defined by ambient equivalence to a
finite embedded polygon. The conclusion concerns chords of the original knot,
not chords of the polygonal representative.

Three additional result families are stated: strict Fáry–Milnor total curvature,
a nondegenerate segment in the explicitly defined second hull, and a plane
with six separated contacts. All retain the same tame/nontrivial hypotheses.
Total curvature is the extended-real supremum over inscribed polygons, not a
smooth integral. The hull uses the stated weak/strict side convention, and the
six-contact theorem is expressed with separated arcs rather than a connected-
component cardinality. See MATHEMATICS.md for the exact scope and sources.

PalomarTame mirrors the original Tame definitions in a standalone statement.
Solution.lean converts only the knot structure and applies the original
theorems; Lean must check those applications. These definitions contain no
admissions. Only the eight advertised theorem proofs are holes in Challenge.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace PalomarTame
open Set
noncomputable section
/-- Euclidean three-space with its standard inner product and topology. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- Closed unit interval, used for the ambient-isotopy parameter. -/
abbrev Time := Icc (0 : ℝ) 1
/-- Half-open unit interval, assigning a polygon vertex to its outgoing edge. -/
abbrev EdgeTime := Ico (0 : ℝ) 1

/-- A continuous embedding of the parameter circle written using its period-one lift. -/
structure Knot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  continuous : Continuous curve
  embedded : Set.InjOn curve (Ico 0 1)

/-- An ambient isotopy beginning at the identity, with jointly continuous forward and inverse maps, taking S onto T at time one. -/
def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

/-- The standard unit circle in the xy-plane. -/
def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

/-- The standard (2,3) torus trefoil; the Boolean selects either handedness. -/
def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

/-- Ambient isotopy to the standard round circle. -/
def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

/-- Affine interpolation from p to q; the straight chord for parameter in [0,1]. -/
def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

/-- Half-open edges assign every vertex to a unique outgoing edge. -/
def polygonMap {n : ℕ} [NeZero n] (v : Fin n → Space) (a : Fin n × EdgeTime) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

/-- An ambient homeomorphism takes the knot image onto an embedded finite polygon. No differentiability or metric control is assumed. -/
def IsTame (K : Knot) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 3) → Space) (H : Space ≃ₜ Space),
    Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v)

/-- The six straight edges form an embedded closed polygon ambient isotopic to a standard trefoil of either handedness. -/
def TrefoilHexagon (v : Fin 6 → Space) : Prop :=
  Function.Injective (polygonMap v) ∧
  ∃ m : Bool, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)

/-- Six strictly cyclically ordered parameters on the given knot have consecutive straight chords forming an embedded trefoil. -/
def HasTrefoilHexagon (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ TrefoilHexagon (K.curve ∘ t)

/-- Target of the formalization. Defining this proposition does not prove it. -/
def MainClaim : Prop :=
  ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

end
end PalomarTame

namespace PalomarTame.Curvature
open Set InnerProductGeometry
noncomputable section
/-- Sum of exterior angles between successive directed edges of a cyclic polygon. -/
def turning {n : ℕ} (v : Fin (n+3) → Space) : ℝ :=
  ∑ i, angle (v (i+1)-v i) (v (i+2)-v (i+1))

/-- Milnor total curvature as an extended nonnegative real, allowing infinity. -/
def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turning (K.curve ∘ t))

end
end PalomarTame.Curvature
namespace PalomarTame.Hull
open Set
/-- Four cyclic side samples alternate weak and strict inequalities. A tangential contact can count twice. -/
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

/-- Four ordered side samples in one period satisfy the Wave convention for the affine plane H(x)=s. -/
def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

/-- Points for which every plane through the point has a FourCuts witness; this file makes that counting convention explicit. -/
def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}

/-- Two nonempty open positive excursions with zero endpoints in one period; the excursions may share an endpoint. -/
def Excursions (g : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b ≤ c ∧ c < d ∧ d ≤ a+1 ∧
    g a = 0 ∧ g b = 0 ∧ g c = 0 ∧ g d = 0 ∧
    (∀ t ∈ Ioo a b, 0 < g t) ∧ (∀ t ∈ Ioo c d, 0 < g t)

end PalomarTame.Hull
namespace PalomarTame.Direct
/-- A real linear functional on Euclidean three-space; H(x)=s is a plane when H is nonzero. -/
abbrev Form := Space →ₗ[ℝ] ℝ
end PalomarTame.Direct

namespace PalomarTame
/-- Preserve the curve and all three embedding fields verbatim. -/
private def original (K : Knot) : Tame.Knot :=
  ⟨K.curve, K.periodic, K.continuous, K.embedded⟩
end PalomarTame

namespace PalomarTame
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Every nontrivial tame knot contains an inscribed trefoil hexagon. This is the principal result. -/
theorem tame_intrexagon_complete : MainClaim := by
  intro K tame kn
  exact Tame.tame_intrexagon_complete (original K) tame kn

end
end PalomarTame

namespace PalomarTame
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Expanded principal result: six distinct cyclic vertices, an embedded polygon, and a closed-edge trace ambient isotopic to a trefoil. -/
theorem tame_intrexagon_six (K : Knot)
    (tame : ∃ (n : ℕ) (v : Fin (n + 3) → Space) (H : Space ≃ₜ Space),
      Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v))
    (ne : ¬ AmbientIsotopic (range K.curve) roundCircle) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) := by
  exact Tame.tame_intrexagon_six (original K) tame ne

end
end PalomarTame

namespace PalomarTame.Curvature
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Fáry–Milnor in the supremum-of-inscribed-polygons formulation: total curvature is strictly greater than 4π, allowing infinity. -/
theorem fary_milnor (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4*Real.pi) < totalCurvature K := by
  exact Tame.Curvature.fary_milnor (original K) tame kn

end
end PalomarTame.Curvature

namespace PalomarTame.ClassicalKnots
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- The explicitly defined second hull is nonempty for a nontrivial tame knot. -/
theorem second_hull (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty := by
  exact Tame.ClassicalKnots.second_hull (original K) tame kn

end
end PalomarTame.ClassicalKnots

namespace PalomarTame.ClassicalKnots
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- The explicitly defined second hull contains a nondegenerate closed line segment. No interior claim is made. -/
theorem second_hull_segment (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ Hull.secondHull K := by
  exact Tame.ClassicalKnots.second_hull_segment (original K) tame kn

end
end PalomarTame.ClassicalKnots

namespace PalomarTame.ClassicalKnots
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Every plane through that segment has two excursions on one side with endpoints on the plane; a shared endpoint is allowed. -/
theorem second_hull_contacts (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
        Hull.Excursions (fun t => H (K.curve t) - H (edge P Q u)) ∨
        Hull.Excursions (fun t => H (edge P Q u) - H (K.curve t)) := by
  exact Tame.ClassicalKnots.second_hull_contacts (original K) ta kn

end
end PalomarTame.ClassicalKnots

namespace PalomarTame.ClassicalKnots
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Some plane meets six disjoint cyclic open arcs separated by off-plane samples. Transversality is not asserted. -/
theorem milnor_six_intersections (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (t x : Fin 6 → ℝ), H ≠ 0 ∧ StrictMono t ∧
      t 5 < t 0+1 ∧ (∀ i, H (K.curve (t i)) ≠ s) ∧
      (∀ i, t i < x i ∧ x i < (if i=5 then t 0+1 else t (i+1))) ∧
      ∀ i, H (K.curve (x i)) = s := by
  exact Tame.ClassicalKnots.milnor_six_intersections (original K) tame kn

end
end PalomarTame.ClassicalKnots

namespace PalomarTame.ClassicalKnots
open Set PalomarTame PalomarTame.Direct
noncomputable section

/-- Some affine plane contains six pairwise distinct points of the knot. -/
theorem six_distinct_coplanar_points (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (p : Fin 6 → Space), H ≠ 0 ∧ Function.Injective p ∧
      ∀ i, p i ∈ range K.curve ∧ H (p i) = s := by
  exact Tame.ClassicalKnots.six_distinct_coplanar_points (original K) ta kn

end
end PalomarTame.ClassicalKnots

