module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The tame intrexagon problem

The time and space models, ambient isotopy, round circle, edge interpolation and
two torus trefoils follow Trefoil/Statement.lean in the analytic Fixed_Return
project. Here the parametrized knot is only continuous. Tameness is a separate
existence statement about an ambient homeomorphism. It gives no regularity
of the parametrization or geometrical control of the inscribed chords.
-/
namespace Tame
open Set
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := Icc (0 : ℝ) 1
abbrev EdgeTime := Ico (0 : ℝ) 1

/-- A continuous embedding of the parameter circle written using its period-one lift. -/
structure Knot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  continuous : Continuous curve
  embedded : Set.InjOn curve (Ico 0 1)

def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

/-- Half-open edges assign every vertex to a unique outgoing edge. -/
def polygonMap {n : ℕ} [NeZero n] (v : Fin n → Space) (a : Fin n × EdgeTime) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

def IsTame (K : Knot) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 3) → Space) (H : Space ≃ₜ Space),
    Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v)

def TrefoilHexagon (v : Fin 6 → Space) : Prop :=
  Function.Injective (polygonMap v) ∧
  ∃ m : Bool, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)

def HasTrefoilHexagon (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ TrefoilHexagon (K.curve ∘ t)

/-- Target of the formalization. Defining this proposition does not prove it. -/
def MainClaim : Prop :=
  ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

theorem edge_zero (p q : Space) : edge p q 0 = p := by simp [edge]
theorem edge_one (p q : Space) : edge p q 1 = q := by simp [edge]

theorem polygonMap_vertices {n : ℕ} [NeZero n] (v : Fin n → Space) (i : Fin n) :
    polygonMap v (i, ⟨0, by constructor <;> norm_num⟩) = v i :=
  edge_zero _ _

theorem vertices_distinct {n : ℕ} [NeZero n] {v : Fin n → Space}
    (h : Function.Injective (polygonMap v)) : Function.Injective v := by
  intro i j hij
  have e := h ((polygonMap_vertices v i).trans (hij.trans (polygonMap_vertices v j).symm))
  exact congrArg Prod.fst e

/-- A specification check with closed edges and explicit distinctness. -/
theorem polygon_trace {n : ℕ} [NeZero n] (v : Fin n → Space) :
    range (polygonMap v) = ⋃ i, edge (v i) (v (i + 1)) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨i, s⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, s, ⟨s.property.1, s.property.2.le⟩, rfl⟩
  · intro h
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp h
    rcases hs.2.eq_or_lt with e|e
    · subst s
      rw [edge_one]
      exact ⟨_, polygonMap_vertices v (i + 1)⟩
    · exact ⟨(i, ⟨s, hs.1, e⟩), rfl⟩

theorem HasTrefoilHexagon.unpack {K : Knot} (h : HasTrefoilHexagon K) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) := by
  obtain ⟨t, ht, hmem, he, m, hm⟩ := h
  rw [polygon_trace] at hm
  exact ⟨t, ht, hmem, vertices_distinct he, he, m, hm⟩

end
end Tame
