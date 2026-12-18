module

public import PolygonIntrexagon
public import PolygonKnot

@[expose] public section

/-!
# Theorems for analytic and polygonal inputs

The polygonal conclusion specifies six edge labels and positions, in
strictly increasing order on the supplied polygon. A label can be used
more than once at distinct positions along its edge.
-/
namespace Tame
open Set Ray Ray.Box Function

theorem polygon_six_points {n : ℕ} (v : Fin (n+3) → Space) (gp : VertexGeneralPosition v)
    (inj : Injective (polygonMap v)) (ne : ¬ IsUnknot (range (polygonMap v))) :
    ∃ a : Fin 6 → Fin (n+3) × EdgeTime,
      StrictMono (fun i => (((a i).1.val : ℝ) + (a i).2.val)) ∧
      Injective (polygonMap v ∘ a) ∧ TrefoilHexagon (polygonMap v ∘ a) := by
  obtain ⟨K,trace,rule⟩ := polygon_knot v inj
  have h := polygon_intrexagon v gp inj trace (by rw [trace]; exact ne)
  obtain ⟨t,ord,times,tre⟩ := h
  choose a eq using fun i => gridTime_covers n (t i) (times i)
  have read : polygonMap v ∘ a = K.curve ∘ t := by
    funext i
    exact (rule (a i).1 (a i).2.val ⟨(a i).2.property.1,(a i).2.property.2.le⟩).symm.trans
      (congrArg K.curve (eq i))
  refine ⟨a,?_,?_,?_⟩
  · intro i j ij
    have step := ord ij
    rw [← eq i,← eq j,gridTime,gridTime,div_lt_div_iff_of_pos_right (by positivity)] at step
    exact step
  · rw [read]
    exact vertices_distinct tre.1
  rw [read]
  exact tre

theorem analytic_curve_six_points (γ : ℝ → Space)
    (per : Periodic γ 1) (emb : InjOn γ (Ico 0 1)) (an : AnalyticOnNhd ℝ γ univ)
    (nz : ∀ x, deriv γ x ≠ 0) (ne : ¬ IsUnknot (range γ)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Injective (γ ∘ t) ∧ Injective (polygonMap (γ ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (γ (t i)) (γ (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  analytic_six_points (K := ⟨γ,per,(an.contDiff (n := 1)).continuous,emb⟩) an nz ne

/-- The geometric restriction is imposed only on planes determined by
open subarcs. A different alternative can hold in each such plane. -/
def SectionAlternatives (K : Knot) : Prop :=
  ∀ P, SpannedByArcs K P →
    IsPreconnected (range K.curve ∩ P) ∨ ThreeOnLines K P ∨ TwoPieceSection K P ∨
      (OneSided K P ∧ ∀ I J, SectionInterval K P I → SectionInterval K P J → I = J)

theorem intrexagon_of_sections {K : Knot} (hits : UniformManyHits K)
    (good : SectionAlternatives K) : HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨P,I,J,⟨span,l,r,quad,disc,diff⟩,hard⟩ := difficult_of_failure hits no
  rcases good P span with conn|few|pieces|⟨side,only⟩
  · exact disc conn
  · exact quad.four few
  · exact hard pieces
  exact diff side (only I J l r)

theorem regular_intrexagon_of_sections {K : Knot} (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve))
    (good : SectionAlternatives K) : HasTrefoilHexagon K :=
  intrexagon_of_sections (regular_uniform_hits h nz ne) good

theorem tame_intrexagon_of_sections {K : Knot} (tame : IsTame K)
    (ne : ¬ HomeomorphicCircle (range K.curve)) (good : SectionAlternatives K) :
    HasTrefoilHexagon K :=
  intrexagon_of_sections (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) good

theorem tame_remaining {K : Knot} (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ ResidualTransfer K ∨ (CombinedObstruction K ∧ DifficultSection K) := by
  rcases tame_alternatives tame ne with found|transfer|obs
  · exact Or.inl found
  · exact Or.inr (Or.inl transfer)
  by_cases found : HasTrefoilHexagon K
  · exact Or.inl found
  exact Or.inr (Or.inr ⟨obs,difficult_of_failure obs.1.1.1 found⟩)

end Tame
