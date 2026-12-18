module

public import FreeTriple

@[expose] public section

/-!
# The surviving planar obstruction with universal displacements

For the same plane and section intervals we obtain all three nested
parameter scales. Along each inner sequence the two active positions
and their admitted sides persist on a subsequence. An injective planar
map preserves the model pentagon. A collapse has a controlled line.

The conclusion still uses the ordinary cones. Endpoints which admit
both signs have not been restricted to one preassigned side.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Topology Filter
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem full_order : ∀ᶠ m in atTop, ∀ n, ∀ {E : PlaneEquation A.P} {a other : ℝ}
    (c : A.Cluster m n E a other),
    c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧ c.t 4 < c.t 5 ∧
    c.t 5 < c.t 0 + 1 := by
  obtain ⟨ε,he,bound⟩ := A.blue_margin
  filter_upwards [bound] with m hm
  intro n E a other c
  obtain ⟨h0,h2,h3,h4,h5⟩ := c.order
  have low : ε ≤ |c.t 5 - c.t 4| := by
    apply ge_of_tendsto ((c.time_limit 5).sub (c.time_limit 4)).abs
    filter_upwards [c.mono.tendsto_atTop.eventually (hm n)] with k hk
    exact hk _
  rw [abs_of_nonneg (sub_nonneg.mpr h4)] at low
  exact ⟨h0,h2,h3,sub_pos.mp (he.trans_le low),h5⟩

def Pictures : Prop :=
  ∀ᶠ m in atTop, ∀ n, ∀ E : PlaneEquation A.P, ∀ a : ℝ, a ≠ 0 →
    ∃ c : A.Cluster m n E a (-a),
      (∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) ∧
      c.i < c.j ∧
      Displacement.upAt (fun t => (a * Model.orient c.i) * (E.H (K.curve t) - E.d))
        (c.t (modelToCyclic c.i)) ∧
      Displacement.upAt (fun t => (-a * Model.orient c.j) * (E.H (K.curve t) - E.d))
        (c.t (modelToCyclic c.j)) ∧
      K.curve (c.t (modelToCyclic c.i)) ∈ K.activeImage A.P ∧
      K.curve (c.t (modelToCyclic c.j)) ∈ K.activeImage A.P ∧
      c.t 1 = c.t 0 ∧ (∀ j, K.curve (c.t j) ∈ A.P) ∧ c.picture ∧
      c.t (modelToCyclic c.i) ≠ c.t (modelToCyclic c.j) ∧
      c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧
      c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1 ∧ (c.independent ∨ c.LineMoves)

theorem pictures : A.Pictures := by
  filter_upwards [A.models_strict,A.separate,A.full_order] with m strict trimmed order
  intro n E a ha
  obtain ⟨c⟩ := A.cluster m n E a ha
  obtain ⟨ij,si,sj⟩ := c.limiting_signs
  have model := c.present (strict n c)
  have ht := c.mono.tendsto_atTop.eventually (trimmed n)
  have ord := order n c
  have ai := side_active (listed_closed A.pin.listed) E (c.on_plane _) si
  have aj := side_active (listed_closed A.pin.listed) E (c.on_plane _) sj
  exact ⟨c,ht,ij,si,sj,ai,aj,c.collapse,c.on_plane,model,
    Cluster.time_ne_of_order ij (c.not_front_pair ht) c.collapse ord,
    ord.1,ord.2.1,ord.2.2.1,ord.2.2.2.1,ord.2.2.2.2,
    c.dichotomy.symm.imp_right (fun exc => c.line_moves exc ord ai aj)⟩

end
end Tame.Ray.Box.ScaleArray

namespace Tame
open Set Ray Ray.Box

def ConeObstruction (K : Knot) : Prop :=
  UniversalScales K ∧ ∀ L : Set (Set Space), L.Countable →
    ∃ A : ScaleArray K L, A.Pictures

theorem cones_of_failure {K : Knot} (hits : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) : ConeObstruction K := by
  have u := universal_scales hits no
  refine ⟨u,?_⟩
  intro L cl
  obtain ⟨A⟩ := u.array cl
  exact ⟨A,A.pictures⟩

theorem trefoil_or_universal_cones (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ ConeObstruction K :=
  or_iff_not_imp_left.mpr (cones_of_failure (tame.many_hits weak ne _))

theorem cone_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ TransferException K ∨ (IntervalObstruction K ∧ ConeObstruction K) := by
  by_cases done : HasTrefoilHexagon K
  · exact Or.inl done
  rcases interval_alternatives weak tame ne with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨h,cones_of_failure (h.1.hits _) done⟩)

theorem main_of_cone_case (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → TransferException K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      IntervalObstruction K → ConeObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases cone_alternatives weak tame ne with done|exception|⟨hi,hc⟩
  · exact done
  · exact transfer K tame exception
  exact plane K tame ne hi hc

end Tame
