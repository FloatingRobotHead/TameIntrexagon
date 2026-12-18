module

public import ContinuousReduction
public import AnchorLabels
public import RearLimit

@[expose] public section

/-!
# The surviving planar case

The weak winding-one implication is an explicit theorem argument. Its
conclusion concerns a polygonal representative. We separately track the
possible failure to transport its unknot isotopy to the original curve.
-/
namespace Tame
open Set Ray Ray.Box
noncomputable section

def IntervalObstruction (K : Knot) : Prop :=
  UniformManyHits K ∧ ¬ OpenPairs K ∧ PlaneObstruction K ∧ LinkedTests K ∧
  PinnedTests K ∧ IntervalSquares K ∧ PlaneSquares K

theorem intervals_of_failure {K : Knot} (hits : UniformManyHits K)
    (no : ¬ HasTrefoilHexagon K) : IntervalObstruction K := by
  obtain ⟨bad,planar⟩ := plane_of_continuous_failure (K := K) (hits.hits Bool) no
  have many := hits.hits (Option Bool)
  have fixed := pinned_tests many no bad
  exact ⟨hits,bad,planar,linked_tests many no bad,fixed,fixed.squares,fixed.squares.planes⟩

theorem interval_reduction (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ IntervalObstruction K :=
  or_iff_not_imp_left.mpr (intervals_of_failure (tame.uniform_many_hits weak ne))

theorem trefoil_or_fixed_intervals (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ IntervalSquares K := by
  apply or_iff_not_imp_left.mpr
  intro no
  exact (pinned_tests (tame.many_hits weak ne _) no (no_openPairs_continuous no)).squares

/-- Without uniform ray solutions every polygonal representative is an
unknot. This conclusion alone does not supply the reverse ambient isotopy. -/
theorem polygon_unknot_of_no_uniform (weak : WeakSakuma.WindingOnePL)
    {K : Knot} (miss : ¬ UniformManyHits K) {n : ℕ} (v : Fin (n+3) → Space)
    (H : Space ≃ₜ Space) (inj : Function.Injective (polygonMap v))
    (im : H '' range K.curve = range (polygonMap v)) : IsUnknot (H '' range K.curve) := by
  obtain ⟨F,c,pl⟩ := polygon_chart v H inj im
  have total : WeakSakuma.TotalOne (OnePoint.some ∘ F) :=
    Classical.byContradiction (fun h => miss (uniform_many_hits_of_no_total c h))
  have u := (weak F c.continuous c.injective c.interior pl total).2.2
  apply isUnknot_of_toR3
  rw [← c.image] at u
  rw [← image_comp]
  exact u

def TransferException (K : Knot) : Prop :=
  HomeomorphicCircle (range K.curve) ∧ ¬ IsUnknot (range K.curve) ∧
    ∀ (n : ℕ) (v : Fin (n+3) → Space) (H : Space ≃ₜ Space),
      Function.Injective (polygonMap v) → H '' range K.curve = range (polygonMap v) →
      IsUnknot (H '' range K.curve) ∧ ¬ PreservesRound H

theorem interval_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ TransferException K ∨ IntervalObstruction K := by
  apply or_iff_not_imp_left.mpr
  intro no
  by_cases hu : UniformManyHits K
  · exact Or.inr (intervals_of_failure hu no)
  have homeo : HomeomorphicCircle (range K.curve) :=
    Classical.byContradiction fun h => hu (tame.uniform_many_hits weak h)
  refine Or.inl ⟨homeo,ne,?_⟩
  intro n v H inj im
  have un := polygon_unknot_of_no_uniform weak hu v H inj im
  exact ⟨un,fun pull => ne (pull.pullback un)⟩

theorem intervals_of_regular_chart (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v))
    (a : Space) (A : Space ≃L[ℝ] Space) (der : HasFDerivAt H A.toContinuousLinearMap a)
    (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ IntervalObstruction K := by
  rcases interval_alternatives weak ⟨n,v,H,inj,im⟩ ne with done|exception|planar
  · exact Or.inl done
  · exact ((exception.2.2 n v H inj im).2 (PreservesRound.regular H a A der)).elim
  exact Or.inr planar

theorem main_of_interval_case (weak : WeakSakuma.WindingOnePL)
    (transfer : ∀ K : Knot, IsTame K → TransferException K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      IntervalObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases interval_alternatives weak tame ne with done|homeo|planar
  · exact done
  · exact transfer K tame homeo
  exact plane K tame ne planar

/-- The finite list, the common choice and the limiting records all refer
to the same data, for any prescribed countable family of lines. -/
theorem IntervalObstruction.records {K : Knot} (obs : IntervalObstruction K)
    {L : Set (Set Space)} (cl : L.Countable) :
    ∃ d : PinData K L, FromRays d ∧ BoundaryControl d ∧
      (anchorLabels d).Finite ∧
      (∃ I J, (d.P,I,J) ∈ anchorLabels d ∧ FixedSections d I J) ∧
      ∀ n, ∃ (x : FrameBase d.τ) (l : LineParam),
        RearApproach d n x l ∧ (x.2 false).val = 0 ∧ (x.2 true).val ∈ Ioo (0:ℝ) 1 ∧
        vertices K 0 x ∈ d.B ∧ vertices K 0 x 2 ∈ through K l ∧ vertices K 0 x 3 ∈ through K l ∧
        ((∀ i, vertices K 0 x i ∈ through K l) → Rear.BoundaryStraddling K L x l) := by
  obtain ⟨d,r,b,I,J,fixed⟩ := obs.2.2.2.2.1 L cl
  exact ⟨d,r,b,r.finite_labels,⟨I,J,fixed.in_list,fixed⟩,b.rear_limit⟩

theorem fixed_records_or_trefoil (weak : WeakSakuma.WindingOnePL)
    {K : Knot} (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    {L : Set (Set Space)} (cl : L.Countable) :
    HasTrefoilHexagon K ∨
    ∃ d : PinData K L, FromRays d ∧ BoundaryControl d ∧
      (anchorLabels d).Finite ∧
      (∃ I J, (d.P,I,J) ∈ anchorLabels d ∧ FixedSections d I J) ∧
      ∀ n, ∃ (x : FrameBase d.τ) (l : LineParam),
        RearApproach d n x l ∧ (x.2 false).val = 0 ∧ (x.2 true).val ∈ Ioo (0:ℝ) 1 ∧
        vertices K 0 x ∈ d.B ∧ vertices K 0 x 2 ∈ through K l ∧ vertices K 0 x 3 ∈ through K l ∧
        ((∀ i, vertices K 0 x i ∈ through K l) → Rear.BoundaryStraddling K L x l) :=
  (interval_reduction weak tame ne).imp_right (fun h => h.records cl)

end
end Tame
