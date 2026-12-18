module

public import Tame.Incompressible
public import Tame.StraightRecord
public import Tame.ChordGap
public import Tame.TripleLimit

@[expose] public section

/-!
# Four separated contacts

Cyclic order forbids the two outer chords. Positive distance progress
forbids all chords across the base station. No hypothesis about the
number of components of the line section is used.
-/
namespace Tame.Ray
open Set
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

theorem station_between (K : Knot) (ht : 0 < τ) {x y w : ℝ}
    (h : secant K z w ∈ segment ℝ (secant K z x) (secant K z y)) : w ∈ uIcc x y := by
  rw [station_segment] at h
  obtain ⟨u,hu,e⟩ := h
  rwa [← (secant_isometry K ht z).injective e]

theorem Straight.base_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (first K z) (second K z) ⊆ range K.curve := by
  intro sub
  have gap := chord_gap K (a := z.1.val) (b := z.1.val + a.val)
    (c := z.1.val + z.2.val) (d := z.1.val + b.val)
    (by linarith [q.firstGap]) (by linarith [q.secondGap])
    (by linarith [q.thirdGap]) (by linarith [q.fourthGap]) sub
  change travel K (z,a) ∈ segment ℝ (first K z) (second K z) ∨
    travel K (z,b) ∈ segment ℝ (first K z) (second K z) at gap
  have out {t : ℝ} (ht : 0 < t) :
      secant K z t ∉ segment ℝ (first K z) (second K z) := by
    intro h
    rw [← secant_zero K z, ← secant_first K q.positive z] at h
    rcases mem_uIcc.mp (station_between K q.positive h) with hh|hh <;>
      linarith [norm_nonneg (second K z - first K z)]
  rw [← q.redHit, ← q.blueHit] at gap
  exact gap.elim (out (station_pos K q.positive q.redProgress))
    (out (station_pos K q.positive q.blueProgress))

theorem Straight.hit_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (travel K (z,a)) (travel K (z,b)) ⊆ range K.curve := by
  intro sub
  have gap := chord_gap K (a := z.1.val + a.val) (b := z.1.val + z.2.val)
    (c := z.1.val + b.val) (d := z.1.val + 1)
    (by linarith [q.secondGap]) (by linarith [q.thirdGap]) (by linarith [q.fourthGap])
    (by linarith [q.firstGap]) sub
  rw [K.periodic] at gap
  change second K z ∈ segment ℝ (travel K (z,a)) (travel K (z,b)) ∨
    first K z ∈ segment ℝ (travel K (z,a)) (travel K (z,b)) at gap
  rw [← q.redHit, ← q.blueHit] at gap
  have out {t : ℝ} (ht : t ≤ 0) :
      secant K z t ∉ segment ℝ (secant K z r) (secant K z s) := by
    intro h
    rcases mem_uIcc.mp (station_between K q.positive h) with hh|hh <;>
      linarith [station_pos K q.positive q.redProgress,station_pos K q.positive q.blueProgress]
  rcases gap with h|h
  · exact out le_rfl (by rwa [secant_zero])
  · exact out (neg_nonpos.mpr (norm_nonneg (second K z - first K z)))
      (by rwa [secant_first K q.positive z])

theorem Straight.separated (q : Straight K z a b r s) :
    Pairwise (fun i j => ¬ segment ℝ (K.curve (quadTimes z a b i))
      (K.curve (quadTimes z a b j)) ⊆ range K.curve) := by
  have ab := barrier K q.positive q.redProgress
    (neg_nonpos.mpr (norm_nonneg (second K z - first K z)))
  have ad := barrier K q.positive q.blueProgress
    (neg_nonpos.mpr (norm_nonneg (second K z - first K z)))
  have cb := barrier K q.positive q.redProgress le_rfl
  have cd := barrier K q.positive q.blueProgress le_rfl
  rw [secant_first K q.positive z, q.redHit] at ab
  rw [secant_first K q.positive z, q.blueHit] at ad
  rw [secant_zero, q.redHit] at cb
  rw [secant_zero, q.blueHit] at cd
  intro i j ne
  fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim
          | solve | exact ab | exact ad | exact cb | exact cd | exact q.base_gap | exact q.hit_gap
          | (rw [segment_symm]; first | exact ab | exact ad | exact cb | exact cd | exact q.base_gap | exact q.hit_gap)

/-- The grouping uses column order V,U,Z,W,A,D. Its image uses curve
order A,V,W,D for the four distinct contacts. -/
def group : Fin 6 → Fin 4 := ![1,0,2,2,0,3]

theorem Straight.split_limit (q : Straight K z a b r s) :
    SeparatedTriples K (K.curve ∘ quadTimes z a b ∘ group) := by
  apply SeparatedTriples.of_groups group
  · decide
  exact fun _ _ ne => q.separated ne

/-- Every sufficiently small splitting of this collapsed tuple has
the straight-component separation needed in the planar case. -/
theorem Straight.split_stable (q : Straight K z a b r s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ⦃p : ℝ⦄ ⦃v w : Model.Point⦄ (R : Lift.Record K p v w),
      (∀ i, dist (R.P i) (K.curve (quadTimes z a b (group i))) < ε) → R.NoTriple := by
  obtain ⟨ε,he,ok⟩ := uniform_noTriple (K := K)
    (isCompact_singleton (x := K.curve ∘ quadTimes z a b ∘ group))
    (by rintro P rfl; exact q.split_limit)
  exact ⟨ε,he,fun _ _ _ R => ok R _ rfl⟩

theorem separated_quadrisecant (K : Knot) (h : LocalIncompressible K) :
    ∃ (τ : ℝ) (z : Base τ) (a b : Time) (r s : ℝ), Straight K z a b r s ∧
      StrictMono (quadTimes z a b) ∧ quadTimes z a b 3 < quadTimes z a b 0 + 1 ∧
      (∀ i, secant K z (stations K z r s i) = K.curve (quadTimes z a b i)) ∧
      Pairwise (fun i j => ¬ segment ℝ (K.curve (quadTimes z a b i))
        (K.curve (quadTimes z a b j)) ⊆ range K.curve) := by
  obtain ⟨ρ,hp,hs,he⟩ := essential_of_incompressible K h
  obtain ⟨τ,z,a,b,r,s,q⟩ := straight_record K hp hs he
  exact ⟨τ,z,a,b,r,s,q,q.order.1,q.order.2,q.point,q.separated⟩

end
end Tame.Ray
