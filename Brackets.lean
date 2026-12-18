module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Generic slopes and contacts on a parameter interval

At a nonexceptional value of a real function, every relative neighborhood of
every occurrence contains values strictly above and strictly below it. The
exceptional set is countable even for discontinuous functions. Applying this
to a ratio requires continuity only to keep the denominator of constant sign.

A bracket may contain a whole interval of zeros. Its two endpoint signs
therefore give separate accessible zeros, which need not agree.
-/
@[expose] public section
namespace Tame.Directions
open Set Topology TopologicalSpace

/-- The endpoints are ordered by the signs of `h`, with either parameter order. -/
def Bracket (I : Set ℝ) (g h : ℝ → ℝ) : Prop :=
  ∃ u ∈ I, ∃ v ∈ I, (∀ t ∈ uIcc u v, 0 < g t) ∧ h u < 0 ∧ 0 < h v

/-- All relative local extremum values are among the suprema and infima
of the images of the traces of a countable basis. -/
theorem two_sided_except (I : Set ℝ) (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ I, f t = m →
      ∀ U ∈ 𝓝 t, (∃ u ∈ U ∩ I, f u < m) ∧ (∃ v ∈ U ∩ I, m < f v) := by
  let low := fun U : Set ℝ => sInf (f '' (U ∩ I))
  let high := fun U : Set ℝ => sSup (f '' (U ∩ I))
  have c := countable_countableBasis ℝ
  refine ⟨_, (c.image low).union (c.image high), ?_⟩
  intro m hm t ht he U hU
  obtain ⟨V, hV, htV, hVU⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hU
  have hmV : m ∈ f '' (V ∩ I) := ⟨t, ⟨htV, ht⟩, he⟩
  constructor
  · by_contra no
    have least : IsLeast (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨u, ⟨hu, huI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨u, ⟨hVU hu, huI⟩, lt⟩
    exact hm (.inl ⟨V, hV, least.csInf_eq⟩)
  · by_contra no
    have greatest : IsGreatest (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨v, ⟨hv, hvI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨v, ⟨hVU hv, hvI⟩, lt⟩
    exact hm (.inr ⟨V, hV, greatest.csSup_eq⟩)

/-- The witnesses can be chosen so the entire intervening interval lies
in any prescribed relative neighborhood of the contact. -/
theorem segments_except {a b : ℝ} (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, f t = m →
      ∀ W ∈ 𝓝[Icc a b] t, ∃ u ∈ Icc a b, ∃ v ∈ Icc a b,
        uIcc u v ⊆ W ∧ f u < m ∧ m < f v := by
  obtain ⟨Bad, hc, H⟩ := two_sided_except (Icc a b) f
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he W hW
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨⟨u, ⟨hu, huI⟩, lu⟩, ⟨v, ⟨hv, hvI⟩, lv⟩⟩ :=
    H m hm t ht he _ (Metric.ball_mem_nhds t hr)
  rw [Real.ball_eq_Ioo] at hu hv hs
  refine ⟨u, huI, v, hvI, ?_, lu, lv⟩
  exact (subset_inter (ordConnected_Ioo.uIcc_subset hu hv) (uIcc_subset_Icc huI hvI)).trans hs

/-- For every nonexceptional slope, each nonzero contact admits a bracket
on the same half-ray side of the origin. -/
theorem bracket_except {a b : ℝ} {x y : ℝ → ℝ}
    (_cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b)) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, x t = m*y t →
      (0 < y t → Bracket (Icc a b) y (fun s => x s - m*y s)) ∧
      (y t < 0 → Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s)) := by
  obtain ⟨Bad, hc, H⟩ := segments_except (a := a) (b := b) (fun s => x s / y s)
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he
  constructor
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne').mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds hy))
    refine ⟨u, hu, v, hv, fun _ hs => hsgn hs, ?_, ?_⟩
    · exact sub_neg.mpr ((div_lt_iff₀ (hsgn left_mem_uIcc)).mp lu)
    · exact sub_pos.mpr ((lt_div_iff₀ (hsgn right_mem_uIcc)).mp lv)
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne).mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Iio_mem_nhds hy))
    refine ⟨v, hv, u, hu, ?_, ?_, ?_⟩
    · rw [uIcc_comm]
      exact fun _ hs => neg_pos.mpr (hsgn hs)
    · exact sub_neg.mpr ((lt_div_iff_of_neg (hsgn right_mem_uIcc)).mp lv)
    · exact sub_pos.mpr ((div_lt_iff_of_neg (hsgn left_mem_uIcc)).mp lu)

/-- Reverse the sign convention and exchange the endpoints. -/
theorem Bracket.neg {I : Set ℝ} {g h : ℝ → ℝ} (br : Bracket I g h) :
    Bracket I g (fun s => -h s) := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  exact ⟨v, hv, u, hu, uIcc_comm u v ▸ hg, neg_neg_of_pos lv, neg_pos.mpr lu⟩

/-- The closure of the negative part meets the nonnegative part inside
the bracket. Continuity forces equality at their intersection. -/
theorem Bracket.zero_neg {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0} := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  let N := {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0}
  have sub := uIcc_subset_Icc hu hv
  have cover : uIcc u v ⊆ closure N ∪ (Icc a b ∩ h ⁻¹' Ici 0) := by
    intro s hs
    rcases lt_or_ge (h s) 0 with lt | ge
    · exact .inl (subset_closure ⟨sub hs, hg s hs, lt⟩)
    · exact .inr ⟨sub hs, ge⟩
  obtain ⟨t, ht, htN, _, ge⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_uIcc _ _
      isClosed_closure (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      cover ⟨u, left_mem_uIcc, subset_closure ⟨hu, hg u left_mem_uIcc, lu⟩⟩
      ⟨v, right_mem_uIcc, hv, lv.le⟩
  have nonpos : closure N ⊆ Icc a b ∩ h ⁻¹' Iic 0 :=
    closure_minimal (fun _ hs => ⟨hs.1, hs.2.2.le⟩)
      (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  exact ⟨t, sub ht, hg t ht, le_antisymm (nonpos htN).2 ge, htN⟩

/-- The positive part may approach a different zero of the same bracket. -/
theorem Bracket.zero_pos {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ 0 < h s} := by
  simpa only [neg_eq_zero, neg_neg_iff_pos] using br.neg.zero_neg ch.neg

end Tame.Directions
