module

public import SweepFiber
public import SweepRequest
public import SweepThresholdFields

@[expose] public section

/-!
# Applying the station sweep to actual records

On a late test suppose the order restrictions hold near the bases of P.
Choose the continuous multipliers there and request a cone displacement
on the original universal component. Its two station evaluations give
the impossible scalar order test.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

namespace Sweep

theorem Fields.impossible {T₀ T : (A.test m n k).B → ℝ}
    {U : Set (A.test m n k).B} {r : ℝ}
    {f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ}
    (fields : Fields A E rev x y t m n k (A.R 0).σ T₀ U r T f)
    (rows : A.SweepRecords E rev m n k)
    (ok : ∀ z : (A.test m n k).S, (A.test m n k).base z ∈ U → good A E rev t y T₀ z) :
    False := by
  let D := A.test m n k
  obtain ⟨z,hz,b,X,Y,lt,ax,hit⟩ := A.sweep_request m n k E rev f fields.cont
  let v := D.base z
  let coeff := fun i => f i (⟨v,hz⟩,D.stationOf i z)
  let horizontal := coeff (!rev)
  let vertical := coeff rev
  have other (l : A.mark z (!rev) < A.mark z rev) : b ≠ rev := by
    rintro rfl
    exact lt_asymm lt l
  have same (l : A.mark z rev < A.mark z (!rev)) : b = rev := by
    by_contra ne
    have flip : b = (!rev) := by
      cases b <;> cases rev <;> first | rfl | exact (ne rfl).elim
    rw [flip,Bool.not_not] at lt
    exact lt_asymm lt l
  have high (hi : v ∈ U) (hr : T₀ v + (A.R 0).σ/2 < A.mark z (!rev)) :
      D.sweepNonneg E z (!rev) := by
    rcases ok z hi with below|above
    · have hs := A.control.pos.2.1
      exact False.elim (by dsimp [v,D] at hr; linarith only [hr,below.1,hs])
    exact above.2.1
  have hs := A.control.pos.2.1
  apply OrderTest.impossible (σ := (A.R 0).σ) (T₀ := T₀ v) (T := T v)
    (R := A.mark z (!rev)) (B := A.mark z rev) (r := horizontal) (d := vertical)
    (inside := v ∈ U) (later := later A rev t y z)
    (redMinus := D.side E.H E.d z.val (sweepAxis (!rev)) (-1))
    (bluePlus := D.side E.H E.d z.val (sweepAxis rev) 1)
    (blueMinus := D.side E.H E.d z.val (sweepAxis rev) (-1))
  refine ⟨hs,A.sweep_gap z rev,fields.above v,?_,fields.red z hz,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hn
    have bound (i : Bool) : A.mark z i ≤ lastStation K := (D.stationOf i z).property.2
    constructor
    · linarith only [bound (!rev),fields.out v hn]
    linarith only [bound rev,fields.out v hn]
  · rcases fields.blue z hz with ⟨_,hd,hp⟩ | ⟨loc,hd,neg⟩
    · exact Or.inl ⟨hd,fun pos => fields.near z hz (hp pos)⟩
    refine Or.inr ⟨?_,hd,neg⟩
    exact union_subset_union_right _ (image_mono (Icc_subset_Icc fields.marker.1.1.le le_rfl)) loc
  · intro hi
    rcases ok z hi with below|⟨hr,nn,hg⟩
    · exact Or.inl below
    refine Or.inr ⟨hr,rows.red z hz ax hit nn,?_,?_⟩
    · exact fun _ neg => rows.blue z hz ax hit (sweep_turn nn neg)
    intro l far
    exact (hg.resolve_left (not_lt.mpr l.le)).resolve_left (not_not.mpr far)
  · intro l hr hd ratio
    obtain ⟨_,i,j,row⟩ := rows.pos z hz ax lt hit hr hd (by rw [if_pos (same l)]; exact ratio)
    exact row.sweep_side
  · intro _ hr hd
    obtain ⟨_,i,j,row⟩ := rows.neg z hz ax lt hit hr hd
    simpa only [neg_neg] using row.sweep_side
  · intro l hr hd ratio
    exact other l (rows.pos z hz ax lt hit hr hd (by rw [if_neg (other l)]; exact ratio)).1
  · exact fun l hr hd => other l (rows.neg z hz ax lt hit hr hd).1
  · exact fun l hr hd => rows.horiz z hz ax lt hit hr hd (other l)
  intro hi big zero
  have nn := high hi big
  constructor
  · intro hd
    exact rows.vert z hz ax hit zero (s := 1) (.inl rfl) (by rw [one_mul]; exact hd) nn
  intro hd
  simpa only [neg_neg] using rows.vert z hz ax hit zero (s := -1) (.inr rfl)
    (by rw [neg_one_mul]; exact neg_pos.mpr hd) nn

end Sweep
open Sweep

theorem Persistent.force_alternating (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k) (rows : A.SweepRecords E rev m n k)
    (T₀ : (A.test m n k).B → ℝ) (c : Continuous T₀)
    (acc : ∀ (z : (A.test m n k).S) (i : Bool), A.hitPoint i z = point K rev t →
      |A.mark z i - T₀ ((A.test m n k).base z)| < (A.R 0).σ / 8) :
    Blocked A E rev t y m n k := by
  by_contra safe
  let D := A.test m n k
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨U,oU,ok⟩ := whole_fiber D.base_cont (good_open A E rev t y T₀ c)
  have incl (w : D.S) (hw : D.base w ∈ connectedComponent (A.b (cell m n k)))
      (pw : A.hitPoint rev w = point K rev t) :
      D.base w ∈ U ∧ |A.mark w rev - T₀ (D.base w)| < (A.R 0).σ / 4 := by
    refine ⟨(ok _).mpr (h.at_fiber splice bounds T₀ acc safe w hw pw),?_⟩
    exact (acc w rev pw).trans (by linarith only [A.control.pos.2.1])
  obtain ⟨_,_,_,f⟩ := h.sweep seam m n k _ T₀ c U oU incl
  exact f.impossible rows fun z hz => (ok _).mp hz z rfl

theorem Persistent.alternating (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (splice : A.Spliced) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Blocked A E rev t y m n k := by
  filter_upwards [A.ready,A.sweep_distance] with m ready dist n
  filter_upwards [h.mixed.sweep_restrict no ready n,h.mixed.sweep_records no ready n,
    dist n] with k bounds rows estimate
  obtain ⟨T₀,c,acc⟩ := estimate (point K rev t)
  exact h.force_alternating seam splice bounds rows T₀ c acc

end
end Tame.Ray.Box.Mixed
