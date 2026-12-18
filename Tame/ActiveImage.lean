module

public import Tame.KnotRay
public import Tame.Continuation
public import Tame.Displacement
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Active contacts on a continuous knot

A contact with a closed set is active when the curve does not stay in
that set on a neighborhood of the parameter. The real parameter line
is a periodic lift. Cutting it at an inactive time gives a compact set
of representatives on which the curve is injective.
-/

namespace Tame.Knot
open Set
noncomputable section

variable (K : Knot) {H : Set Space}

/-- Active parameters on the periodic lift of the knot. -/
def activeTimes (H : Set Space) : Set ℝ := frontier (K.curve ⁻¹' H)

/-- Active positions in the ambient space. -/
def activeImage (H : Set Space) : Set Space := K.curve '' K.activeTimes H

theorem activeTimes_eq (hH : IsClosed H) :
    K.activeTimes H = (K.curve ⁻¹' H) \ interior (K.curve ⁻¹' H) :=
  (hH.preimage K.continuous).frontier_eq

theorem activeTimes_interior (hH : IsClosed H) :
    interior (K.activeTimes H) = ∅ :=
  interior_frontier (hH.preimage K.continuous)

theorem activeTimes_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeTimes H) := by
  rw [isTotallyDisconnected_iff_lt]
  intro x _ y _ hxy
  by_contra! h
  have sub : Ioo x y ⊆ K.activeTimes H := by
    intro z hz
    by_contra hn
    exact h z hn hz
  have h' := (Set.nonempty_Ioo.mpr hxy).mono (interior_maximal sub isOpen_Ioo)
  rw [K.activeTimes_interior hH] at h'
  exact Set.not_nonempty_empty h'

theorem activeImage_subset (hH : IsClosed H) : K.activeImage H ⊆ H := by
  rw [activeImage, K.activeTimes_eq hH]
  exact image_subset_iff.mpr diff_subset

/-- Activity is independent of the chosen integer lift. -/
theorem mem_activeTimes_sub_int (H : Set Space) (t : ℝ) (j : ℤ) :
    t - j ∈ K.activeTimes H ↔ t ∈ K.activeTimes H := by
  let e := Homeomorph.subRight (j : ℝ)
  have eq : e ⁻¹' (K.curve ⁻¹' H) = K.curve ⁻¹' H := by
    ext x
    change K.curve (x - j) ∈ H ↔ K.curve x ∈ H
    rw [show K.curve (x - j) = K.curve x by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := x) j]
  change t ∈ e ⁻¹' frontier (K.curve ⁻¹' H) ↔ t ∈ frontier (K.curve ⁻¹' H)
  rw [e.preimage_frontier, eq]

/-- A spatial position is active exactly when any parameter above it is. -/
theorem curve_mem_activeImage_iff (H : Set Space) (t : ℝ) :
    K.curve t ∈ K.activeImage H ↔ t ∈ K.activeTimes H := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨s,hs,he⟩
  have eq : Int.fract s = Int.fract t :=
    K.embedded ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      ((Ray.knot_fract K s).trans (he.trans (Ray.knot_fract K t).symm))
  have hf : Int.fract s ∈ K.activeTimes H := (K.mem_activeTimes_sub_int H s ⌊s⌋).mpr hs
  rw [eq] at hf
  exact (K.mem_activeTimes_sub_int H t ⌊t⌋).mp hf

/-- At a zero of the height function, activity is exactly the availability
of at least one departure side in the displacement equations. -/
theorem curve_mem_activeImage_zero_iff {h : Space → ℝ} {t : ℝ} (hz : h (K.curve t) = 0) :
    K.curve t ∈ K.activeImage {x | h x = 0} ↔
      Displacement.upAt (h ∘ K.curve) t ∨ Displacement.downAt (h ∘ K.curve) t := by
  have eq : (K.curve ⁻¹' {x | h x = 0})ᶜ =
      {s | 0 < h (K.curve s)} ∪ {s | h (K.curve s) < 0} := by
    ext s
    exact ne_iff_lt_or_gt.trans or_comm
  rw [K.curve_mem_activeImage_iff, activeTimes, frontier_eq_closure_inter_closure, eq,
    closure_union, mem_inter_iff, and_iff_right (subset_closure (show t ∈
      K.curve ⁻¹' {x | h x = 0} from hz))]
  rfl

theorem activeImage_interval (H : Set Space) (a : ℝ) :
    K.activeImage H = K.curve '' (Icc a (a+1) ∩ K.activeTimes H) := by
  refine Subset.antisymm ?_ (image_mono inter_subset_right)
  rintro _ ⟨t,ht,rfl⟩
  let j := ⌊t-a⌋
  refine ⟨t - j, ⟨?_, (K.mem_activeTimes_sub_int H t j).mpr ht⟩, ?_⟩
  · change t - (⌊t-a⌋ : ℝ) ∈ Icc a (a+1)
    exact ⟨by linarith [Int.floor_le (t-a)], by linarith [Int.lt_floor_add_one (t-a)]⟩
  · simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := t) j

/-- Compactness of the spatial image holds for any frontier. -/
theorem activeImage_compact (H : Set Space) : IsCompact (K.activeImage H) := by
  rw [K.activeImage_interval H 0]
  exact (isCompact_Icc.inter_right isClosed_frontier).image K.continuous

/-- Cut the lift at a time outside the frontier to avoid double counting
the identified endpoints of a period. -/
theorem activeImage_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeImage H) := by
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K.activeTimes H := by
    by_contra! all
    have eq : K.activeTimes H = univ := eq_univ_of_forall all
    have h := K.activeTimes_interior hH
    rw [eq, interior_univ] at h
    exact Set.univ_nonempty.ne_empty h
  let S := Icc a (a+1) ∩ K.activeTimes H
  have hc : IsCompact S := isCompact_Icc.inter_right isClosed_frontier
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let f : S → Space := fun x => K.curve x
  have lt (x : S) : a < x.val :=
    x.property.1.1.lt_of_ne (by intro e; exact ha (e.symm ▸ x.property.2))
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with hxy | hxy | hxy
    · exact (Ray.knot_distinct K hxy (by linarith [lt x, y.property.1.2]) h).elim
    · exact hxy
    · exact (Ray.knot_distinct K hxy (by linarith [lt y, x.property.1.2]) h.symm).elim
  have cont : Continuous f := K.continuous.comp continuous_subtype_val
  have emb := (cont.isClosedEmbedding inj).isEmbedding
  have ran : range f = K.curve '' S := by
    ext x
    exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩, fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩
  rw [K.activeImage_interval H a, ← ran, emb.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun u hu => K.activeTimes_totallyDisconnected hH u (hu.trans inter_subset_right)

theorem activeImage_compact_totallyDisconnected (hH : IsClosed H) :
    IsCompact (K.activeImage H) ∧ IsTotallyDisconnected (K.activeImage H) :=
  ⟨K.activeImage_compact H, K.activeImage_totallyDisconnected hH⟩

/-- Every positive scale admits a finite partition of the active positions
into relatively clopen pieces of pairwise distance less than that scale. -/
theorem activeImage_partition (hH : IsClosed H) {ε : ℝ} (hε : 0 < ε) :
    ∃ tag : K.activeImage H → Space, (range tag).Finite ∧
      (∀ c, IsClopen {x | tag x = c}) ∧
      ∀ x y, tag x = tag y → dist (x : Space) (y : Space) < ε := by
  letI : CompactSpace (K.activeImage H) :=
    isCompact_iff_compactSpace.mp (K.activeImage_compact H)
  letI : TotallyDisconnectedSpace (K.activeImage H) :=
    totallyDisconnectedSpace_subtype_iff.mpr (K.activeImage_totallyDisconnected hH)
  let U (c : Space) := (Subtype.val : K.activeImage H → Space) ⁻¹' Metric.ball c (ε/2)
  have ho (c) : IsOpen (U c) := Metric.isOpen_ball.preimage continuous_subtype_val
  have cover (x : K.activeImage H) : ∃ c, connectedComponent x ⊆ U c := by
    refine ⟨x.val, ?_⟩
    rw [connectedComponent_eq_singleton, singleton_subset_iff]
    exact Metric.mem_ball_self (half_pos hε)
  obtain ⟨tag, hf, hc, hnear⟩ := Continuation.clopen_refinement ho cover
  refine ⟨tag, hf, hc, ?_⟩
  intro x y hxy
  have hx : dist x.val (tag x) < ε/2 := hnear x
  have hy : dist y.val (tag y) < ε/2 := hnear y
  rw [hxy] at hx
  linarith [dist_triangle_right x.val y.val (tag y)]

end
end Tame.Knot
