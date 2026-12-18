module

public import Tame.KnotRay
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Interleaved contacts along a knot

The two closed arcs between the alternating parameters cover the knot
and meet only at their endpoints. Any connected subset of the knot
joining the remaining two parameters must pass through one endpoint.
-/
namespace Tame.Ray
open Set

theorem connected_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    {S : Set Space} (conn : IsPreconnected S) (sub : S ⊆ range K.curve)
    (ha : K.curve a ∈ S) (hc : K.curve c ∈ S) : K.curve b ∈ S ∨ K.curve d ∈ S := by
  let U := K.curve '' Icc b d
  let V := K.curve '' Icc d (b + 1)
  have cover : S ⊆ U ∪ V := by
    intro x hx
    obtain ⟨s,rfl⟩ := sub hx
    let t := s - ⌊s - b⌋
    have ht : K.curve t = K.curve s := by
      simpa only [t,mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-b⌋
    rcases le_total t d with h|h
    · exact Or.inl ⟨t,⟨by unfold t; linarith [Int.floor_le (s-b)],h⟩,ht⟩
    · exact Or.inr ⟨t,⟨h,by unfold t; linarith [Int.lt_floor_add_one (s-b)]⟩,ht⟩
  have closedU : IsClosed U := (isCompact_Icc.image K.continuous).isClosed
  have closedV : IsClosed V := (isCompact_Icc.image K.continuous).isClosed
  obtain ⟨x,hx,⟨t,ht,et⟩,⟨u,hu,eu⟩⟩ :=
    isPreconnected_closed_iff.mp conn U V closedU closedV cover
      ⟨_,hc,c,⟨bc.le,cd.le⟩,rfl⟩ ⟨_,ha,a+1,⟨da.le,by linarith⟩,K.periodic a⟩
  rcases ht.1.eq_or_lt with e|bt
  · left
    rwa [e,et]
  rcases ht.2.eq_or_lt with e|td
  · right
    rwa [← e,et]
  exact (knot_distinct K (td.trans_le hu.1)
    (hu.2.trans_lt (by linarith)) (et.trans eu.symm)).elim

theorem chord_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    (sub : segment ℝ (K.curve a) (K.curve c) ⊆ range K.curve) :
    K.curve b ∈ segment ℝ (K.curve a) (K.curve c) ∨
    K.curve d ∈ segment ℝ (K.curve a) (K.curve c) :=
  connected_gap K ab bc cd da (convex_segment _ _).isPreconnected sub
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end Tame.Ray
