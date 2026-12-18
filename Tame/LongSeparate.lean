module

public import Tame.SplitLimit

@[expose] public section

/-!
# Separation at a split with long straight arcs

The six labels have a bipartition into A,Z and U,V,W,D. At zero gap
levels, no chord joining labels on the same side lies in the knot. In
particular a triple cannot have all three joining segments in the knot.
This argument also covers either split collapsing to a single point.
-/

set_option maxHeartbeats 2000000

namespace Tame.Ray
open Set
noncomputable section

variable {K : Knot}

private theorem bipartite_separation {A U V W Z D : Space}
    (az : ¬ segment ℝ A Z ⊆ range K.curve)
    (uv : ¬ segment ℝ U V ⊆ range K.curve)
    (uw : ¬ segment ℝ U W ⊆ range K.curve)
    (ud : ¬ segment ℝ U D ⊆ range K.curve)
    (vw : ¬ segment ℝ V W ⊆ range K.curve)
    (vd : ¬ segment ℝ V D ⊆ range K.curve)
    (wd : ¬ segment ℝ W D ⊆ range K.curve) :
    SeparatedTriples K ![A,U,V,W,Z,D] := by
  let side : Fin 6 → Bool := ![true,false,false,false,true,false]
  let P : Fin 6 → Space := ![A,U,V,W,Z,D]
  have opposite (i j : Fin 6) (ne : i ≠ j) (seg : segment ℝ (P i) (P j) ⊆ range K.curve) :
      side i ≠ side j := by
    fin_cases i <;> fin_cases j <;> simp_all [P, side, segment_symm]
  have two : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  rintro i j k ij ik jk ⟨a,b,c⟩
  exact two _ _ _ (opposite i j ij a) (opposite i k ik b) (opposite j k jk c)

private theorem no_interleaved_chord {x a y b : ℝ}
    (xa : x < a) (ay : a < y) (yb : y < b) (bx : b < x+1)
    (badA : ¬ segment ℝ (K.curve x) (K.curve a) ⊆ range K.curve)
    (badB : ¬ segment ℝ (K.curve x) (K.curve b) ⊆ range K.curve) :
    ¬ segment ℝ (K.curve x) (K.curve y) ⊆ range K.curve := by
  intro seg
  rcases chord_gap K xa ay yb bx seg with h|h
  · exact badA (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)
  · exact badB (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)

variable {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

/-- A zero level may move U along the line, but its station remains
strictly on the negative side of W. -/
theorem Straight.negative_station (q : Straight K z a b r s) {h : Time} {l : LineParam}
    (onW : second K z ∈ through K l) (zeroA : increase K l z.1 h = 0) :
    ∃ x : ℝ, x < 0 ∧ secant K z x = travel K (z,h) := by
  obtain ⟨c,hc,eq⟩ := q.positive_scalar onW zeroA
  have hp := norm_pos_iff.mpr (secant_nonzero K q.positive z)
  refine ⟨-(c * ‖second K z - first K z‖), neg_neg_of_pos (mul_pos hc hp), ?_⟩
  rw [secant, direction, smul_smul, neg_mul,
      mul_inv_cancel_right₀ hp.ne',neg_smul,← eq]
  abel

/-- Every limiting split, including a long gap along a straight subarc,
has separated triples in the traversal order A,U,V,W,Z,D. -/
theorem Straight.long_separate (q : Straight K z a b r s) {h j : Time} {l : LineParam}
    (onW : second K z ∈ through K l)
    (zeroA : increase K l z.1 h = 0)
    (zeroW : increase K l (z.1.val + z.2.val) j = 0) :
    SeparatedTriples K ![first K z, travel K (z,h), travel K (z,a), second K z,
      K.curve (z.1.val+z.2.val+j.val), travel K (z,b)] := by
  obtain ⟨x,hx,ex⟩ := q.negative_station (h := h) (l := l) onW zeroA
  have uv := barrier K q.positive q.redProgress hx.le
  have ud := barrier K q.positive q.blueProgress hx.le
  rw [ex,q.redHit] at uv
  rw [ex,q.blueHit] at ud
  obtain ⟨ha,jb⟩ := q.split_order (l := l) (h := h.val) (k := j.val) zeroA zeroW
  have av := q.separated (show (0 : Fin 4) ≠ 1 by decide)
  have ad := q.separated (show (0 : Fin 4) ≠ 3 by decide)
  have vw := q.separated (show (1 : Fin 4) ≠ 2 by decide)
  have wd := q.separated (show (2 : Fin 4) ≠ 3 by decide)
  have az := no_interleaved_chord (K := K)
    (x := z.1.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val+j.val) (b := z.1.val+b.val)
    (by linarith only [q.firstGap]) (by linarith only [q.secondGap,j.property.1])
    (by linarith only [jb]) (by linarith only [q.fourthGap])
    av ad
  have uw := no_interleaved_chord (K := K)
    (x := z.1.val+h.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val) (b := z.1.val+b.val)
    (by linarith only [ha]) (by linarith only [q.secondGap]) (by linarith only [q.thirdGap])
    (by linarith only [q.fourthGap,h.property.1]) uv ud
  exact bipartite_separation (K := K) (A := first K z) (Z := K.curve (z.1.val+z.2.val+j.val))
    (U := travel K (z,h)) (W := second K z) (V := travel K (z,a)) (D := travel K (z,b)) az uv uw ud
    vw q.hit_gap wd

end
end Tame.Ray
