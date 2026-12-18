module

public import SweepConeDef
public import SweepConePair
public import MixedRequest

@[expose] public section

/-!
# Pointwise cone calculations for varying station multipliers

All conclusions refer to the two actual contacts on the same universal
record. In particular a zero entry does not require a limiting argument.
-/

namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

theorem sweep_ratio {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {b : Bool} {x y u v : ℝ} (ax : NearAxis f b x y) (hu : 0 < u) (hv : 0 < v)
    (ratio : if b then u ≤ v else v ≤ u) : NearAxis f b (u*x) (v*y) := by
  obtain ⟨hx,hy,h⟩ := ax
  refine ⟨mul_pos hu hx,mul_pos hv hy,?_⟩
  cases b
  · exact fun i hi => sweep_horizontal_ratio sec hx hv ratio i (h i hi)
  · exact fun i hi => sweep_vertical_ratio sec hy hu ratio i (h i hi)

variable {K : Knot} (D : ConeTest K) {P : Set Space}

private theorem sweep_side (E : PlaneEquation P) {z : TestPoint D.τ} {i : Fin 6} {s c : ℝ}
    (hc : Allowed (upAt (fun t => E.H (K.curve t) - E.d) (D.time z i))
      (downAt (fun t => E.H (K.curve t) - E.d) (D.time z i)) c)
    (pos : 0 < s * c) : D.side E.H E.d z i s := by
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · exact closure_mono (fun _ h => mul_pos hs h) (hc.1 hc')
  · exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) (hc.2 hc')

variable {p : D.B} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)

include h inside in
private theorem sweep_pair {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ (i j : Fin 6) (u v : ℝ), i < j ∧
      pairMix (Model.orient i • D.unsigned z.val i)
        (Model.orient j • D.unsigned z.val j) u v = w ∧
      (∀ a : ℝ, 0 < a * u → D.side E.H E.d z.val i a) ∧
      (∀ a : ℝ, 0 < a * v → D.side E.H E.d z.val j a) := by
  obtain ⟨on,sp⟩ := h.1 z inside
  obtain ⟨r,s,ne,cover⟩ :=
    cone_two_active E.plane on sp modelToCyclic modelToCyclic_injective
  have ordered {p q : Vertex → Prop} (hh : Covers p q r s) :
      ∃ i j : Vertex, i < j ∧ Covers p q i j := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨r,s,lt,hh⟩
    · exact ⟨s,r,gt,fun k hk => (hh k hk).symm⟩
  obtain ⟨i,j,lt,cov⟩ := ordered cover
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  exact ⟨i,j,c i,c j,lt,eq,
    fun _ => D.sweep_side E (z := z.val) (i := i) (hc i),
    fun _ => D.sweep_side E (z := z.val) (i := j) (hc j)⟩

include h inside in
private theorem sweep_angles {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ (i j : Fin 6) (u v : ℝ), i < j ∧
      pairMix (D.unsigned z.val i) (D.unsigned z.val j) u v = w ∧
      (∀ a : ℝ, 0 < a * u → D.side E.H E.d z.val i (a * Model.orient i)) ∧
      (∀ a : ℝ, 0 < a * v → D.side E.H E.d z.val j (a * Model.orient j)) := by
  obtain ⟨i,j,u,v,ij,eq,si,sj⟩ := D.sweep_pair h z inside hit
  refine ⟨i,j,Model.orient i * u,Model.orient j * v,ij,?_,?_,?_⟩
  · rw [← eq]
    apply Prod.ext <;> simp [pairMix] <;> ring
  · exact fun a ha => si _ (by rwa [mul_assoc])
  · exact fun a ha => sj _ (by rwa [mul_assoc])

variable (reg : D.Regular)
include h inside reg

theorem sweep_nonneg {w : Plane} {b : Bool} (hit : D.cone E.H E.d z.val w)
    (nn : D.sweepNonneg E z b) : 0 ≤ (if b then w.2 else w.1) := by
  obtain ⟨i,j,u,v,_,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have sec := D.sectors_at reg z
  have col (k : Fin 6) (t : ℝ)
      (sk : ∀ a : ℝ, 0 < a * t → D.side E.H E.d z.val k (a * Model.orient k)) :
      0 ≤ t * (if b then (D.unsigned z.val k).2 else (D.unsigned z.val k).1) := by
    by_cases hk : k = sweepAxis (!b)
    · cases b <;> simp [hk,sweepAxis,sec.Dx,sec.Vy]
    have ht : 0 ≤ t := by
      by_contra! neg
      exact nn k hk (by simpa using sk (-1) (by simpa using neg))
    apply mul_nonneg ht
    split
    · exact (sec.first k).2.1
    · exact (sec.first k).1
  rw [← eq]
  have good := add_nonneg (col i u si) (col j v sj)
  cases b <;> exact good

/-- A single-axis request either uses its own signed contact or has two
off-axis contacts in the indicated angular order. -/
theorem sweep_axis_cases {s t : ℝ} (st : 0 < s*t) (b : Bool)
    (hit : D.cone E.H E.d z.val (if b then (0,t) else (t,0))) :
    D.side E.H E.d z.val (sweepAxis b) (-s) ∨
    ∃ i j : Fin 6, i < j ∧ i ≠ sweepAxis b ∧ j ≠ sweepAxis b ∧
      D.side E.H E.d z.val i ((if b then -s else s) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if b then -s else s) * Model.orient j) := by
  obtain ⟨i,j,u,v,ij,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have endpoint : s * Model.orient (sweepAxis b) = -s := by
    cases b <;> simp [sweepAxis,Model.orient]
  rcases sweep_axis_pair (D.sectors_at reg z) ij st b eq with
      ⟨ei,pi⟩ | ⟨ej,pj⟩ | ⟨ni,nj,pi,pj⟩
  · change i = sweepAxis b at ei
    left
    rw [← endpoint,← ei]
    exact si s pi
  · change j = sweepAxis b at ej
    left
    rw [← endpoint,← ej]
    exact sj s pj
  · exact .inr ⟨i,j,ij,ni,nj,si _ pi,sj _ pj⟩

variable {b rev : Bool} {x y r d : ℝ}
    (ax : NearAxis (D.unsigned z.val) b x y) (hit : D.sweepHit E z rev x y r d)
include ax hit

theorem sweep_red (nn : D.sweepNonneg E z (!rev)) : 0 ≤ r := by
  have good := D.sweep_nonneg h z inside reg hit nn
  cases rev
  · exact nonneg_of_mul_nonneg_left good ax.2.1
  · exact nonneg_of_mul_nonneg_left good ax.1

theorem sweep_blue (nn : D.sweepNonneg E z rev) : 0 ≤ d := by
  have good := D.sweep_nonneg h z inside reg hit nn
  cases rev
  · exact nonneg_of_mul_nonneg_left good ax.1
  · exact nonneg_of_mul_nonneg_left good ax.2.1

theorem sweep_vert (hz : r = 0) {s : ℝ} (sign : s = 1 ∨ s = -1) (hsd : 0 < s*d)
    (nn : D.sweepNonneg E z (!rev)) : D.side E.H E.d z.val (sweepAxis rev) (-s) := by
  have ht : 0 < s * (d * (if rev then y else x)) := by
    rw [← mul_assoc]
    exact mul_pos hsd (by split; exact ax.2.1; exact ax.1)
  have hit' : D.cone E.H E.d z.val
      (if rev then (0,d * (if rev then y else x)) else (d * (if rev then y else x),0)) := by
    cases rev <;> simpa [sweepHit,hz] using hit
  rcases D.sweep_axis_cases h z inside reg ht rev hit' with ok|⟨i,j,_,ni,nj,si,sj⟩
  · exact ok
  unfold sweepNonneg at nn
  rw [Bool.not_not] at nn
  exfalso
  rcases sign with rfl|rfl <;> cases rev
  · exact nn j nj (by simpa using sj)
  · exact nn i ni (by simpa using si)
  · exact nn i ni (by simpa using si)
  · exact nn j nj (by simpa using sj)

theorem sweep_horiz (hr : 0 < r) (hd : d = 0) :
    D.side E.H E.d z.val (sweepAxis (!rev)) (-1) ∨
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  have ht : 0 < (1:ℝ) * (r * (if rev then x else y)) :=
    mul_pos one_pos (mul_pos hr (by split; exact ax.1; exact ax.2.1))
  have hit' : D.cone E.H E.d z.val
      (if !rev then (0,r * (if rev then x else y)) else (r * (if rev then x else y),0)) := by
    cases rev <;> simpa [sweepHit,hd] using hit
  rcases D.sweep_axis_cases h z inside reg ht (!rev) hit' with ok|⟨i,j,ij,_,_,si,sj⟩
  · exact .inl ok
  right
  refine ⟨i,j,ij,?_,?_⟩
  · cases rev <;> exact si
  · cases rev <;> exact sj

theorem sweep_pos (hr : 0 < r) (hd : 0 < d) (ratio : if b = rev then r ≤ d else d ≤ r) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if b ∧ j ≠ 5 then -1 else 1) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬b ∧ i ≠ 0 then -1 else 1) * Model.orient j) := by
  have ax' : NearAxis (D.unsigned z.val) b
      ((if rev then r else d)*x) ((if rev then d else r)*y) := by
    apply sweep_ratio (D.sectors_at reg z) ax
    · split <;> assumption
    · split <;> assumption
    · cases b <;> cases rev <;> simpa using ratio
  exact D.axis_signs reg h z inside one_ne_zero ax' (by simpa only [sweepHit,one_mul] using hit)

theorem sweep_neg (hr : 0 < r) (hd : d < 0) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  obtain ⟨i,j,u,v,ij,eq,si,sj⟩ := D.sweep_pair h z inside hit
  let a : ℝ := if rev then 1 else -1
  let X : ℝ := (if rev then r else -d)*x
  let Y : ℝ := (if rev then -d else r)*y
  have ha : a ≠ 0 := by cases rev <;> simp [a]
  have hx : 0 < X := mul_pos (by split; exact hr; exact neg_pos.mpr hd) ax.1
  have hy : 0 < Y := mul_pos (by split; exact neg_pos.mpr hd; exact hr) ax.2.1
  have e : pairMix (Model.orient i • D.unsigned z.val i)
      (Model.orient j • D.unsigned z.val j) u v = (a*X,-a*Y) := by
    rw [eq]
    cases rev <;> simp [a,X,Y]
  obtain ⟨pi,pj⟩ := weighted_opposite_pair (D.sectors_at reg z) ij ha hx hy e
  exact ⟨i,j,ij,si _ pi,sj _ pj⟩

end
end Tame.Ray.Box.ConeTest
