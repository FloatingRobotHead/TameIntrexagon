module

public import AxisRequest

@[expose] public section

/-!
# A continuous sign choice on either color

A sign is required only on the projected records of the universal component.
This allows an arbitrary continuous extension across the rest of the station
interval. The exponential weights are chosen before the record and apply
unchanged to both the same-sign and the opposite-sign cases.
-/
namespace Tame.Ray.Box
open Displacement Split Set Filter Topology
noncomputable section
namespace ConeTest

theorem weighted_opposite_pair {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i j : Fin 6} (lt : i < j) {a x y u v : ℝ} (ha : a ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (eq : pairMix (Model.orient i • f i) (Model.orient j • f j) u v = (a*x,-a*y)) :
    0 < (a * Model.orient i) * u ∧ 0 < (-a * Model.orient j) * v := by
  have pos : 0 < det (f i) (f j) := sub_pos.mpr (sec.det i j lt)
  have e : pairMix (f i) (f j) (Model.orient i * u) (Model.orient j * v) = (a*x,-a*y) := by
    rw [← eq]
    apply Prod.ext <;> simp [pairMix] <;> ring
  obtain ⟨hu,hv⟩ := cramer_unique pos.ne' e
  have strict (k : Fin 6) : 0 < y * (f k).1 + x * (f k).2 := by
    obtain ⟨s,t,st⟩ := sec.first k
    rcases s.eq_or_lt with h|h
    · rw [← h,zero_add] at st
      exact add_pos_of_nonneg_of_pos (mul_nonneg hy.le s) (mul_pos hx st)
    exact add_pos_of_pos_of_nonneg (mul_pos hy h) (mul_nonneg hx.le t)
  have left : a * det (a*x,-a*y) (f j) = a^2 * (y * (f j).1 + x * (f j).2) := by
    unfold det
    ring
  have right : -a * det (f i) (a*x,-a*y) = a^2 * (y * (f i).1 + x * (f i).2) := by
    unfold det
    ring
  constructor
  · rw [mul_assoc, ← hu, ← mul_div_assoc, left]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (strict j)) pos
  · rw [mul_assoc, ← hv, ← mul_div_assoc, right]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (strict i)) pos

theorem field_pair {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i j : Fin 6} (lt : i < j) {a b x y u v : ℝ} (ha : a ≠ 0) (hb : b = a ∨ b = -a)
    {rev : Bool} (ax : NearAxis f rev x y)
    (eq : pairMix (Model.orient i • f i) (Model.orient j • f j) u v = (a*x,b*y)) :
    0 < ((if rev ∧ j ≠ 5 then -b else a) * Model.orient i) * u ∧
    0 < ((if ¬ rev ∧ i ≠ 0 then -a else b) * Model.orient j) * v := by
  rcases hb with rfl|rfl
  · exact axis_pair sec lt ha ax eq
  simpa only [neg_neg,ite_self] using weighted_opposite_pair sec lt ha ax.1 ax.2.1 eq

private theorem field_side {K : Knot} (D : ConeTest K) {P : Set Space}
    (E : PlaneEquation P) {z : TestPoint D.τ} {i : Fin 6} {s c : ℝ}
    (hc : Allowed (upAt (fun t => E.H (K.curve t) - E.d) (D.time z i))
      (downAt (fun t => E.H (K.curve t) - E.d) (D.time z i)) c)
    (pos : 0 < s * c) : D.side E.H E.d z i s := by
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · exact closure_mono (fun _ h => mul_pos hs h) (hc.1 hc')
  · exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) (hc.2 hc')

theorem field_signs {K : Knot} (D : ConeTest K) (reg : D.Regular)
    {p : D.B} {P : Set Space} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)
    {x y a b : ℝ} (ha : a ≠ 0) (hb : b = a ∨ b = -a)
    {rev : Bool} (ax : NearAxis (D.unsigned z.val) rev x y)
    (hit : D.cone E.H E.d z.val (a*x,b*y)) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev ∧ j ≠ 5 then -b else a) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬ rev ∧ i ≠ 0 then -a else b) * Model.orient j) := by
  obtain ⟨on,sp⟩ := h.1 z inside
  obtain ⟨r,s,ne,cover⟩ :=
    cone_two_active E.plane on sp modelToCyclic modelToCyclic_injective
  have ordered {p q : Vertex → Prop} (h : Covers p q r s) :
      ∃ i j : Vertex, i < j ∧ Covers p q i j := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨r,s,lt,h⟩
    · exact ⟨s,r,gt,fun k hk => (h k hk).symm⟩
  obtain ⟨i,j,lt,cov⟩ := ordered cover
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  obtain ⟨pi,pj⟩ := field_pair (D.sectors_at reg z) lt ha hb ax eq
  exact ⟨i,j,lt,D.field_side E (z := z.val) (i := i) (hc i) pi,
    D.field_side E (z := z.val) (i := j) (hc j) pj⟩

end ConeTest

namespace ScaleArray
open ConeTest
variable {K : Knot} {L : Set (Set Space)}

theorem mixed_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P)
    (mixed : Bool)
    (f : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ)
    (cf : Continuous f)
    (sign : ∀ (z : (A.test m n k).S)
      (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
      let a := f (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf mixed z)
      a = 1 ∨ a = -1) :
    ∃ z : (A.test m n k).S,
    ∃ inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)),
    ∃ (rev : Bool) (i j : Fin 6) (a : ℝ),
      a = f (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf mixed z) ∧
      (a = 1 ∨ a = -1) ∧ A.mark z rev < A.mark z (!rev) ∧
      let u := if mixed then 1 else a
      let v := if mixed then a else 1
      A.Signed E (if rev ∧ j ≠ 5 then -v else u) (if ¬ rev ∧ i ≠ 0 then -u else v) i j z := by
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have hs : 0 < D.σ := A.control.pos.2.1.trans_eq (A.control.common (cell m n k)).2.1.symm
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  let g : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ :=
    fun i => if i = mixed then f else fun _ => 1
  have cg : ∀ i, Continuous (g i) := by
    intro i
    unfold g
    split
    · exact cf
    exact continuous_const
  obtain ⟨N,reach⟩ := (D.axis_fields reg hs h).exists
  obtain ⟨z,inside,rev,lt,ax,hit⟩ := reach g cg
  let a := f (⟨D.base z,inside⟩,D.stationOf mixed z)
  let u := if mixed then 1 else a
  let v := if mixed then a else 1
  have ha : a = 1 ∨ a = -1 := sign z inside
  have hu : u ≠ 0 := by rcases ha with h|h <;> cases mixed <;> simp [u,h]
  have hv : v = u ∨ v = -u := by
    rcases ha with h|h <;> cases mixed <;> simp [u,v,h]
  have gu : g false (⟨D.base z,inside⟩,D.stationOf false z) = u := by
    cases mixed <;> rfl
  have gv : g true (⟨D.base z,inside⟩,D.stationOf true z) = v := by
    cases mixed <;> rfl
  rw [gu,gv] at hit
  obtain ⟨i,j,ij,si,sj⟩ := D.field_signs reg h z inside hu hv ax hit
  exact ⟨z,inside,rev,i,j,a,rfl,ha,lt,inside,ij,si,sj⟩

end ScaleArray
end
end Tame.Ray.Box
