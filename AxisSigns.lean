module

public import PicEqAxis
public import ForcedSigns

@[expose] public section

/-!
# The signs of a pair producing a request close to an axis

Travel along the sector order from the nearer hit. The request lies
strictly between the first ray and all later rays. Cramer's rule gives
the sign of the first coefficient. The second has the same sign only
when the first ray is the axis itself.
-/
namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

theorem axis_pair {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i j : Fin 6} (lt : i < j) {a x y u v : ℝ} (ha : a ≠ 0)
    {rev : Bool} (ax : NearAxis f rev x y)
    (eq : pairMix (Model.orient i • f i) (Model.orient j • f j) u v = (a*x,a*y)) :
    0 < ((if rev ∧ j ≠ 5 then -a else a) * Model.orient i) * u ∧
    0 < ((if ¬ rev ∧ i ≠ 0 then -a else a) * Model.orient j) * v := by
  have pos : 0 < det (f i) (f j) := sub_pos.mpr (sec.det i j lt)
  have e : pairMix (f i) (f j) (Model.orient i * u) (Model.orient j * v) = (a*x,a*y) := by
    rw [← eq]
    apply Prod.ext <;> simp [pairMix] <;> ring
  obtain ⟨hu,hv⟩ := cramer_unique pos.ne' e
  have first : det (a*x,a*y) (f j) = a * det (x,y) (f j) := by unfold det; ring
  have second : det (f i) (a*x,a*y) = a * det (f i) (x,y) := by unfold det; ring
  have flip (w z : Plane) : det w z = -det z w := by unfold det; ring
  have posA := sq_pos_of_ne_zero ha
  rw [mul_assoc, ← hu, ← mul_div_assoc, first,mul_assoc _ (Model.orient j),
    ← hv, ← mul_div_assoc, second]
  obtain ⟨hx,hy,axis⟩ := ax
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte,false_and, not_false_eq_true,true_and] at axis ⊢
    have gj := axis j (show 0 < j by omega)
    constructor
    · rw [← mul_assoc,← pow_two]
      exact div_pos (mul_pos posA gj) pos
    by_cases iz : i = 0
    · rw [if_neg (not_not.mpr iz),← mul_assoc,← pow_two]
      have gf : 0 < det (f i) (x,y) := by
        simp only [det,iz,sec.Vy,zero_mul,sub_zero]
        exact mul_pos sec.Vx hy
      exact div_pos (mul_pos posA gf) pos
    rw [if_pos iz,flip (f i) (x,y),mul_neg,neg_mul_neg,← mul_assoc,← pow_two]
    exact div_pos (mul_pos posA (axis i (show 0 < i by omega))) pos
  · simp only [↓reduceIte,true_and,not_true_eq_false,false_and] at axis ⊢
    have gi := axis i (show i < 5 by omega)
    constructor
    · by_cases je : j = 5
      · rw [if_neg (not_not.mpr je),← mul_assoc,← pow_two]
        have gf : 0 < det (x,y) (f j) := by
          simp only [det,je,sec.Dx,mul_zero,sub_zero]
          exact mul_pos hx sec.Dy
        exact div_pos (mul_pos posA gf) pos
      rw [if_pos je,flip (x,y) (f j),mul_neg,neg_mul_neg,← mul_assoc,← pow_two]
      exact div_pos (mul_pos posA (axis j (show j < 5 by omega))) pos
    rw [← mul_assoc,← pow_two]
    exact div_pos (mul_pos posA gi) pos

private theorem axis_side {K : Knot} (D : ConeTest K) {P : Set Space}
    (E : PlaneEquation P) {z : TestPoint D.τ} {i : Fin 6} {s c : ℝ}
    (hc : Allowed (upAt (fun t => E.H (K.curve t) - E.d) (D.time z i))
      (downAt (fun t => E.H (K.curve t) - E.d) (D.time z i)) c)
    (pos : 0 < s * c) : D.side E.H E.d z i s := by
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · exact closure_mono (fun _ h => mul_pos hs h) (hc.1 hc')
  · exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) (hc.2 hc')

theorem axis_signs {K : Knot} (D : ConeTest K) (reg : D.Regular)
    {b : D.B} {P : Set Space} {E : PlaneEquation P} (h : D.Universal b P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent b) {x y a : ℝ} (ha : a ≠ 0)
    {rev : Bool} (ax : NearAxis (D.unsigned z.val) rev x y)
    (hit : D.cone E.H E.d z.val (a*x,a*y)) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev ∧ j ≠ 5 then -a else a) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬ rev ∧ i ≠ 0 then -a else a) * Model.orient j) := by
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
  obtain ⟨pi,pj⟩ := axis_pair (D.sectors_at reg z) lt ha ax eq
  exact ⟨i,j,lt,D.axis_side E (z := z.val) (i := i) (hc i) pi,
    D.axis_side E (z := z.val) (i := j) (hc j) pj⟩

end
end Tame.Ray.Box.ConeTest
