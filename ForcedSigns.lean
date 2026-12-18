module

public import JointData
public import PairSigns

@[expose] public section

/-!
# Opposite displacements force two active contacts

Testing the two stations with the constant pair (a, -a) excludes every
single column. In increasing angular order the signs of the two coefficients
are determined, including the reorientation of the physical columns.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

/-- Arbitrarily close to the contact the oriented height is positive. -/
def side (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (z : TestPoint D.τ) (i : Fin 6) (s : ℝ) : Prop :=
  upAt (fun t => s * (H (K.curve t) - d)) (D.time z i)

def Opposite (b : D.B) {P : Set Space} (A : PlaneEquation P) : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∃ z : D.S, D.base z ∈ connectedComponent b ∧
    ∃ i j : Fin 6, i < j ∧
      D.side A.H A.d z.val i (a * Model.orient i) ∧
      D.side A.H A.d z.val j (-a * Model.orient j) ∧
      K.curve (D.time z.val i) ∈ K.activeImage P ∧
      K.curve (D.time z.val j) ∈ K.activeImage P

private theorem ordered_cover {p q : Vertex → Prop} (h : TwoActive p q) :
    ∃ i j : Vertex, i < j ∧ Covers p q i j := by
  obtain ⟨i,j,ne,cover⟩ := h
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨i,j,lt,cover⟩
  · exact ⟨j,i,gt,fun k hk => (cover k hk).symm⟩

private theorem allowed_side {P : Set Space} (A : PlaneEquation P) {z : TestPoint D.τ}
    {i : Fin 6} (on : K.curve (D.time z i) ∈ P) {s c : ℝ}
    (hc : Allowed (upAt (fun t => A.H (K.curve t) - A.d) (D.time z i))
      (downAt (fun t => A.H (K.curve t) - A.d) (D.time z i)) c)
    (pos : 0 < s * c) :
    D.side A.H A.d z i s ∧ K.curve (D.time z i) ∈ K.activeImage P := by
  have zero : P = {y | A.H y - A.d = 0} := by simp only [A.plane, sub_eq_zero]
  have hz : A.H (K.curve (D.time z i)) - A.d = 0 := by
    simpa only [zero, mem_setOf_eq] using on
  have active : K.curve (D.time z i) ∈ K.activeImage P := by
    rw [zero, K.curve_mem_activeImage_zero_iff (h := fun y => A.H y - A.d) hz]
    rcases mul_pos_iff.mp pos with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl (hc.1 h)
    · exact Or.inr (hc.2 h)
  refine ⟨?_,active⟩
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · have up := hc.1 hc'
    exact closure_mono (fun _ h => mul_pos hs h) up
  · have down := hc.2 hc'
    exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) down

theorem opposite_of_universal (reg : D.Regular) {b : D.B} {P : Set Space}
    {A : PlaneEquation P} (h : D.Universal b P A) : D.Opposite b A := by
  intro a ha
  obtain ⟨z,hz,hit⟩ := h.2 (fun i _ => if i then -a else a) (fun _ => continuous_const)
  obtain ⟨on,sp⟩ := h.1 z hz
  obtain ⟨i,j,lt,cov⟩ := ordered_cover
    (cone_two_active A.plane on sp modelToCyclic modelToCyclic_injective)
  change D.cone A.H A.d z.val (a,-a) at hit
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  obtain ⟨pi,pj⟩ := pair_signs (reg.real _ z.property).fit.sectors lt ha eq
  obtain ⟨si,ai⟩ := D.allowed_side A (z := z.val) (i := i) (on _) (hc i) pi
  obtain ⟨sj,aj⟩ := D.allowed_side A (z := z.val) (i := j) (on _) (hc j) pj
  exact ⟨z,hz,i,j,lt,si,sj,ai,aj⟩

end
end Tame.Ray.Box.ConeTest
