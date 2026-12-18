module

public import PairSpace

@[expose] public section

/-!
# Monotone changes in each vertical line

For each fixed horizontal coordinate, adding a nondecreasing function to
the height gives an increasing homeomorphism of the line. The inverse
varies continuously with the line and the time of the change.
-/
namespace Tame.PairArc
open Set Filter Topology

theorem Motion.symm {S T : Set E} (h : Motion S T) : Motion T S := by
  obtain ⟨H,c,d,e,f⟩ := h
  refine ⟨fun t => (H t).symm,d,c,?_,?_⟩
  · intro x
    exact (H 0).injective (((H 0).apply_symm_apply x).trans (e x).symm)
  rw [← f,image_image,show (fun x => (H 1).symm (H 1 x)) = id from
    funext (H 1).symm_apply_apply,image_id]

theorem add_mono_motion (B : E → ℝ) (c : Continuous B)
    (m : ∀ z : ℂ, Monotone (fun x : ℝ => B (x,z))) (S : Set E) :
    Motion S ((fun p : E => (p.1 + B p, p.2)) '' S) := by
  let f (t : Time) (z : ℂ) (x : ℝ) := x + t.val * B (x,z)
  have inc (t : Time) (z : ℂ) : StrictMono (f t z) := by
    intro x y h
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (m z h.le) t.property.1)
  have sur (t : Time) (z : ℂ) (y : ℝ) : ∃ x, f t z x = y := by
    let a := y - t.val * B (0,z)
    apply intermediate_value_univ (min 0 a) (max 0 a) (show Continuous (f t z) by
      unfold f
      fun_prop)
    constructor
    · exact (add_le_add (min_le_right (0:ℝ) a)
        (mul_le_mul_of_nonneg_left (m z (min_le_left 0 a)) t.property.1)).trans_eq
          (sub_add_cancel _ _)
    · exact (sub_add_cancel y (t.val * B (0,z))).symm.trans_le
        (add_le_add (le_max_right (0:ℝ) a)
          (mul_le_mul_of_nonneg_left (m z (le_max_left 0 a)) t.property.1))
  choose g hg using sur
  have e (t : Time) (z : ℂ) (x : ℝ) : g t z (f t z x) = x :=
    (inc t z).injective (hg t z _)
  have cf (a : ℝ) : Continuous fun q : Time × E => f q.1 q.2.2 a := by
    unfold f
    fun_prop
  have cy : Continuous fun q : Time × E => q.2.1 := continuous_snd.fst
  have cg : Continuous fun q : Time × E => g q.1 q.2.2 q.2.1 := by
    refine continuous_iff_continuousAt.mpr fun q => tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      have h : f q.1 q.2.2 a < q.2.1 := (inc q.1 q.2.2 ha).trans_eq (hg _ _ _)
      filter_upwards [(cf a).continuousAt.eventually_lt cy.continuousAt h] with p hp
      exact (inc p.1 p.2.2).lt_iff_lt.mp (hp.trans_eq (hg _ _ _).symm)
    · intro a ha
      have h : q.2.1 < f q.1 q.2.2 a := (hg q.1 q.2.2 q.2.1).symm.trans_lt (inc _ _ ha)
      filter_upwards [cy.continuousAt.eventually_lt (cf a).continuousAt h] with p hp
      exact (inc p.1 p.2.2).lt_iff_lt.mp ((hg _ _ _).trans_lt hp)
  let F (t : Time) (p : E) : E := (f t p.2 p.1,p.2)
  let G (t : Time) (p : E) : E := (g t p.2 p.1,p.2)
  have cF : Continuous (fun q : Time × E => F q.1 q.2) := by unfold F f; fun_prop
  have cG : Continuous (fun q : Time × E => G q.1 q.2) := cg.prodMk continuous_snd.snd
  let H (t : Time) : E ≃ₜ E := {
    toFun := F t
    invFun := G t
    left_inv := fun p => Prod.ext (e t p.2 p.1) rfl
    right_inv := fun p => Prod.ext (hg t p.2 p.1) rfl
    continuous_toFun := cF.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cG.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cF,cG,?_,?_⟩
  · intro p
    change F 0 p = p
    simp [F,f]
  apply image_congr
  intro p _
  change F 1 p = _
  simp [F,f]

end Tame.PairArc
