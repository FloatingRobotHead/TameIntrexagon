module

public import CylinderCoordinates
public import CylinderScale
public import CylinderNormalize
public import CylinderSlab

@[expose] public section

/-! Lifts through the horizontal integer quotient. The deck transformation
matrix accounts for the linear part. The rescaling handles the remainder. -/
namespace Tame.Cylinder
open Set Filter Topology
noncomputable section

theorem controlled_isotopy (F : Total ≃ₜ Total) {b : ℝ → ℝ} {B : ℝ}
    (cb : Continuous b) (nb : ∀ x, 0 ≤ b x)
    (h : Control F b B) (k : Control F.symm b B) (S : Set Space) :
    AmbientIsotopic S (realize F '' S) := by
  let G (t : Time) : Total ≃ₜ Total :=
    { toFun := shrink F b t
      invFun := shrink F.symm b t
      left_inv := shrink_comp nb t
      right_inv := shrink_comp (F := F.symm) nb t
      continuous_toFun := by
        have hh := (shrink_cont cb nb h).comp (show Continuous (fun x : Total => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh
      continuous_invFun := by
        have hh := (shrink_cont cb nb k).comp (show Continuous (fun x : Total => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh }
  have c : Continuous (fun p : Time × Space => (p.1,coord p.2)) :=
    continuous_fst.prodMk (coord.continuous.comp continuous_snd)
  refine ⟨fun t => realize (G t),?_,?_,?_,image_congr ?_⟩
  · change Continuous (fun p : Time × Space => coord.symm (shrink F b p.1 (coord p.2)))
    have hh := coord.symm.continuous.comp ((shrink_cont cb nb h).comp c)
    exact hh
  · change Continuous (fun p : Time × Space => coord.symm (shrink F.symm b p.1 (coord p.2)))
    have hh := coord.symm.continuous.comp ((shrink_cont cb nb k).comp c)
    exact hh
  · intro x
    change coord.symm (shrink F b 0 (coord x)) = x
    rw [shrink_zero,coord.symm_apply_apply]
  · intro x _
    change coord.symm (shrink F b 1 (coord x)) = coord.symm (F (coord x))
    rw [shrink_one]

theorem normalized_isotopy (F : Total ≃ₜ Total)
    (h : ∀ (x : Total) (a b : ℤ),
      F (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) = F x + (((a:ℝ),(b:ℝ)),0))
    {B : ℝ} (hb : ∀ x, |(F x).2 - x.2| ≤ B) (S : Set Space) :
    AmbientIsotopic S (realize F '' S) := by
  obtain ⟨f,cf,nf,hf⟩ := slab F h
  obtain ⟨g,cg,ng,hg⟩ := slab F.symm (inverse_deck F h)
  refine controlled_isotopy F (B := B) (cf.add cg) (fun t => add_nonneg (nf t) (ng t))
    ⟨hb,fun t ht x hx => (hf t ht x hx).trans (le_add_of_nonneg_right (ng t))⟩
    ⟨?_,fun t ht x hx => (hg t ht x hx).trans (le_add_of_nonneg_left (nf t))⟩ S
  intro x
  have hs := hb (F.symm x)
  rwa [F.apply_symm_apply,abs_sub_comm] at hs

theorem lift_preserves (H : Base ≃ₜ Base) {B : ℝ} (hb : ∀ z, |(H z).2 - z.2| ≤ B)
    (G : Total ≃ₜ Total) (lifted : ∀ x, cover (G x) = H (cover x)) :
    PreservesRound (realize G) := by
  have hc (x y : Total) : cover (G x) = cover (G y) ↔ cover x = cover y := by
    rw [lifted,lifted,H.injective.eq_iff]
  obtain ⟨A,ha,trans⟩ := normalize G hc
  have vert (x : Total) : |((G.trans A.toHomeomorph) x).2 - x.2| ≤ B := by
    have hv := hb (cover x)
    rw [← lifted] at hv
    change |(A (G x)).2 - x.2| ≤ B
    rw [ha]
    exact hv
  have hp : PreservesRound (realize (G.trans A.toHomeomorph)) :=
    (normalized_isotopy _ trans vert roundCircle).symm
  rw [realize_trans] at hp
  have ht := hp.comp (realize_linear A).symm
  have e : ((realize G).trans (realize A.toHomeomorph)).trans (realize A.toHomeomorph).symm =
      realize G := by ext; simp [Homeomorph.trans_apply]
  rwa [e] at ht

end
end Tame.Cylinder
