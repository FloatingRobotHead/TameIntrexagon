module
public import Statement
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Ambient extension of relative Lipschitz displacements

One can prescribe a displacement on any subset of three-space. A relative
Lipschitz constant strictly less than one suffices to realize that displacement
by an ambient isotopy. Coordinatewise extension has no loss in the maximum
norm. The inverse family is jointly continuous by the contraction estimate.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
open scoped NNReal
noncomputable section

namespace AmbientIsotopic

theorem refl (S : Set R3) : AmbientIsotopic S S :=
  ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd,fun _ => rfl,image_id S⟩

theorem symm {S T : Set R3} (h : AmbientIsotopic S T) : AmbientIsotopic T S := by
  obtain ⟨H,c,d,z,o⟩ := h
  refine ⟨fun t => (H t).symm,d,c,fun x => (H 0).symm_apply_eq.mpr (z x).symm,?_⟩
  rw [← o,image_image]
  simp

/-- In a connected parameter space it suffices to give isotopies from
each parameter to all sufficiently nearby parameters. -/
theorem of_local {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (S : X → Set R3) (near : ∀ x, ∀ᶠ y in 𝓝 x, AmbientIsotopic (S x) (S y))
    (x y : X) : AmbientIsotopic (S x) (S y) := by
  let A := {z | AmbientIsotopic (S x) (S z)}
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr fun z hz =>
    (near z).mono fun w hw => AmbientIsotopic.trans hz hw
  have cp : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun z hz =>
    (near z).mono fun w hw h => hz (AmbientIsotopic.trans h hw.symm)
  have all := IsClopen.eq_univ (s := A) ⟨isOpen_compl_iff.mp cp,op⟩ ⟨x,refl _⟩
  exact show y ∈ A from all.symm ▸ mem_univ y

end AmbientIsotopic

namespace SmallMove

/-- Factor a prescribed displacement through the original location,
then extend it from the image to the whole space. -/
theorem extension {X : Type*} (f d : X → R3) (K : ℝ≥0)
    (lip : ∀ x y, ‖d x - d y‖ ≤ (K:ℝ) * ‖f x - f y‖) :
    ∃ u : R3 → R3, LipschitzWith K u ∧ ∀ x, u (f x) = d x := by
  classical
  let v := fun z : R3 => if h : z ∈ range f then d h.choose else 0
  have eq (x) : v (f x) = d x := by
    let h : f x ∈ range f := mem_range_self x
    unfold v
    rw [dif_pos h]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hh := lip h.choose x
    rw [h.choose_spec,sub_self,norm_zero,mul_zero] at hh
    exact hh.antisymm (norm_nonneg _)
  have le (x) (hx : x ∈ range f) (y) (hy : y ∈ range f) :
      dist (v x) (v y) ≤ K * dist x y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [eq,eq,dist_eq_norm,dist_eq_norm]
    exact lip a b
  have coords (x) (hx : x ∈ range f) (y) (hy : y ∈ range f) :
      dist (v x).1 (v y).1 ≤ K * dist x y ∧
      dist (v x).2.1 (v y).2.1 ≤ K * dist x y ∧
      dist (v x).2.2 (v y).2.2 ≤ K * dist x y := by
    have h := le x hx y hy
    rw [Prod.dist_eq,Prod.dist_eq (x := (v x).2),max_le_iff,max_le_iff] at h
    exact h
  have a : LipschitzOnWith K (fun x => (v x).1) (range f) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => (coords x hx y hy).1
  have b : LipschitzOnWith K (fun x => (v x).2.1) (range f) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => (coords x hx y hy).2.1
  have c : LipschitzOnWith K (fun x => (v x).2.2) (range f) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => (coords x hx y hy).2.2
  obtain ⟨p,hp,ep⟩ := a.extend_real
  obtain ⟨q,hq,eq'⟩ := b.extend_real
  obtain ⟨r,hr,er⟩ := c.extend_real
  refine ⟨fun z => (p z,q z,r z),by simpa only [max_self] using hp.prodMk (hq.prodMk hr),?_⟩
  intro x
  have m : f x ∈ range f := mem_range_self x
  exact (Prod.ext (ep m).symm (Prod.ext (eq' m).symm (er m).symm)).trans (eq x)

variable {K : ℝ≥0} {u : R3 → R3}

def solve (u : R3 → R3) (z : I × R3) (x : R3) := z.2 - z.1.val • u x

theorem contract (hu : LipschitzWith K u) (hk : K < 1) (z : I × R3) :
    ContractingWith K (solve u z) := by
  refine ⟨hk,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [solve,solve,dist_sub_left,dist_eq_norm,← smul_sub,norm_smul_of_nonneg z.1.property.1,
    dist_eq_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans (hu.norm_sub_le _ _)

def inverse (hu : LipschitzWith K u) (hk : K < 1) (z : I × R3) :=
  ContractingWith.fixedPoint _ (contract hu hk z)

theorem inverse_cont (hu : LipschitzWith K u) (hk : K < 1) : Continuous (inverse hu hk) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let x := inverse hu hk z
  have fixed : solve u z x = x := (contract hu hk z).fixedPoint_isFixedPt
  have c : Continuous (fun w : I × R3 => dist x (solve u w x) / (1 - (K:ℝ))) :=
    (continuous_const.dist (continuous_snd.sub
      (continuous_fst.subtype_val.smul continuous_const))).div_const _
  have lt : dist x (solve u z x) / (1-(K:ℝ)) < ε := by simpa [fixed] using hε
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds lt)] with w hw
  rw [dist_comm]
  exact ((contract hu hk w).dist_fixedPoint_le x).trans_lt hw

def move (hu : LipschitzWith K u) (hk : K < 1) (t : I) : R3 ≃ R3 where
  toFun x := x + t.val • u x
  invFun y := inverse hu hk (t,y)
  left_inv x := by
    apply Eq.symm
    apply (contract hu hk _).fixedPoint_unique
    exact add_sub_cancel_right _ _
  right_inv y := by
    have h : y - t.val • u (inverse hu hk (t,y)) = inverse hu hk (t,y) :=
      (contract hu hk (t,y)).fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp h).symm

theorem global (hu : LipschitzWith K u) (hk : K < 1) (S : Set R3) :
    AmbientIsotopic S ((fun x => x + u x) '' S) := by
  apply AmbientIsotopic.of_equiv (move hu hk)
  · exact continuous_snd.add (continuous_fst.subtype_val.smul (hu.continuous.comp continuous_snd))
  · exact inverse_cont hu hk
  · intro x
    change x + (0:ℝ) • u x = x
    simp
  · change (fun x => x + (1:ℝ) • u x) '' S = _
    simp

end SmallMove

/-- The displacement need only satisfy a Lipschitz estimate on the source
image. No regularity or injectivity of the parametrization is required. -/
theorem small_move {X : Type*} (f g : X → R3) (k : ℝ) (hk : 0 ≤ k) (lt : k < 1)
    (lip : ∀ x y, ‖(g x-f x)-(g y-f y)‖ ≤ k * ‖f x-f y‖) :
    AmbientIsotopic (range f) (range g) := by
  let K : ℝ≥0 := ⟨k,hk⟩
  obtain ⟨u,h,e⟩ := SmallMove.extension f (fun x => g x - f x) K lip
  have eq : (fun z => z + u z) ∘ f = g := by
    funext x
    rw [comp_apply,e,add_sub_cancel]
  have a := SmallMove.global h (show K < 1 from lt) (range f)
  rwa [← range_comp,eq] at a

end
end WeakSakuma
end
