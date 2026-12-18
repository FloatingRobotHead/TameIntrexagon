module

public import AnnulusBlock
public import Mathlib.Order.Monotone.Union

@[expose] public section

/-!
# Simultaneous radial normalization

Splice increasing homeomorphisms of the real line at points where
they agree. Lifting the resulting change of radius along every ray
normalizes two nested annuli or resizes a disk inside a larger disk.
-/
namespace Tame.Cylinder
open Set Topology Metric Real
noncomputable section
local notation "P" => (ℝ × ℝ)

private theorem splice (f g : ℝ ≃o ℝ) (c : ℝ) (eq : f c = g c) :
    ∃ h : ℝ ≃o ℝ, (∀ t ≤ c, h t = f t) ∧ ∀ t ≥ c, h t = g t := by
  let h (t : ℝ) := if t ≤ c then f t else g t
  have l (t : ℝ) (ht : t ≤ c) : h t = f t := if_pos ht
  have r (t : ℝ) (ht : c ≤ t) : h t = g t := by
    rcases ht.eq_or_lt with rfl|lt
    · exact (l _ le_rfl).trans eq
    exact if_neg lt.not_ge
  have m : StrictMono h := by
    apply StrictMonoOn.Iic_union_Ici (a := c)
    · intro x hx y hy lt
      rw [l _ hx,l _ hy]
      exact f.strictMono lt
    intro x hx y hy lt
    rw [r _ hx,r _ hy]
    exact g.strictMono lt
  have s : Function.Surjective h := by
    intro y
    rcases le_total y (f c) with lo|hi
    · exact ⟨f.symm y,(l _ (f.symm_apply_le.mpr lo)).trans (f.apply_symm_apply y)⟩
    rw [eq] at hi
    exact ⟨g.symm y,(r _ (g.le_symm_apply.mpr hi)).trans (g.apply_symm_apply y)⟩
  exact ⟨m.orderIsoOfSurjective h s,l,r⟩

private theorem next_radius (f : ℝ ≃o ℝ) {c x y : ℝ} (cx : c < x) (cy : f c < y) :
    ∃ h : ℝ ≃o ℝ, (∀ t ≤ c, h t = f t) ∧ h x = y := by
  let k := (y - f c) / (x - c)
  have pos : 0 < k := div_pos (sub_pos.mpr cy) (sub_pos.mpr cx)
  let g := ((OrderIso.addRight (-c)).trans (OrderIso.mulRight₀ k pos)).trans
    (OrderIso.addRight (f c))
  have e (t) : g t = (t-c)*k + f c := rfl
  obtain ⟨h,l,r⟩ := splice f g c (by rw [e,sub_self,zero_mul,zero_add])
  exact ⟨h,l,by rw [r _ cx.le,e,mul_div_cancel₀ _ (sub_pos.mpr cx).ne',sub_add_cancel]⟩

private def along (f : ℝ ≃o ℝ) (x : P) : P := (f ‖x‖ / ‖x‖) • x

private theorem along_norm {f : ℝ ≃o ℝ} (e : f 0 = 0) (x : P) :
    ‖along f x‖ = f ‖x‖ := by
  by_cases z : x = 0
  · simp [along,z,e]
  have p : 0 ≤ f ‖x‖ := e ▸ f.monotone (norm_nonneg x)
  rw [along,norm_smul_of_nonneg (div_nonneg p (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr z)]

private theorem along_cont {f : ℝ ≃o ℝ} (e : f 0 = 0) : Continuous (along f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases z : x = 0
  · subst x
    rw [ContinuousAt,show along f 0 = 0 from smul_zero _,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [along_norm e,Function.comp_def,id_eq,norm_zero,e] using
      (f.continuous.comp (continuous_id : Continuous (id : P → P)).norm).tendsto 0
  exact ((f.continuous.comp continuous_id.norm).continuousAt.div continuous_id.norm.continuousAt
    (norm_ne_zero_iff.mpr z)).smul continuousAt_id

private theorem along_inverse {f : ℝ ≃o ℝ} (e : f 0 = 0) (x : P) :
    along f.symm (along f x) = x := by
  by_cases z : x = 0
  · simp [z,along]
  have p : 0 < f ‖x‖ := e ▸ f.strictMono (norm_pos_iff.mpr z)
  rw [along,along_norm e,f.symm_apply_apply,along,smul_smul,
    div_mul_div_cancel₀ p.ne',div_self (norm_ne_zero_iff.mpr z),one_smul]

private def radial_change {f : ℝ ≃o ℝ} (e : f 0 = 0) : P ≃ₜ P :=
  ⟨⟨along f,along f.symm,along_inverse e,along_inverse (f.symm_apply_eq.mpr e.symm)⟩,
    along_cont e,along_cont (f.symm_apply_eq.mpr e.symm)⟩

private theorem radial_image {f : ℝ ≃o ℝ} (e : f 0 = 0) {a b r : ℝ}
    (lo : f a = exp (-r)) (hi : f b = exp r) :
    radial_change e '' {x : P | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} = ann r := by
  ext y
  obtain ⟨x,rfl⟩ := (radial_change e).surjective y
  rw [(radial_change e).injective.mem_set_image]
  change (a ≤ ‖x‖ ∧ ‖x‖ ≤ b) ↔ exp (-r) ≤ ‖along f x‖ ∧ ‖along f x‖ ≤ exp r
  rw [along_norm e,←lo,←hi,f.le_iff_le,f.le_iff_le]

theorem four_radii {a b c d : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ f : P ≃ₜ P, f '' {x : P | a ≤ ‖x‖ ∧ ‖x‖ ≤ d} = ann 1 ∧
      f '' {x : P | b ≤ ‖x‖ ∧ ‖x‖ ≤ c} = ann (1/2) := by
  obtain ⟨f,l₁,e₁⟩ := next_radius (OrderIso.refl ℝ) ha (exp_pos (-1))
  obtain ⟨g,l₂,e₂⟩ := next_radius f ab
    (show f a < exp (-(1/2)) from by rw [e₁,exp_lt_exp]; norm_num)
  obtain ⟨h,l₃,e₃⟩ := next_radius g bc
    (show g b < exp (1/2) from by rw [e₂,exp_lt_exp]; norm_num)
  obtain ⟨k,l₄,e₄⟩ := next_radius h cd
    (show h c < exp 1 from by rw [e₃,exp_lt_exp]; norm_num)
  have z : k 0 = 0 := by
    rw [l₄ _ ((ha.trans ab).trans bc).le,l₃ _ (ha.trans ab).le,l₂ _ ha.le,l₁ _ le_rfl]
    rfl
  exact ⟨radial_change z,radial_image z (by rw [l₄ _ (ab.trans bc).le,l₃ _ ab.le,l₂ _ le_rfl,e₁])
    e₄, radial_image z (by rw [l₄ _ bc.le,l₃ _ le_rfl,e₂]) (by rw [l₄ _ le_rfl,e₃])⟩

theorem resize_ball_zero {r s R : ℝ} (hr : 0 < r) (hs : 0 < s) (rR : r < R) (sR : s < R) :
    ∃ f : P ≃ₜ P, (∀ x, R ≤ ‖x‖ → f x = x) ∧ f '' closedBall 0 r = closedBall 0 s ∧ f 0 = 0 := by
  obtain ⟨f,l₁,e₁⟩ := next_radius (OrderIso.refl ℝ) hr hs
  obtain ⟨g,l₂,e₂⟩ := next_radius f rR (show f r < R from e₁.symm ▸ sR)
  obtain ⟨h,l₃,r₃⟩ := splice g (OrderIso.refl ℝ) R e₂
  have z : h 0 = 0 := by rw [l₃ _ (hr.trans rR).le,l₂ _ hr.le,l₁ _ le_rfl]; rfl
  have eq : h r = s := by rw [l₃ _ rR.le,l₂ _ le_rfl,e₁]
  refine ⟨radial_change z,?_,?_,show (h ‖(0:P)‖ / ‖(0:P)‖) • (0:P) = 0 from smul_zero _⟩
  · intro x hx
    change (h ‖x‖ / ‖x‖) • x = x
    rw [show h ‖x‖ = ‖x‖ from r₃ _ hx,
      div_self (lt_of_lt_of_le (hr.trans rR) hx).ne',one_smul]
  ext y
  obtain ⟨x,rfl⟩ := (radial_change z).surjective y
  rw [(radial_change z).injective.mem_set_image,mem_closedBall,mem_closedBall,
    dist_zero_right,dist_zero_right]
  change ‖x‖ ≤ r ↔ ‖along h x‖ ≤ s
  rw [along_norm z,←eq,h.le_iff_le]

theorem resize_ball {r s R : ℝ} (hr : 0 < r) (hs : 0 < s) (rR : r < R) (sR : s < R) :
    ∃ f : P ≃ₜ P, (∀ x, R ≤ ‖x‖ → f x = x) ∧ f '' closedBall 0 r = closedBall 0 s := by
  obtain ⟨f,fix,im,_⟩ := resize_ball_zero hr hs rR sR
  exact ⟨f,fix,im⟩

end
end Tame.Cylinder
