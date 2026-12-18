module
public import EdgeView

/-!
# A conical neighborhood transverse to an arrangement edge

At the midpoint the active affine tests vanish on the whole edge.
The remaining tests have fixed strict signs nearby. Consequently membership
near the midpoint is determined by a cone in the quotient by the edge line.
-/

@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Filter Function
noncomputable section

/-- Project along a given nonzero direction by identifying the quotient with the plane. -/
theorem project_along {v : R3} (ne : v ≠ 0) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • v) ∧ Surjective q := by
  let W := Submodule.span ℝ ({v} : Set R3)
  have d : Module.finrank ℝ (R3 ⧸ W) = Module.finrank ℝ Plane := by
    have d₁ : Module.finrank ℝ W = 1 := finrank_span_singleton ne
    have d₂ : Module.finrank ℝ R3 = 3 := by norm_num [R3]
    have d₃ : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
    have d := W.finrank_quotient_add_finrank
    omega
  let e : (R3 ⧸ W) ≃ₗ[ℝ] Plane := LinearEquiv.ofFinrankEq _ _ d
  refine ⟨e.toLinearMap.comp W.mkQ,?_,e.surjective.comp W.mkQ_surjective⟩
  intro x
  change e (W.mkQ x) = 0 ↔ _
  rw [e.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  simp only [W,Submodule.mem_span_singleton,eq_comm]

variable {J : Type} [Fintype J] (A : Arrangement J)

/-- For comparable faces no test can have opposite strict signs at the two centers. -/
theorem active_mid {i w : A.V} (h : (Frontier.cone A.K i w).Nonempty)
    (k : J) (hk : (A.test k).eval (A.mid i w) = 0) : (A.test k).L (A.vec i w) = 0 := by
  obtain ⟨p,_,_,_,y,f⟩ := h
  have comp := y.property.2.2 i w
    (fun a => ((f i).mp a).1 rfl) (fun a => ((f w).mp a).2.1 rfl)
  rw [← A.center_label i,← A.center_label w] at comp
  have mix : (A.test k).eval (A.center i) + (A.test k).eval (A.center w) = 0 := by
    rw [mid,smul_add,PlaneTest.eval_mix _ _ _ (by norm_num)] at hk
    linarith
  have eq : (A.test k).eval (A.center w) = (A.test k).eval (A.center i) := by
    rcases comp with le|ge
    · obtain ⟨pos,neg⟩ := A.sub_iff.mp le
      rcases le_total 0 ((A.test k).eval (A.center i)) with b|b
      · linarith [pos k b]
      linarith [neg k b]
    obtain ⟨pos,neg⟩ := A.sub_iff.mp ge
    rcases le_total 0 ((A.test k).eval (A.center w)) with b|b
    · linarith [pos k b]
    linarith [neg k b]
  rw [vec,map_sub,sub_eq_zero]
  unfold PlaneTest.eval at eq
  linarith only [eq]

/-- For points near m a positive rescaling modulo the edge line preserves
all signs. Only the active tests require the actual factor. -/
theorem label_rescale {m x y : R3} (hx : A.label x ⊆ A.label m)
    (hy : A.label y ⊆ A.label m) {t : ℝ} (ht : 0 < t)
    (active : ∀ k, (A.test k).eval m = 0 → (A.test k).eval y = t * (A.test k).eval x) :
    A.label x ⊆ A.label y := by
  obtain ⟨xp,xn⟩ := A.sub_iff.mp hx
  obtain ⟨yp,yn⟩ := A.sub_iff.mp hy
  apply A.sub_iff.mpr
  constructor
  · intro k pos
    by_contra! neg
    exact neg.not_ge ((active k ((yn k neg.le).antisymm (xp k pos))).symm ▸
      mul_nonneg ht.le pos)
  intro k neg
  by_contra! pos
  exact pos.not_ge ((active k ((xn k neg).antisymm (yp k pos.le))).symm ▸
    mul_nonpos_of_nonneg_of_nonpos ht.le neg)

/-- The region is locally the inverse image of a plane cone under
projection along the edge direction. -/
theorem local_cone {i w : A.V} (ne : i ≠ w) (h : (Frontier.cone A.K i w).Nonempty) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) ∧
      Surjective q ∧ ∃ S : Set Plane,
      (∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S)) ∧
      ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S := by
  have nz : A.vec i w ≠ 0 := by
    intro e
    apply ne
    apply Subtype.ext
    rw [← A.center_label i,← A.center_label w,sub_eq_zero.mp e]
  obtain ⟨q,ker,sur⟩ := project_along nz
  let m := A.mid i w
  let S := {v : Plane | ∃ x ∈ A.region, A.label x ⊆ A.label m ∧
    ∃ t : ℝ, 0 < t ∧ v = t • q (x - m)}
  have scale (v : Plane) (r : ℝ) (hr : 0 < r) (hv : v ∈ S) : r • v ∈ S := by
    obtain ⟨x,hx,sub,t,ht,rfl⟩ := hv
    exact ⟨x,hx,sub,r*t,mul_pos hr ht,(mul_smul _ _ _).symm⟩
  refine ⟨q,ker,sur,S,fun v r hr => ⟨?_,scale v r hr⟩,?_⟩
  · intro hv
    simpa only [inv_smul_smul₀ hr.ne'] using scale _ _ (inv_pos.mpr hr) hv
  apply (A.labels_near m).mono
  intro z hz
  constructor
  · intro reg
    exact ⟨z,reg,hz,1,one_pos,(one_smul ℝ _).symm⟩
  rintro ⟨x,hx,sub,t,ht,eq⟩
  have diff : q ((z-m) - t • (x-m)) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact eq
  obtain ⟨s,es⟩ := (ker _).mp diff
  have incl : A.label x ⊆ A.label z := by
    apply A.label_rescale sub hz ht
    intro k hk
    have line := A.active_mid h k hk
    have ev := congrArg (A.test k).L es
    rw [map_sub,map_sub,map_smul,map_sub,map_smul,line,smul_zero,smul_eq_mul,
      sub_eq_zero,sub_eq_zero.mp hk] at ev
    exact ev
  exact A.saturated _ hx _ (A.sub_iff.mp incl).1 (A.sub_iff.mp incl).2

end
end WeakSakuma.Arrangement
end
