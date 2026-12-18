module

public import RayEscapes
public import Winding

@[expose] public section

/-! A tube chart need only match the core as a set. Lift the longitudinal
coordinate of the original parametrization. Its period is +1 or -1.
Reversing a loop also reverses its exterior filling parameter. -/
namespace Tame.Ray.Box
open Set Function Topology WeakSakuma
noncomputable section

private theorem real_circle_lift (g : ℝ → T) (c : Continuous g) :
    ∃ a : ℝ → ℝ, Continuous a ∧ ∀ t, modOne (a t) = g t := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (g 0)
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let H : C(I × ℝ, AddCircle (1:ℝ)) :=
    ⟨fun p => g (p.1.val * p.2),c.comp (continuous_fst.subtype_val.mul continuous_snd)⟩
  let A : C(ℝ,ℝ) := ⟨fun _ => x,continuous_const⟩
  have e : ∀ t, H (0,t) = (A t : AddCircle (1:ℝ)) := by
    intro t
    change g ((0 : I).val * t) = _
    rw [show (0:I).val = (0:ℝ) from rfl,zero_mul]
    exact hx.symm
  let L := cov.liftHomotopy H A e
  refine ⟨fun t => L (1,t),L.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro t
  have eq : modOne (L (1,t)) = g ((1:I).val * t) :=
    congrFun (cov.liftHomotopy_lifts H A e) (1,t)
  simpa using eq

/-- The integer increment is a unit. If it were zero, the difference
between opposite parameter values would change sign on a half period. -/
theorem primitive_longitude (g : ℝ → T) (c : Continuous g) (per : Periodic g 1)
    (sep : ∀ x y, x < y → y < x + 1 → g x ≠ g y) :
    ∃ (a : ℝ → ℝ) (d : ℤ), (d = 1 ∨ d = -1) ∧ Continuous a ∧
      (∀ t, modOne (a t) = g t) ∧ ∀ x (n : ℤ), a (x+n) = a x + ↑(d*n) := by
  obtain ⟨a,ca,lift⟩ := real_circle_lift g c
  obtain ⟨d,hd⟩ := circle_lift_integer (a := fun t => a t.val)
    ((lift 1).trans ((show g 1 = g 0 by simpa using per 0).trans (lift 0).symm))
  change a 1 = a 0 + ↑d at hd
  have step (x : ℝ) : a (x+1) = a x + ↑d := by
    have fixed := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp
      (g := fun t => a (t+1) - a t) ((ca.comp (continuous_id.add continuous_const)).sub ca)
      (fun s t => by
        rw [AddCircle.coe_sub,AddCircle.coe_sub]
        change modOne (a (s+1)) - modOne (a s) = modOne (a (t+1)) - modOne (a t)
        rw [lift,lift,lift,lift,per s,per t,sub_self,sub_self]) x 0
    simp only [zero_add,hd] at fixed
    linarith
  have nonzero : d ≠ 0 := by
    intro dz
    have same : a 1 = a 0 := by simpa [dz] using hd
    let b (x : ℝ) := a (x+1/2) - a x
    have cb : Continuous b := (ca.comp (continuous_id.add continuous_const)).sub ca
    have neg : b (1/2) = -b 0 := by
      unfold b
      rw [show (1:ℝ)/2+1/2=1 by norm_num,same,zero_add]
      ring
    have hit : (0:ℝ) ∈ b '' Icc 0 (1/2) := by
      rcases le_total (b 0) 0 with h|h
      · exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) cb.continuousOn
          ⟨h,by linarith⟩
      · exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2) cb.continuousOn
          ⟨by linarith,h⟩
    obtain ⟨t,_,ht⟩ := hit
    apply sep t (t+1/2) (by linarith) (by linarith)
    rw [← lift,← lift,sub_eq_zero.mp ht]
  have bound (k : ℤ) (nz : k ≠ 0) (hit : a 0 + (k:ℝ) ∈ a '' Icc 0 1) : d = k := by
    obtain ⟨x,⟨lo,hi⟩,eq⟩ := hit
    rcases lo.eq_or_lt with z|h
    · subst x
      exact (nz (Int.cast_eq_zero.mp (by linarith : (k:ℝ) = 0))).elim
    rcases hi.eq_or_lt with one|lt
    · subst x
      exact Int.cast_injective (by linarith : (d:ℝ) = k)
    exfalso
    apply sep 0 x h (by simpa using lt)
    rw [← lift,← lift,eq,modOne_add,modOne_integer,add_zero]
  have unit : d = 1 ∨ d = -1 := by
    rcases lt_or_gt_of_ne nonzero with h|h
    · have dn : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      exact Or.inr (bound (-1) (by decide)
        (intermediate_value_Icc' zero_le_one ca.continuousOn
          ⟨by push_cast; linarith,by push_cast; linarith⟩))
    · have dp : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      exact Or.inl (bound 1 (by decide)
        (intermediate_value_Icc zero_le_one ca.continuousOn
          ⟨by push_cast; linarith,by push_cast; linarith⟩))
  refine ⟨a,d,unit,ca,lift,?_⟩
  have periodic : Periodic (fun t => a t - d*t) 1 := by
    intro t
    dsimp only
    rw [step]
    ring
  intro x n
  have eq := periodic.int_mul n x
  simp only [mul_one] at eq
  rw [Int.cast_mul]
  linarith

theorem reverse_escape {K : Knot} {ρ : ℝ} {n : ℤ} (h : RayEscape K ρ n) :
    RayEscape K ρ (-n) := by
  obtain ⟨a,A,B,ca,ea,cA,cB,sA,sB,near,away,base,join,finish⟩ := h
  let r := unitInterval.symm
  have cr : Continuous r := unitInterval.continuous_symm
  let R : Time × Time → Time × Time := fun p => (r p.1,p.2)
  have cR : Continuous R := (cr.comp continuous_fst).prodMk continuous_snd
  refine ⟨a ∘ r,A ∘ R,B ∘ R,ca.comp cr,?_,cA.comp cR,cB.comp cR,?_,?_,
    fun p => near _,fun p => away _,fun x => base _,fun x => join _,fun x => finish _⟩
  · simp [r,ea]
  · intro t
    simpa [R,r] using (sA t).symm
  · intro t
    simpa [R,r] using (sB t).symm

end
end Tame.Ray.Box
