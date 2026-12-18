module

public import PlaneInvSides
public import PlaneInner

@[expose] public section

/-!
# Moving the unbounded complementary domain

Conjugate the map for the bounded domain by inversion. The new threshold
is the reciprocal of the radius obtained on the inverted plane. The
origin is treated separately because inversion is totalized there.
-/
namespace Tame
open Set Topology PlaneInv
local notation "P" => (ℝ × ℝ)

private theorem inverted_open {V : Set P} (ov : IsOpen V) :
    IsOpen {x : P | x ≠ 0 ∧ inv x ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact Filter.inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hx.1)
    ((cont hx.1).preimage_mem_nhds (ov.mem_nhds hx.2))

private theorem outer_conjugacy {K V : Set P} {r : ℝ} (hr : 0 < r) (h0 : (0:P) ∉ K)
    (send : ∀ x ∉ K, x ∉ pathComponentIn Kᶜ 0 → inv x ∈ pathComponentIn (inv '' K)ᶜ 0)
    (back : ∀ x ∉ K, x ≠ 0 → inv x ∈ pathComponentIn (inv '' K)ᶜ 0 →
      x ∉ pathComponentIn Kᶜ 0) (kv : K ⊆ V)
    (h : P ≃ₜ P) (a : ℝ) (ha : 0 < a) (lt : a < r⁻¹) (fix : h 0 = 0)
    (outside : EqOn h id (pathComponentIn (inv '' K)ᶜ 0)ᶜ)
    (bound : ∀ x, a ≤ ‖h x‖ ↔ r⁻¹ ≤ ‖x‖)
    (push : ∀ x ∈ pathComponentIn (inv '' K)ᶜ 0,
      x ∉ {y : P | y ≠ 0 ∧ inv y ∈ V} → ‖h x‖ < r⁻¹) :
    ∃ (g : P ≃ₜ P) (d : ℝ), r < d ∧ (∀ x ∈ K, g x = x) ∧
      (∀ x ∈ pathComponentIn Kᶜ 0, g x = x) ∧ (∀ x, ‖g x‖ ≤ d ↔ ‖x‖ ≤ r) ∧
      ∀ x ∉ pathComponentIn Kᶜ 0, x ∉ V → r < ‖g x‖ := by
  let g := conjugate h fix
  have at_zero : g 0 = 0 := by simp [g,conjugate_apply,fix]
  have norm_pos {x : P} (hx : x ≠ 0) : 0 < ‖h (inv x)‖ :=
    norm_pos_iff.mpr (fun e => hx (inv_eq_zero.mp (h.injective (e.trans fix.symm))))
  have unchanged (x : P) (off : inv x ∉ pathComponentIn (inv '' K)ᶜ 0) : g x = x := by
    change inv (h (inv x)) = x
    rw [show h (inv x) = inv x from outside off,PlaneInv.inv_inv]
  refine ⟨g,a⁻¹,(lt_inv_comm₀ hr ha).mpr lt,?_,?_,?_,?_⟩
  · intro x hx
    exact unchanged x (fun b => pathComponentIn_subset b (mem_image_of_mem _ hx))
  · intro x hx
    by_cases e : x = 0
    · rwa [e]
    exact unchanged x (fun b => back x (pathComponentIn_subset hx) e b hx)
  · intro x
    by_cases e : x = 0
    · rw [e,at_zero,norm_zero]
      exact iff_of_true (inv_pos.mpr ha).le hr.le
    rw [show ‖g x‖ = ‖h (inv x)‖⁻¹ from PlaneInv.norm_inv _,
      inv_le_inv₀ (norm_pos e) ha,bound,PlaneInv.norm_inv,
      inv_le_inv₀ hr (norm_pos_iff.mpr e)]
  intro x hx xv
  have e : x ≠ 0 := fun eq => hx (eq.symm ▸ mem_pathComponentIn_self h0)
  have small := push (inv x) (send x (fun k => xv (kv k)) hx)
    (fun m => xv ((PlaneInv.inv_inv x) ▸ m.2))
  rw [show ‖g x‖ = ‖h (inv x)‖⁻¹ from PlaneInv.norm_inv _]
  exact (lt_inv_comm₀ hr (norm_pos e)).mpr small

theorem plane_outer {K V : Set P} (cp : IsCompact K) (cn : IsConnected K)
    (two : TwoSides K) (h0 : (0:P) ∉ K) (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0))
    (ov : IsOpen V) (kv : K ⊆ V) {R : ℝ} (hr : 0 < R) (large : ∀ x ∈ K, ‖x‖ < R) :
    ∃ (g : P ≃ₜ P) (d : ℝ), R < d ∧ (∀ x ∈ K, g x = x) ∧
      (∀ x ∈ pathComponentIn Kᶜ 0, g x = x) ∧ (∀ x, ‖g x‖ ≤ d ↔ ‖x‖ ≤ R) ∧
      ∀ x ∉ pathComponentIn Kᶜ 0, x ∉ V → R < ‖g x‖ := by
  obtain ⟨ik,ic,_,iz,ib,send⟩ := PlaneInv.invert cp cn two h0 bd
  have sub : inv '' K ⊆ {y : P | y ≠ 0 ∧ inv y ∈ V} := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨fun e => h0 ((inv_eq_zero.mp e) ▸ hx),(PlaneInv.inv_inv x).symm ▸ kv hx⟩
  have small : ∀ y ∈ inv '' K, R⁻¹ < ‖y‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [PlaneInv.norm_inv,inv_lt_inv₀ hr (norm_pos_iff.mpr (fun e => h0 (e ▸ hx)))]
    exact large x hx
  obtain ⟨h,a,ha,lt,fix,outside,bound,push⟩ :=
    plane_inner ik ic iz ib (inverted_open ov) sub (inv_pos.mpr hr) small
  exact outer_conjugacy hr h0 send (PlaneInv.invert_reverse cp h0 bd) kv h a ha lt
    fix outside bound push

end Tame
