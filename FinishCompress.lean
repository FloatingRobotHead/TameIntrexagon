module

public import PlaneBounds
public import PlaneOuter

@[expose] public section

/-!
# A simultaneous change of the two boundaries

The inner map fixes the complement of the bounded component pointwise.
The outer map fixes the bounded component pointwise. By injectivity, each
preserves the side on which it acts. Thus the composite takes the original
annulus onto a larger one, while the inverse image of the original annulus
lies in the prescribed neighborhood of the separator.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem squeeze_both {K V : Set P} (cp : IsCompact K) (cn : IsConnected K)
    (two : TwoSides K) (h0 : (0:P) ∉ K) (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0))
    (ov : IsOpen V) (kv : K ⊆ V) {r R : ℝ} (hr : 0 < r)
    (small : ∀ x ∈ K, r < ‖x‖) (large : ∀ x ∈ K, ‖x‖ < R) :
    ∃ (f : P ≃ₜ P) (a d : ℝ), 0 < a ∧ a < r ∧ R < d ∧ (∀ x ∈ K, f x = x) ∧
      (∀ x, (a ≤ ‖f x‖ ∧ ‖f x‖ ≤ d) ↔ (r ≤ ‖x‖ ∧ ‖x‖ ≤ R)) ∧
      (∀ x, r ≤ ‖f x‖ → ‖f x‖ ≤ R → x ∈ V) := by
  obtain ⟨z,hz⟩ := cn.nonempty
  have lt := (small z hz).trans (large z hz)
  obtain ⟨lo,hi⟩ := side_bounds h0 bd hr lt small large
  obtain ⟨h,a,ha,ar,_,hf,hb,hp⟩ := plane_inner cp cn h0 bd ov kv hr small
  obtain ⟨g,d,Rd,gk,gf,gb,gp⟩ := plane_outer cp cn two h0 bd ov kv (hr.trans lt) large
  let U := pathComponentIn Kᶜ (0:P)
  have inside (x : P) (hx : x ∈ U) : h x ∈ U := by
    by_contra e
    have eq : h x = x := h.injective (hf e)
    exact e (eq.symm ▸ hx)
  have outside (x : P) (hx : x ∉ U) : g x ∉ U := by
    intro e
    have eq : g x = x := g.injective (gf _ e)
    exact hx (eq ▸ e)
  refine ⟨h.trans g,a,d,ha,ar,Rd,?_,?_,?_⟩
  · intro x hx
    have fix : h x = x := hf (fun p => pathComponentIn_subset p hx)
    rw [Homeomorph.trans_apply,fix,gk x hx]
  · intro x
    rw [Homeomorph.trans_apply]
    by_cases hx : x ∈ U
    · have hy := inside x hx
      rw [gf _ hy,hb x]
      exact and_congr Iff.rfl (iff_of_true ((hi _ hy).trans Rd).le (hi _ hx).le)
    rw [show h x = x from hf hx,gb x]
    exact and_congr (iff_of_true (ar.trans (lo _ (outside x hx))).le (lo _ hx).le) Iff.rfl
  intro x low high
  by_contra xv
  by_cases hx : x ∈ U
  · rw [Homeomorph.trans_apply,gf _ (inside x hx)] at low
    exact (hp x hx xv).not_ge low
  rw [Homeomorph.trans_apply,show h x = x from hf hx] at high
  exact (gp x hx xv).not_ge high

end Tame
