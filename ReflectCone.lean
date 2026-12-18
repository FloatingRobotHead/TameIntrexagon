module

public import ReflectSparse

@[expose] public section

/-!
# Limiting cone with individually prescribed signs

A positive or negative σ fixes a side at that position. Zero leaves the
observed height unchanged, in particular at the two hits. The argument
allows an inactive position to be assigned either sign.
-/
namespace Tame.Displacement
open Set Filter Topology
noncomputable section

theorem Allowed.reflected {up down : Prop} {a b s : ℝ}
    (ha : Allowed up down a) (choice : up ∨ down → Allowed up down s)
    (same : |b| = |a|) (free : s = 0 → b = a) (side : 0 ≤ s*b) :
    Allowed (up ∧ 0 ≤ s) (down ∧ s ≤ 0) b := by
  have active (nb : b ≠ 0) : up ∨ down := by
    have na : a ≠ 0 := fun e => nb (abs_eq_zero.mp (by rw [same,e,abs_zero]))
    rcases lt_or_gt_of_ne na with n | p
    · exact Or.inr (ha.2 n)
    exact Or.inl (ha.1 p)
  constructor
  · intro p
    have ns : 0 ≤ s := nonneg_of_mul_nonneg_left side p
    rcases ns.eq_or_lt with e | hs
    · exact ⟨ha.1 (free e.symm ▸ p),ns⟩
    exact ⟨(choice (active p.ne')).1 hs,ns⟩
  intro n
  have ns : s ≤ 0 := le_of_not_gt (fun p => side.not_gt (mul_neg_of_pos_of_neg p n))
  rcases ns.eq_or_lt with e | hs
  · exact ⟨ha.2 (free e ▸ n),ns⟩
  exact ⟨(choice (active n.ne)).2 hs,ns⟩

end
end Tame.Displacement

namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

def restrictedCone {P : Set Space} (A : PlaneEquation P) (x : TestPoint D.τ)
    (σ : Heights) (v : Displacement.Plane) : Prop :=
  let h := fun t => A.H (K.curve t) - A.d
  InCone (D.cols x) (fun k => upAt h (D.time x k) ∧ 0 ≤ σ k)
    (fun k => downAt h (D.time x k) ∧ σ k ≤ 0) v

theorem restrictedCone_forget {P : Set Space} {A : PlaneEquation P} {x : TestPoint D.τ}
    {σ : Heights} {v : Displacement.Plane} (c : D.restrictedCone A x σ v) :
    D.cone A.H A.d x v := c.mono (fun _ => And.left) (fun _ => And.left)

theorem restricted_limit {P : Set Space} (A : PlaneEquation P) {x : D.S}
    (r : D.Real x.val) (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P)
    {σ : Heights} (admit : ∀ k,
      let h := fun t => A.H (K.curve t) - A.d
      let s := D.time x.val k
      upAt h s ∨ downAt h s → Allowed (upAt h s) (downAt h s) (σ k))
    {u : ℕ → ℝ} {z : ℕ → TestPoint D.τ} {q : ℕ → Heights}
    {v : ℕ → Displacement.Plane} {w : Displacement.Plane}
    (pos : ∀ᶠ j in atTop, 0 < u j) (tz : Tendsto z atTop (𝓝 x.val))
    (tv : Tendsto v atTop (𝓝 w))
    (corr : ∀ᶠ j in atTop, ∀ k,
      let a := A.H (K.curve (D.time (z j) k)) - A.d
      |q j k| = |a| ∧ (σ k = 0 → q j k = a) ∧ 0 ≤ σ k * q j k)
    (eq : ∀ᶠ j in atTop, mix (D.cols (z j)) (fun k => q j k / u j) = v j) :
    D.restrictedCone A x.val σ w := by
  let h := fun t => A.H (K.curve t) - A.d
  refine inCone_of_scaled_records (l := atTop (α := ℕ))
    (r := fun j => D.cols (z j)) (h := q) (δ := u)
    (fun k => (D.cols_cont_at r k).tendsto.comp tz) tv ?_ (D.cols_independent r) ?_ pos eq
  · obtain ⟨i,j,ne,cov⟩ := cone_two_active A.plane on sp modelToCyclic modelToCyclic_injective
    exact ⟨i,j,ne,fun k a => cov k (a.imp And.left And.left)⟩
  rw [eventually_all]
  intro k
  filter_upwards [corr, (((D.time_cont k).tendsto x.val).comp tz).eventually
    (eventually_allowed_at h (D.time x.val k))] with j corrected allowed
  obtain ⟨same,free,side⟩ := corrected k
  exact allowed.reflected (admit k) same free side

end
end Tame.Ray.Box.ConeTest
