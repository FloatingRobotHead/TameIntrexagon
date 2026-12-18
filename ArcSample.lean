module

public import SliceMarker

@[expose] public section

/-!
# A geometric test on the input curve

The five lifted parameters are e, a, f, b, p. The first and last are
fixed. The parameter f may be any point of a specified rear arc. The
test asks only for plane contacts, departure signs, and cyclic order.
-/
namespace Tame.Triangle
open Filter Topology Set
noncomputable section

def SignedFive (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  (∀ a, H (K.curve (p a)) = d) ∧ (∃ᶠ s in 𝓝 (p 4), d < H (K.curve s)) ∧
  ∃ (m : ℝ) (b : Bool), Inserted b m p ∧ d < H (K.curve m) ∧
    ((b = false ∧ ∃ᶠ s in 𝓝 (p 1), H (K.curve s) < d) ∨
      (∃ᶠ s in 𝓝 (p 3), d < H (K.curve s)))

structure ArcSample (K : Knot) (H L X : Space →ₗ[ℝ] ℝ) (d w g e p a b v t q r : ℝ) : Prop where
  lv : L (K.curve a - K.curve p) = v
  xv : X (K.curve a - K.curve p) = q*v
  lg : L (K.curve b - K.curve p) = t
  xg : X (K.curve b - K.curve p) = r*t
  signs : ∀ f ∈ uIcc w g, SignedFive K H d ![e,a,f,b,p]

variable {K : Knot} {H L X : Space →ₗ[ℝ] ℝ} {d w g e p a b v t q r : ℝ}

theorem ArcSample.trefoil (h : ArcSample K H L X d w g e p a b v t q r)
    {u y z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (ly : u * L (K.curve e - K.curve p) = y)
    (xy : u * X (K.curve e - K.curve p) = z)
    (cut : ∃ f ∈ uIcc w g,
      cutForm L X y z t r (K.curve f - K.curve p) = t*(z-r*y) ∧ L (K.curve f - K.curve p) < y)
    (hy : y < v) (hv : 0 < v) (ht : v < t)
    (slice : (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y))) : HasTrefoilHexagon K := by
  obtain ⟨f,hf,root,lt⟩ := cut
  obtain ⟨plane,positive,m,c,ord,above,signs⟩ := h.signs f hf
  let Y := u • K.curve e + (1-u) • K.curve p
  have diff : Y - K.curve p = u • (K.curve e - K.curve p) := by dsimp [Y]; module
  have center : cutForm L X y z t r (K.curve f) = cutForm L X y z t r (K.curve b) := by
    have eq : cutForm L X y z t r (K.curve b - K.curve p) = t*(z-r*y) := by
      rw [cutForm_apply,h.xg,h.lg]; ring
    rw [map_sub] at root eq
    linarith only [root,eq]
  refine slice_trefoil (K := K) (p := ![e,a,f,b,p]) ?_ ord plane above positive signs
  exact slice_geometry (Y := Y) (P := K.curve p) (E := K.curve e) (Q := K.curve a) (G := K.curve b) (F := K.curve f) above.ne' (plane 0) (plane 1) (plane 2) (plane 3)
    (plane 4) hu rfl (by rw [diff,map_smul,smul_eq_mul]; exact ly)
    (by rw [diff,map_smul,smul_eq_mul]; exact xy) h.lv h.xv h.lg h.xg center lt hy hv ht slice

end
end Tame.Triangle
