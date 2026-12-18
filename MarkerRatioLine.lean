module

public import MarkerRatioLift

@[expose] public section

/-! Quantitative version of the line perturbation in PlanarPentagon.
The bound is strict before the perturbation. It remains valid when the
perturbed configuration is returned to the original coordinates. -/
namespace Tame.Triangle
open Set Filter Topology Realization Ray.Box.Rear
noncomputable section

def NarrowAt (P : Fin 5 → Space) (M : Space) (B : ℝ) : Prop :=
  Narrow (P 0) (P 1) (P 2) (P 3) (P 4) B ∧ Submodule.span ℝ {M-P 0,P 2-P 0,P 3-P 0} = ⊤

variable {B : ℝ}

theorem NarrowAt.open_in_plane {P : Fin 5 → Space} {M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : NarrowAt P M B) (off : H M ≠ d) :
    ∀ᶠ Q in 𝓝 P, (∀ i, H (Q i)=d) → NarrowAt Q M B := by
  obtain ⟨mk,sp⟩ := h
  let pts := fun Q : Fin 5 → Space => (Q 0,Q 1,Q 2,Q 3,Q 4)
  have cp : Continuous pts := by unfold pts; fun_prop
  filter_upwards [(cp.tendsto P).eventually (mk.open_in_plane sp off)] with Q good plane
  exact (good (plane 0) (plane 1) (plane 2) (plane 3) (plane 4)).symm

theorem NarrowAt.undo {P : Fin 5 → Space} {M : Space} {H X : Space →ₗ[ℝ] ℝ}
    {d a r : ℝ} {n : Space}
    (h : NarrowAt (fun i => scale X a n r⁻¹ (P i)) M B)
    (plane : ∀ i, H (P i) = d) (off : H M ≠ d) (hn : H n = 0)
    (xn : X n = 1) (pr : r ≠ 0) : NarrowAt P M B := by
  obtain ⟨mk,sp⟩ := h
  refine ⟨?_,span_undo_full hn (plane 0) (plane 2) (plane 3) off sp (inv_ne_zero pr) xn⟩
  simpa only [scale_cancel X a n xn (mul_inv_cancel₀ pr)] using mk.affine (scale X a n r)

/-- The first two indices i and j may be anywhere in the five-tuple.
Only the remaining indices need access to nonzero displacements. -/
theorem narrow_from_line {K : Knot} {t : Fin 5 → ℝ} {H X L : Space →ₗ[ℝ] ℝ}
    {d a : ℝ} {M n : Space} {i j k : Fin 5}
    (pen : Narrow (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 2)) (K.curve (t 3)) (K.curve (t 4)) B)
    (plane : ∀ b, H (K.curve (t b)) = d) (line : ∀ b, X (K.curve (t b)) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1)
    (ne : L (K.curve (t 2)-K.curve (t 0)) ≠ 0)
    (pair : L (K.curve (t i)) ≠ L (K.curve (t j)))
    (two : ∀ b, b ≠ k → b ≠ i → b ≠ j →
      (∀ᶠ s in 𝓝 (t b), H (K.curve s)=d) ∧
      (∃ᶠ s in 𝓝 (t b), X (K.curve s)<a) ∧ (∃ᶠ s in 𝓝 (t b), a<X (K.curve s)))
    (side : ∃ᶠ s in 𝓝 (t k), H (K.curve s)=d ∧ X (K.curve s) ≠ a)
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 t) :
    ∃ v ∈ U, v i = t i ∧ v j = t j ∧ (∀ b, H (K.curve (v b))=d) ∧
      NarrowAt (K.curve ∘ v) M B := by
  obtain ⟨mk,bound⟩ := pen
  obtain ⟨h,c,hi,hj,eq2,eq3,lift⟩ := lift_narrow (K.curve ∘ t) mk bound L n (i := i) (j := j) pair
  let Q := fun b => K.curve (t b) + h b • n
  have strict : NarrowAt Q M B := ⟨lift,lateral_span (P := K.curve ∘ t) (h := h)
    (X := X) (L := L) plane line off hn xn ne eq2 eq3⟩
  let V := {P : Fin 5 → Space | (∀ b, H (P b)=d) → NarrowAt P M B}
  have hv : V ∈ 𝓝 Q := strict.open_in_plane off
  obtain ⟨r,v,pr,vu,pv,kept,res⟩ :=
    lateral_choice K t h k X a n {p | H p=d} plane line
      (fun b bk hb => two b bk (fun e => hb (e ▸ hi)) (fun e => hb (e ▸ hj)))
      (fun _ => side) U V hu hv
  have orig (b) : H (K.curve (v b)) = d := pv b
  have scaled (b) : H (scale X a n r⁻¹ (K.curve (v b))) = d := by
    change H (K.curve (v b) + _ • n) = d
    simp [hn,orig]
  exact ⟨v,vu,kept i hi,kept j hj,orig,NarrowAt.undo (P := K.curve ∘ v)
    (X := X) (a := a) (res scaled) orig off hn xn pr⟩

/-- Supply the two-sided and one-sided access conditions from straddling
and the absence of a piece of the knot on this particular line. -/
theorem narrow_from_straddling {K : Knot} {t : Fin 5 → ℝ} {H X L : Space →ₗ[ℝ] ℝ}
    {d a : ℝ} {M n O : Space} {i j k : Fin 5}
    (pen : Narrow (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 2)) (K.curve (t 3)) (K.curve (t 4)) B)
    (plane : ∀ b, H (K.curve (t b)) = d) (line : ∀ b, X (K.curve (t b)) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1)
    (ne : L (K.curve (t 2)-K.curve (t 0)) ≠ 0)
    (pair : L (K.curve (t i)) ≠ L (K.curve (t j)))
    (xo : X O = a)
    (str : ∀ b, b ≠ k → b ≠ i → b ≠ j → Straddles K {p | H p=d} O (t b))
    (touch : t k ∈ closure (interior (K.curve ⁻¹' {p | H p=d})))
    (no : ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ¬ MapsTo K.curve U ({p | H p=d} ∩ {p | X p=a}))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 t) :
    ∃ v ∈ U, v i = t i ∧ v j = t j ∧ (∀ b, H (K.curve (v b))=d) ∧
      NarrowAt (K.curve ∘ v) M B := by
  have some : ∃ p ∈ {p | H p=d}, X p ≠ a :=
    ⟨K.curve (t 0)+n,by simp [hn,plane],by simp [xn,line]⟩
  exact narrow_from_line (k := k) pen plane line off hn xn ne pair
    (fun b bk bi bj => straddle_access xo (line b) some (str b bk bi bj))
    (lateral_access touch no) U hu

end
end Tame.Triangle
