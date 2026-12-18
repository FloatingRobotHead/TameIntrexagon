module
public import MarkedExterior

/-!
# Affine formulas for a prescribed slope on the square rim

Scale the rim by one half to put it on the inner boundary of the twisted
annulus. There the transverse clipping is trivial and the original circle
parameter is recovered exactly.
-/

@[expose] public section
namespace WeakSakuma
open Set PLStrip Radial

private theorem half_rim_norm (s : T) : ‖(1/2:ℝ) • rim s‖ = 1/2 := by
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), rim_norm, mul_one]

private theorem half_rim_form {f : Plane → ℝ} (h : FiniteAffine band f) :
    FiniteAffine (range rim) (fun x => f ((1/2:ℝ) • x)) := by
  obtain ⟨ι,fin,c,a,b,p⟩ := h
  refine ⟨ι,fin,c,fun i => a i * (1/2),fun i => b i * (1/2),?_⟩
  rintro _ ⟨s,rfl⟩
  have hs : (1/2:ℝ) • rim s ∈ band := by
    rw [band,mem_setOf,half_rim_norm]
    norm_num
  obtain ⟨i,e⟩ := p _ hs
  refine ⟨i,e.trans ?_⟩
  change c i + a i * (1/2 * (rim s).1) + b i * (1/2 * (rim s).2) = _
  rw [mul_assoc, mul_assoc]

theorem rim_slope {F : Domain → R3} (pl : ChartFormulas F) (m : ℤ) :
    ∃ g : Plane → R3, Formulas (range rim) g ∧ ∀ s, g (rim s) = slope F m s := by
  obtain ⟨t,form,ok⟩ := PLStrip.branch
  let P : Param := ⟨t,form,ok⟩
  have h := P.formulas m pl
  refine ⟨fun x => F (P.pt m ((1/2:ℝ) • x)),
    ⟨half_rim_form h.1,half_rim_form h.2.1,half_rim_form h.2.2⟩,?_⟩
  intro s
  obtain ⟨pt,dir⟩ := P.inner m (half_rim_norm s)
  rw [smul_smul, show (2:ℝ) * (1/2) = 1 by norm_num, one_smul] at dir
  simp only [pt,rim_inj dir,slope]

end WeakSakuma
end
