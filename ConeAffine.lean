module
public import Statement

/-!
# Extending finite affine formulas over a square

Coning a scalar formula from the rim replaces its constant term by
that constant times the square norm. Substituting two coordinates with
finite families of affine formulas also preserves the finite affine property.
-/
@[expose] public section
namespace WeakSakuma
open Set Radial
noncomputable section

theorem cone_affine {f F : Plane → ℝ} (form : FiniteAffine (range rim) f)
    (zero : F 0 = 0) (rad : ∀ x, 0 < ‖x‖ → F x = ‖x‖ * f (‖x‖⁻¹ • x)) :
    FiniteAffine slab F := by
  obtain ⟨ι,hι,c,a,b,form⟩ := form
  refine FiniteAffine.select (fun i x => c i * ‖x‖ + a i * x.1 + b i * x.2)
    (fun i => (((FiniteAffine.norm slab).smul (c i)).add
      ((FiniteAffine.fst slab).smul (a i))).add ((FiniteAffine.snd slab).smul (b i))) ?_
  intro x _
  by_cases h : x = 0
  · obtain ⟨i,_⟩ := form _ (mem_range_self (0 : T))
    exact ⟨i,by simp [h,zero]⟩
  have pos := norm_pos_iff.mpr h
  obtain ⟨i,eq⟩ := form (‖x‖⁻¹ • x) ⟨angle x pos,rim_angle x pos⟩
  refine ⟨i,?_⟩
  rw [rad x pos,eq]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem form_comp {d : Plane → R3} {K : Plane → Plane} (form : Formulas slab d)
    (sub : MapsTo K slab slab) (p : FiniteAffine slab (fun x => (K x).1))
    (q : FiniteAffine slab (fun x => (K x).2)) : Formulas slab (d ∘ K) := by
  have pull {f : Plane → ℝ} (h : FiniteAffine slab f) : FiniteAffine slab (f ∘ K) := by
    obtain ⟨ι,hι,c,a,b,h⟩ := h
    exact FiniteAffine.select (fun i x => c i + a i * (K x).1 + b i * (K x).2)
      (fun i => ((FiniteAffine.const slab (c i)).add (p.smul (a i))).add (q.smul (b i)))
      (fun x hx => h _ (sub hx))
  exact ⟨pull form.1,pull form.2.1,pull form.2.2⟩

end
end WeakSakuma
end
