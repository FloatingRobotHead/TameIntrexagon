module

public import PlanePerturb

@[expose] public section

/-!
# Perturbation of an approximation up to positive scale

The strict error bound holds on an open subset of the product of the
compact domain with the translation parameters. The tube lemma gives
one neighborhood of translations that works at every point, without
requiring a continuous choice of scale.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem plane_perturb_approx {K : Set P} (cp : IsCompact K) (f : C(↥K,P)) {ε : ℝ}
    (F : P → P) (cf : Continuous F)
    (pl : ∃ S : Set ((P →L[ℝ] P) × P), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a.1 x + a.2)
    (ap : ∀ x : K, ∃ r : ℝ, 0 < r ∧ ‖F x.val - r • f x‖ < r*ε) :
    ∃ G : P → P, Continuous G ∧ {x | G x = 0}.Finite ∧
      ∀ x : K, ∃ r : ℝ, 0 < r ∧ ‖G x.val - r • f x‖ < r*ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cp
  let U (r : ℝ) := {z : K × P | ‖(F z.1.val - z.2) - r • f z.1‖ < r*ε}
  have op (r : ℝ) : IsOpen (U r) := by
    exact isOpen_lt (((cf.comp continuous_fst.subtype_val).sub continuous_snd).sub
      ((f.continuous.comp continuous_fst).const_smul r)).norm continuous_const
  have incl : (univ : Set K) ×ˢ ({0} : Set P) ⊆ ⋃ r > 0, U r := by
    rintro ⟨x,p⟩ ⟨_,hp⟩
    change p = 0 at hp
    subst p
    obtain ⟨r,hr,h⟩ := ap x
    exact mem_iUnion₂.mpr ⟨r,hr,by simpa only [U,mem_setOf_eq,sub_zero] using h⟩
  obtain ⟨V,W,_,ow,v,w,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_iUnion (fun r => isOpen_iUnion (fun _ => op r))) incl
  obtain ⟨δ,hδ,b⟩ := Metric.isOpen_iff.mp ow 0 (w (mem_singleton _))
  obtain ⟨p,small,fin⟩ := plane_perturb F pl hδ
  refine ⟨fun x => F x - p,cf.sub continuous_const,?_,?_⟩
  · simpa only [sub_eq_zero] using fin
  intro x
  have pw : p ∈ W := b (by simpa only [Metric.mem_ball,dist_zero_right] using small)
  obtain ⟨r,hr,h⟩ := mem_iUnion₂.mp (sub (show (x,p) ∈ V ×ˢ W from ⟨v (mem_univ x),pw⟩))
  exact ⟨r,hr,h⟩

end Tame
