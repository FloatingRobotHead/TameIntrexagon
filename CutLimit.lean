module

public import SliceCoordinates
public import ArcLate
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The crossing persists for nearby lines

The limiting line can meet the arc on a complicated closed set. Compactness
keeps every sufficiently late contact strictly before the moving station.
The strict endpoint inequalities provide at least one such contact.
-/
namespace Tame.Triangle
open Set Filter Topology
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y Z T : ℝ} {y z t r : ℕ → ℝ}

theorem cut_limit_all (cH : Continuous H) (cy : Tendsto y atTop (𝓝 Y))
    (cz : Tendsto z atTop (𝓝 Z)) (ct : Tendsto t atTop (𝓝 T))
    (cr : Tendsto r atTop (𝓝 0))
    (straddle : T*(Z-0*Y) ∈ uIoo (cutForm L X Y Z T 0 (H w-P)) (cutForm L X Y Z T 0 (H g-P)))
    (below : ∀ f ∈ uIcc w g, cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y) → L (H f-P) < Y) :
    ∀ᶠ n in atTop, t n*(z n-r n*y n) ∈
        uIoo (cutForm L X (y n) (z n) (t n) (r n) (H w-P))
          (cutForm L X (y n) (z n) (t n) (r n) (H g-P)) ∧
      ∀ f ∈ uIcc w g, cutForm L X (y n) (z n) (t n) (r n) (H f-P) =
        t n*(z n-r n*y n) → L (H f-P) < y n := by
  have level := ct.mul (cz.sub (cr.mul cy))
  have cut (f : ℝ) : Tendsto
      (fun n => cutForm L X (y n) (z n) (t n) (r n) (H f-P)) atTop
      (𝓝 (cutForm L X Y Z T 0 (H f-P))) :=
    ((ct.sub cy).mul_const _).sub (((cr.mul ct).sub cz).mul_const _)
  apply Eventually.and
  · rw [uIoo_eq_union] at straddle
    rcases straddle with ⟨l,h⟩|⟨l,h⟩
    · exact (((cut w).eventually_lt level l).and (level.eventually_lt (cut g) h)).mono
        fun _ p => mem_uIoo_of_lt p.1 p.2
    exact (((cut g).eventually_lt level l).and (level.eventually_lt (cut w) h)).mono
      fun _ p => mem_uIoo_of_gt p.1 p.2
  · apply Arc.eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds
    intro f hf
    have ch : Tendsto (fun p : ℕ × ℝ => H p.2 - P) (atTop ×ˢ 𝓝 f) (𝓝 (H f-P)) :=
      ((cH.tendsto f).comp tendsto_snd).sub_const _
    have cl := (L.continuous_of_finiteDimensional.tendsto _).comp ch
    by_cases eq : cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y)
    · exact (cl.eventually_lt (cy.comp tendsto_fst) (below f hf eq)).mono fun _ h _ => h
    have cx := (X.continuous_of_finiteDimensional.tendsto _).comp ch
    have both := ((((ct.sub cy).comp tendsto_fst).mul cx).sub
      ((((cr.mul ct).sub cz).comp tendsto_fst).mul cl)).sub (level.comp tendsto_fst)
    exact (both.eventually_ne (sub_ne_zero.mpr eq)).mono fun _ h he => (h (sub_eq_zero.mpr he)).elim

theorem cut_limit (cH : Continuous H) (cy : Tendsto y atTop (𝓝 Y))
    (cz : Tendsto z atTop (𝓝 Z)) (ct : Tendsto t atTop (𝓝 T))
    (cr : Tendsto r atTop (𝓝 0))
    (straddle : T*(Z-0*Y) ∈ uIoo (cutForm L X Y Z T 0 (H w-P)) (cutForm L X Y Z T 0 (H g-P)))
    (below : ∀ f ∈ uIcc w g, cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y) → L (H f-P) < Y) :
    ∀ᶠ n in atTop, ∃ f ∈ uIcc w g,
      cutForm L X (y n) (z n) (t n) (r n) (H f-P) = t n*(z n-r n*y n) ∧ L (H f-P) < y n := by
  filter_upwards [cut_limit_all cH cy cz ct cr straddle below] with n h
  let D := cutForm L X (y n) (z n) (t n) (r n)
  have c : Continuous (fun f => D (H f-P)) :=
    D.continuous_of_finiteDimensional.comp (cH.sub continuous_const)
  obtain ⟨f,hf,e⟩ := intermediate_value_uIcc (a := w) (b := g) c.continuousOn (uIoo_subset_uIcc_self h.1)
  exact ⟨f,hf,e,h.2 f hf e⟩

end Tame.Triangle
