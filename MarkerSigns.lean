module

public import Tame.Statement

@[expose] public section

/-!
# One-sided partners for a planar marker

A single accessible side suffices. Vary just its parameter, keeping the
other three vertices in the plane. This also handles contacts containing
intervals, without a local transversality assumption.
-/
namespace Tame.Triangle
open Filter Topology

def Partner (b : Bool) (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  if b then
    (∃ᶠ x in 𝓝 e, h x < d) ∨ (∃ᶠ x in 𝓝 f, d < h x) ∨
    (∃ᶠ x in 𝓝 g, d < h x) ∨ (∃ᶠ x in 𝓝 t, h x < d)
  else
    (∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 f, h x < d) ∨
    (∃ᶠ x in 𝓝 g, h x < d) ∨ (∃ᶠ x in 𝓝 t, d < h x)

theorem Partner.frequency {b : Bool} {h : ℝ → ℝ} {d e f g t : ℝ}
    (p : Partner b h d e f g t)
    (he : h e = d) (hf : h f = d) (hg : h g = d) (ht : h t = d) :
    ∃ᶠ y : ℝ × ℝ × ℝ × ℝ in 𝓝 (e,f,g,t),
      (if b then h y.1 ≤ d ∧ d ≤ h y.2.1 ∧ d ≤ h y.2.2.1 ∧ h y.2.2.2 ≤ d
       else d ≤ h y.1 ∧ h y.2.1 ≤ d ∧ h y.2.2.1 ≤ d ∧ d ≤ h y.2.2.2) ∧
      (h y.1 ≠ d ∨ h y.2.1 ≠ d ∨ h y.2.2.1 ≠ d ∨ h y.2.2.2 ≠ d) := by
  have ce : Tendsto (fun x => (x,f,g,t)) (𝓝 e) (𝓝 (e,f,g,t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have cf : Tendsto (fun x => (e,x,g,t)) (𝓝 f) (𝓝 (e,f,g,t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have cg : Tendsto (fun x => (e,f,x,t)) (𝓝 g) (𝓝 (e,f,g,t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have ct : Tendsto (fun x => (e,f,g,x)) (𝓝 t) (𝓝 (e,f,g,t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id))
  cases b <;> simp only [Partner, Bool.false_eq_true, if_false, if_true] at p ⊢
  all_goals
    rcases p with pe | pf | pg | pt
    · exact ce.frequently (pe.mono fun x hx => by simp [hf,hg,ht,hx.le]; first | exact hx.ne | exact hx.ne')
    · exact cf.frequently (pf.mono fun x hx => by simp [he,hg,ht,hx.le]; first | exact hx.ne | exact hx.ne')
    · exact cg.frequently (pg.mono fun x hx => by simp [he,hf,ht,hx.le]; first | exact hx.ne | exact hx.ne')
    · exact ct.frequently (pt.mono fun x hx => by simp [he,hf,hg,hx.le]; first | exact hx.ne | exact hx.ne')

end Tame.Triangle
