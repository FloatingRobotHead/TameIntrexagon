module

public import Tame.Realization
public import MarkerOrder

@[expose] public section

/-!
# Simultaneous height changes with two fixed marker times

A common positive scale realizes four signed increments. Each time can
be selected in its own neighborhood, so the six times retain their
cyclic order even if the level set accumulates at one of the contacts.
-/

namespace Tame.Triangle
open Filter Topology

theorem vary_four {h : ℝ → ℝ} (ch : Continuous h) {d e f g t i j E F G T : ℝ}
    (ord : MarkerOrder e i j f g t) (he : h e = d) (hf : h f = d) (hg : h g = d) (ht : h t = d)
    (ae : E ≠ 0 → ∃ᶠ x in 𝓝 e, 0 < (h x-d)*E)
    (af : F ≠ 0 → ∃ᶠ x in 𝓝 f, 0 < (h x-d)*F)
    (ag : G ≠ 0 → ∃ᶠ x in 𝓝 g, 0 < (h x-d)*G)
    (at' : T ≠ 0 → ∃ᶠ x in 𝓝 t, 0 < (h x-d)*T)
    (P : ℝ × ℝ × ℝ × ℝ → ℝ → Prop)
    (near : ∀ᶠ p in 𝓝 (e,f,g,t), ∀ r : ℝ, 0 < r → h p.1 - d = r*E →
      h p.2.1 - d = r*F → h p.2.2.1 - d = r*G → h p.2.2.2 - d = r*T → P p r) :
    ∃ (p : ℝ × ℝ × ℝ × ℝ) (r : ℝ), MarkerOrder p.1 i j p.2.1 p.2.2.1 p.2.2.2 ∧ P p r := by
  have c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (p.1,i,j,p.2.1,p.2.2.1,p.2.2.2)) := by fun_prop
  have stable := (c.tendsto (e,f,g,t)).eventually ord.stable
  obtain ⟨ε,pos,close⟩ := Metric.eventually_nhds_iff.mp (stable.and near)
  have cd : Continuous (fun s => h s - d) := ch.sub continuous_const
  have re := Realization.realize_one cd (sub_eq_zero.mpr he) ae pos
  have rf := Realization.realize_one cd (sub_eq_zero.mpr hf) af pos
  have rg := Realization.realize_one cd (sub_eq_zero.mpr hg) ag pos
  have rt := Realization.realize_one cd (sub_eq_zero.mpr ht) at' pos
  obtain ⟨r,⟨e',de,ee⟩,⟨f',df,ef⟩,⟨g',dg,eg⟩,⟨t',dt,et⟩,hr⟩ :=
    (re.and (rf.and (rg.and (rt.and self_mem_nhdsWithin)))).exists
  have dist4 : dist (e',f',g',t') (e,f,g,t) < ε := by
    simp only [Prod.dist_eq,max_lt_iff]
    exact ⟨de,df,dg,dt⟩
  obtain ⟨order,test⟩ := close dist4
  exact ⟨_,r,order,test r hr ee ef eg et⟩

end Tame.Triangle
