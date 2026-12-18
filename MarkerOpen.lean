module

public import MarkerRecover

@[expose] public section

/-!
# Openness of the strict pentagon conditions inside a plane

Use one fixed point M off the plane to coordinatize nearby pentagons.
Strict inequalities persist by continuity. For five points still in the
plane the coefficient at M vanishes, so the planar marker can be recovered.
-/

namespace Tame.Triangle
open Filter Topology

private theorem coeff_on_plane {E M F G X : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (sp : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) (hm : H M ≠ s)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hx : H X = s) :
    (coeff E M F G X).1 = 0 := by
  have val := value_of_point (A := E) (U := M) (W := F) (Z := G)
    H s (coeff_normal E M F G X)
  rw [point_coeff sp,he,hf,hg,hx,sub_self,mul_zero,mul_zero,mul_zero,
    add_zero,add_zero,sub_zero] at val
  exact neg_eq_zero.mp ((mul_eq_zero.mp val.symm).resolve_right (sub_ne_zero.mpr hm))

theorem marker_open {E M Q F G T : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (mk : Marker E Q F G T) (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤)
    (hm : H M ≠ s) :
    ∀ᶠ p : Space × Space × Space × Space × Space in 𝓝 (E,Q,F,G,T),
      let E' := p.1
      let Q' := p.2.1
      let F' := p.2.2.1
      let G' := p.2.2.2.1
      let T' := p.2.2.2.2
      H E' = s → H Q' = s → H F' = s → H G' = s → H T' = s →
        Submodule.span ℝ {M-E',F'-E',G'-E'} = ⊤ ∧ Nonempty (Marker E' Q' F' G' T') := by
  obtain ⟨eqv,eqd⟩ := nom_eq (C := 0) (t := mk.t) (l := mk.l) (m := mk.m)
    (V := Q) span mk.hz mk.hw mk.sumd (by simpa using mk.sumq) mk.tip (by simpa using mk.inside)
  have core : markerCore (coeff E M F G Q) (coeff E M F G T) := by
    rw [eqv,eqd]
    exact nominal_core mk.ha mk.hz mk.hw mk.ht mk.hl mk.hm
  have h := tendsto_id (x := 𝓝 (E,Q,F,G,T))
  have ce := h.fst_nhds
  have cq := h.snd_nhds.fst_nhds
  have cf := h.snd_nhds.snd_nhds.fst_nhds
  have cg := h.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have ct := h.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have v := tendsto_coeff span ce tendsto_const_nhds cf cg cq
  have d := tendsto_coeff span ce tendsto_const_nhds cf cg ct
  have frame := ce.prodMk_nhds ((tendsto_const_nhds (x := M)).prodMk_nhds (cf.prodMk_nhds cg))
  have nearby : ∀ᶠ p : Space × Space × Space × Space × Space in 𝓝 (E,Q,F,G,T),
      markerCore (coeff p.1 M p.2.2.1 p.2.2.2.1 p.2.1)
        (coeff p.1 M p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
    (v.prodMk_nhds d) (core_open.mem_nhds core)
  filter_upwards [frame.eventually (eventually_span span),nearby] with p sp ok
  dsimp only
  intro he hq hf hg ht
  exact ⟨sp,recover_marker ok (coeff_normal _ _ _ _ _) (coeff_normal _ _ _ _ _)
    (coeff_on_plane sp hm he hf hg hq) (coeff_on_plane sp hm he hf hg ht)
    (point_coeff sp) (point_coeff sp)⟩

end Tame.Triangle
