module

public import Straddling

@[expose] public section

/-!
# Access on a fixed plane

A straddling point supplies both strict transverse signs in the plane.
At an endpoint in the closure of the planar arcs, the exclusion of
straight pieces on the line still supplies points off that line.
-/

namespace Tame.Triangle
open Set Filter Topology Ray.Box.Rear

theorem straddle_access {K : Knot} {P : Set Space} {X : Space →ₗ[ℝ] ℝ}
    {a : ℝ} {O : Space} {t : ℝ} (xo : X O = a) (xt : X (K.curve t) = a)
    (some : ∃ p ∈ P, X p ≠ a) (str : Straddles K P O t) :
    (∀ᶠ u in 𝓝 t, K.curve u ∈ P) ∧ (∃ᶠ u in 𝓝 t, X (K.curve u) < a) ∧
      (∃ᶠ u in 𝓝 t, a < X (K.curve u)) := by
  obtain ⟨p,hp,off⟩ := some
  have both := str.2 X (by rw [map_sub,xt,xo,sub_self])
    ⟨p,hp,by rw [map_sub,xo]; exact sub_ne_zero.mpr off⟩
  refine ⟨mem_interior_iff_mem_nhds.mp str.1,?_,?_⟩
  · intro never
    obtain ⟨u,hu,_,neg⟩ := (both _ never).1
    rw [map_sub,xo] at neg
    exact hu (sub_neg.mp neg)
  · intro never
    obtain ⟨u,hu,_,pos⟩ := (both _ never).2
    rw [map_sub,xo] at pos
    exact hu (sub_pos.mp pos)

theorem lateral_access {K : Knot} {P : Set Space} {X : Space →ₗ[ℝ] ℝ}
    {a t : ℝ} (touch : t ∈ closure (interior (K.curve ⁻¹' P)))
    (no : ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ¬ MapsTo K.curve U (P ∩ {p | X p = a})) :
    ∃ᶠ u in 𝓝 t, K.curve u ∈ P ∧ X (K.curve u) ≠ a := by
  intro never
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp never
  obtain ⟨u,hu,hit⟩ := mem_closure_iff.mp touch U op mem
  apply no (U ∩ interior (K.curve ⁻¹' P)) (op.inter isOpen_interior) ⟨u,hu,hit⟩
  intro s hs
  have inP : s ∈ K.curve ⁻¹' P := interior_subset hs.2
  exact ⟨inP, Classical.byContradiction fun h => sub hs.1 ⟨inP,h⟩⟩

end Tame.Triangle
