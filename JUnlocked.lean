module

public import FlatLimitBracket
public import MixedBracket
public import SweepTripleSlopes

@[expose] public section

/-!
# Why a neighborhood of equal slopes is impossible

The active member of a pair may be kept fixed. First replace the other
member by its axial limit, then move that same member off the axis inside
its planar neighborhood. The active member would have to give both slopes.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {w g ep en : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem Coherent.unlocked (c : Coherent A E rev P r ψ v u)
    (h : FlatBracket A P u w g ep en l D X)
    (solo : ∀ n, (Access K E (-1) (z n).V ∧ (z n).G ∉ K.activeImage A.P) ∨
      (Access K E 1 (z n).G ∧ (z n).V ∉ K.activeImage A.P)) :
    ¬ ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), 0 < D (K.curve q.1-P) ∧ 0 < D (K.curve q.2-P) ∧
      (K.curve q.1 ∈ A.P → K.curve q.2 ∈ A.P →
        (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) →
        slope D X P (K.curve q.1) = slope D X P (K.curve q.2)) := by
  intro lock
  rw [nhds_prod_eq] at lock
  obtain ⟨B,hb,C,hc,rect⟩ := mem_prod_iff.mp lock
  have hp := listed_closed A.pin.listed
  have on₁ (i) : K.curve (v i 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  have on₄ (i) : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  have cv (j) := tendsto_pi_nhds.mp c.cv j
  have first : K.curve (u 1) ∈ A.P := hp.mem_of_tendsto
    ((K.continuous.tendsto _).comp (cv 1)) (Eventually.of_forall on₁)
  have last : K.curve (u 4) ∈ A.P := hp.mem_of_tendsto
    ((K.continuous.tendsto _).comp (cv 4)) (Eventually.of_forall on₄)
  have z₁ : slope D X P (K.curve (u 1)) = 0 := by rw [ScaleArray.Sweep.slope,h.ax,zero_div]
  have z₄ : slope D X P (K.curve (u 4)) = 0 := by rw [ScaleArray.Sweep.slope,h.bx,zero_div]
  have axial {a : ℝ} (mem : K.curve a ∈ A.P) (pos : 0 < D (K.curve a - P))
      (zero : slope D X P (K.curve a) = 0) : K.curve a ∈ through K l :=
    h.line _ mem ((div_eq_zero_iff.mp zero).resolve_right pos.ne')
  obtain ⟨i,bi,ci⟩ := (((cv 1).eventually (interior_mem_nhds.mpr hb)).and
    ((cv 4).eventually (interior_mem_nhds.mpr hc))).exists
  have b : v i 1 ∈ B := interior_subset bi
  have d : v i 4 ∈ C := interior_subset ci
  have signs := solo (r.φ (ψ i))
  rw [← c.q i,← c.g i] at signs
  rcases signs with ⟨neg,inactive⟩|⟨pos,inactive⟩
  · have eq := (rect (show (v i 1,u 4) ∈ B ×ˢ C from ⟨b,mem_of_mem_nhds hc⟩)).2.2
      (on₁ i) last (Or.inl neg)
    obtain ⟨a,⟨inside,off⟩,ca⟩ := ((inactive_movable hp (on₄ i) inactive h.good).and_eventually
      (mem_interior_iff_mem_nhds.mp ci : ∀ᶠ a in 𝓝 (v i 4), a ∈ C)).exists
    have data := rect (show (v i 1,a) ∈ B ×ˢ C from ⟨b,ca⟩)
    have mem : K.curve a ∈ A.P := (show a ∈ K.curve ⁻¹' A.P from interior_subset inside)
    exact off (axial mem data.2.1 ((data.2.2 (on₁ i) mem (Or.inl neg)).symm.trans (eq.trans z₄)))
  have eq := (rect (show (u 1,v i 4) ∈ B ×ˢ C from ⟨mem_of_mem_nhds hb,d⟩)).2.2
    first (on₄ i) (Or.inr pos)
  obtain ⟨a,⟨inside,off⟩,ba⟩ := ((inactive_movable hp (on₁ i) inactive h.good).and_eventually
    (mem_interior_iff_mem_nhds.mp bi : ∀ᶠ a in 𝓝 (v i 1), a ∈ B)).exists
  have data := rect (show (a,v i 4) ∈ B ×ˢ C from ⟨ba,d⟩)
  have mem : K.curve a ∈ A.P := (show a ∈ K.curve ⁻¹' A.P from interior_subset inside)
  exact off (axial mem data.1 ((data.2.2 mem (on₄ i) (Or.inr pos)).trans (eq.symm.trans z₁)))

end
end Tame.Ray.Box.Mixed.Sweep
