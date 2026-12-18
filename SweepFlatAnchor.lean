module

public import SweepFixedForbidden
public import SweepLimitOrder

@[expose] public section

/-!
# The first section is locally straight

At a noncollinear limit the moving pairs rule out one transverse side.
Freezing the intermediate point at its limit then rules out the other.
Closedness of negative access handles both possible types of the pair,
without fixing its type in advance.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ} {C : Set Space} {P : Space}
    {l x : Space →ₗ[ℝ] ℝ}


private def refineLimit (s : Limit p rev μ z) {ψ : ℕ → ℕ} (mono : StrictMono ψ) :
    Limit p rev μ z where
  φ := s.φ ∘ ψ
  mono := s.mono.comp mono
  A := s.A
  W := s.W
  Z := s.Z
  a := s.a
  v := s.v
  g := s.g
  ca := s.ca.comp mono.tendsto_atTop
  cw := s.cw.comp mono.tendsto_atTop
  cz := s.cz.comp mono.tendsto_atTop
  nonzero := s.nonzero
  order := s.order
  tracks :=
    ⟨fun i => s.tracks.approx (ψ i),fun i => s.tracks.pos (ψ i),
      s.tracks.small.comp mono.tendsto_atTop, s.tracks.anchor.comp mono.tendsto_atTop,
      s.tracks.axis.comp mono.tendsto_atTop, s.tracks.transverse.comp mono.tendsto_atTop,
      s.tracks.first.comp mono.tendsto_atTop, s.tracks.middle.comp mono.tendsto_atTop,
      s.tracks.last.comp mono.tendsto_atTop⟩

theorem flat_anchor (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (s : Limit p rev μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (planeP : P ∈ A.P)
    (on : ∀ i, (z i).V ∈ A.P ∧ (z i).G ∈ A.P)
    (start : ∀ i, (z i).A ∈ A.I) (pos : Access K E 1 P)
    (danger : ∀ i, Access K E (-1) (z i).V ∨ Access K E 1 (z i).G)
    {ψ : ℕ → ℕ} (mono : StrictMono ψ)
    (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (a : ∀ i, K.curve (v i 0) = (z (s.φ (ψ i))).A)
    (q : ∀ i, K.curve (v i 1) = (z (s.φ (ψ i))).V)
    (g : ∀ i, K.curve (v i 4) = (z (s.φ (ψ i))).G)
    (t : ∀ i, K.curve (v i 5) = P)
    (band : RearBand K A.J u C) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < area l x (longitudinal s.A s.W s.Z p) (transverse s.W s.Z rev)) :
    ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) = 0 := by
  let U := longitudinal s.A s.W s.Z p
  have point_limit (j : Fin 6) :
      Tendsto (fun i => K.curve (v i j)) atTop (𝓝 (K.curve (u j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv j)
  have e₀ : K.curve (u 0) = s.A := tendsto_nhds_unique (point_limit 0)
    ((s.ca.comp mono.tendsto_atTop).congr (fun i => (a i).symm))
  have e₁ : K.curve (u 1) = s.A + s.v • U := tendsto_nhds_unique (point_limit 1)
    ((s.tracks.middle_hit.comp mono.tendsto_atTop).congr (fun i => (q i).symm))
  have e₅ : K.curve (u 5) = s.A + s.a • U := tendsto_nhds_unique (point_limit 5)
    ((s.tracks.first_hit.comp mono.tendsto_atTop).congr
      (fun i => (fixed _).trans (t i).symm))
  have ne (w : ℝ) (positive : 1 < w) : s.A ≠ s.A + w • U := by
    intro eq
    have h : w • U = 0 := (add_eq_left.mp eq.symm)
    exact (smul_ne_zero (zero_lt_one.trans positive).ne' s.nonzero) h
  have left : K.curve (u 0) ≠ K.curve (u 1) := by
    rw [e₀,e₁]; exact ne _ (s.order.1.trans s.order.2.1)
  have right : K.curve (u 0) ≠ K.curve (u 5) := by
    rw [e₀,e₅]; exact ne _ s.order.1
  have inP {B : Space} (mem : B ∈ A.P) : E.H B = E.d := by
    rw [E.plane] at mem
    exact mem
  have off : E.H (P + E.n) ≠ E.d := by
    rw [map_add,inP planeP,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  have upper := fixed_forbidden mix no s hp hs fixed planeP on pos danger mono cv ord
    a q g t band hw hz behind hl ax hd
  have side : ∀ᶠ i in atTop, x ((z (s.φ (ψ i))).A - P) ≤ 0 := by
    filter_upwards [(tendsto_pi_nhds.mp cv 0).eventually upper] with i hi
    rw [← a i]
    exact hi (by rw [a]; exact start _)
  let Q := s.A + s.v • U
  have cq : Tendsto (fun i => (z (s.φ (ψ i))).V) atTop (𝓝 Q) :=
    s.tracks.middle_hit.comp mono.tendsto_atTop
  have qOn : Q ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto cq (Eventually.of_forall fun i => (on _).1)
  have signs : ∀ᶠ i in atTop, Access K E (-1) Q ∨ Access K E 1 (z (s.φ (ψ i))).G := by
    by_cases red : Access K E (-1) Q
    · exact Eventually.of_forall fun _ => Or.inl red
    have op := (access_compact K E (-1)).isClosed.isOpen_compl
    filter_upwards [cq.eventually (op.eventually_mem red)] with i hi
    exact Or.inr ((danger _).resolve_left hi)
  filter_upwards [limit_order cv ord left right band ⟨s.W,hw⟩,upper] with e order hi first
  apply le_antisymm (hi first)
  by_contra! neg
  have obtain_pent := (refineLimit s mono).negative_cross hp hs fixed off
    (inP (A.pin.left.on_plane first)) (inP planeP)
    (fun _ mem => inP (A.pin.right.on_plane (band.inside mem)))
    (Eventually.of_forall fun i => ⟨inP (on i).1,inP (on i).2⟩)
    band.compact band.connected hw hz behind hl ax hd side neg
  obtain ⟨i,⟨F,hF,pent⟩,lift,sign⟩ := (obtain_pent.and (order.and signs)).exists
  obtain ⟨f,ef,fo⟩ := lift F hF
  exact forbidden_pentagon mix no fo rfl e₁ ef (g i) (t i) first (band.inside hF)
    ⟨qOn,(on _).2⟩ planeP pos sign pent

end
end Tame.Ray.Box.Mixed.Sweep
