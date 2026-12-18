module

public import SweepLiftFive
public import SweepLimitCross
public import SweepPentagon
public import SweepThresholdLimit

@[expose] public section

/-!
# The fixed-anchor alternative at a noncollinear limit

The rear arc and the first endpoint stay fixed in the marker test.
The pair of moving positions comes from the extracted sequence itself.
If the rear arc meets the limiting axis only behind P, there is no
positive point of the first interval near the limiting anchor.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ} {C : Set Space} {P : Space}
    {l x : Space →ₗ[ℝ] ℝ}

theorem forbidden_pentagon (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    {B Q F G T M : Space} {a q f g t : ℝ}
    (ord : FiveOrder ![a,q,f,g,t])
    (ea : K.curve a = B) (eq : K.curve q = Q) (ef : K.curve f = F)
    (eg : K.curve g = G) (et : K.curve t = T)
    (af : B ∈ A.I) (fj : F ∈ A.J) (on : Q ∈ A.P ∧ G ∈ A.P) (tp : T ∈ A.P)
    (pos : Access K E 1 T) (danger : Access K E (-1) Q ∨ Access K E 1 G) :
    ¬ StrictAt ![B,Q,F,G,T] M := by
  intro pent
  subst B Q F G T
  let t₅ : Fin 5 → ℝ := ![a,q,f,g,t]
  have peq : K.curve ∘ t₅ = ![K.curve a,K.curve q,K.curve f,K.curve g,K.curve t] := by
    funext i
    fin_cases i <;> rfl
  rw [← peq] at pent
  have plane (i : Fin 5) : E.H (K.curve (t₅ i)) = E.d := by
    have mem : K.curve (t₅ i) ∈ A.P := by
      fin_cases i
      · exact A.pin.left.on_plane af
      · exact on.1
      · exact A.pin.right.on_plane fj
      · exact on.2
      · exact tp
    rw [E.plane] at mem
    exact mem
  have out := A.pin.left.outside A.pin.right mix.distinct af
  exact no (mix.sweep_pentagon ord fj pos (danger.imp_right fun h => ⟨h,Or.inl out⟩) plane pent)

theorem fixed_forbidden (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (s : Limit p rev μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (planeP : P ∈ A.P)
    (on : ∀ i, (z i).V ∈ A.P ∧ (z i).G ∈ A.P)
    (pos : Access K E 1 P)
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
    ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) ≤ 0 := by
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
  filter_upwards [fixed_order cv ord left right] with e order hi
  by_contra! up
  have obtain_pent := s.fixed_cross hp hs fixed off (inP (A.pin.left.on_plane hi))
    (inP planeP) (fun _ mem => inP (A.pin.right.on_plane (band.inside mem)))
    (Eventually.of_forall fun i => ⟨inP (on i).1,inP (on i).2⟩)
    band.compact band.connected hw hz behind hl ax hd up
  obtain ⟨i,⟨F,hF,pent⟩,lift,fo⟩ :=
    ((mono.tendsto_atTop.eventually obtain_pent).and ((cv.eventually band.lift).and order)).exists
  obtain ⟨f,hf,ef⟩ := lift F hF
  exact forbidden_pentagon mix no (fo f hf) rfl (q i) ef (g i) (t i) hi (band.inside hF)
    (on _) planeP pos (danger _) pent

end
end Tame.Ray.Box.Mixed.Sweep
