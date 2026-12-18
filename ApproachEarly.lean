module

public import ApproachOrder

@[expose] public section

/-! If the middle contact precedes its limit, freeze this contact and
use a later record to form the forbidden pentagon. A moving middle
contact outside J supplies the extra sign condition. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem forbidden_after_middle (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    {B Q F G T M : Space} {a q f g t : ℝ}
    (ord : FiveOrder ![a,q,f,g,t])
    (ea : K.curve a = B) (eq : K.curve q = Q) (ef : K.curve f = F)
    (eg : K.curve g = G) (et : K.curve t = T)
    (af : B ∈ A.P) (out : Q ∉ A.J) (fj : F ∈ A.J) (on : Q ∈ A.P ∧ G ∈ A.P) (tp : T ∈ A.P)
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
      · exact af
      · exact on.1
      · exact A.pin.right.on_plane fj
      · exact on.2
      · exact tp
    rw [E.plane] at mem
    exact mem
  exact no (mix.sweep_pentagon ord fj pos (danger.imp_right fun h => ⟨h,Or.inr out⟩) plane pent)

theorem Coherent.eventually_after (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    (outside : ∃ᶠ i in atTop, (z (r.φ (ψ i))).V ∉ A.J) :
    ∀ᶠ i in atTop, if rev then u 1 < v i 1 else v i 1 < u 1 := by
  let U := longitudinal r.A r.W r.Z p
  let T := transverse r.W r.Z rev
  let D := unitAxis U
  let l := along D
  obtain ⟨j,_,pos⟩ := index_limit (w := fun _ => T) tendsto_const_nhds off
  let X := across D j
  have ax : X U = 0 := across_axis r.nonzero _
  have hl : 0 < l U := (along_axis r.nonzero).trans_gt (norm_pos_iff.mpr r.nonzero)
  have hd : 0 < area l X U T := by rw [area,ax,zero_mul,sub_zero]; exact mul_pos hl pos
  have side : ∀ᶠ i in atTop, X ((z (r.φ i)).A - (z (r.φ i)).P) ≤ 0 := by
    filter_upwards [c.flat_all mix no off] with i hi
    rw [c.fixed,← neg_sub,map_neg]
    have sub : Submodule.span ℝ {U} ≤ LinearMap.ker X :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ax)
    have eq : X (P-(z (r.φ i)).A)=0 := sub hi
    rw [eq,neg_zero]
  have qUp : ∀ᶠ i in atTop, 0 < X ((z (r.φ (ψ i))).V - P) := by
    apply c.mono.tendsto_atTop.eventually (p := fun i => 0 < X ((z (r.φ i)).V - P))
    filter_upwards [r.tracks.one_sided l X hl r.order.1.le r.order.2.1 r.order.2.2 hd side,
      r.tracks.same_side l X hl r.order.1.le r.order.2.1 r.order.2.2 hd] with i hi ht
    have hs := hi.1.trans hi.2
    rw [← c.fixed (r.φ i)]
    exact (div_pos_iff_of_pos_right ht.2.1).mp hs
  have point_limit (j : Fin 6) : Tendsto (fun i => K.curve (v i j)) atTop (𝓝 (K.curve (u j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv j)
  have e₀ : K.curve (u 0) = r.A := tendsto_nhds_unique (point_limit 0)
    ((r.ca.comp c.mono.tendsto_atTop).congr (fun i => (c.a i).symm))
  have e₁ : K.curve (u 1) = r.A + r.v • U := tendsto_nhds_unique (point_limit 1)
    ((r.tracks.middle_hit.comp c.mono.tendsto_atTop).congr (fun i => (c.q i).symm))
  have left : K.curve (u 0) ≠ K.curve (u 1) := by
    rw [e₀,e₁]
    intro eq
    exact (smul_ne_zero (zero_lt_one.trans (r.order.1.trans r.order.2.1)).ne' r.nonzero)
      (add_eq_left.mp eq.symm)
  have zero : X (K.curve (u 1) - P) = 0 := by
    rw [e₁,r.fixed_position c.fixed]
    change X (r.A + r.v • U - (r.A + r.a • U)) = 0
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ax,mul_zero,add_zero,sub_self]
  have inP {B : Space} (mem : B ∈ A.P) : E.H B = E.d := by rw [E.plane] at mem; exact mem
  have offM : E.H (P + E.n) ≠ E.d := by
    rw [map_add,inP c.planeP,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [qUp,eventually_precedes c.cv c.ord left] with j up ord
  have ne : v j 1 ≠ u 1 := by intro e; rw [← c.q j,e,zero] at up; exact lt_irrefl _ up
  by_contra fail
  have early : if rev then v j 1 < u 1 else u 1 < v j 1 := by
    split <;> split at fail <;> grind
  have pent := r.fixed_cross c.hp c.hs c.fixed offM (inP (c.on (r.φ (ψ j))).1)
    (inP c.planeP) (fun _ mem => inP (A.pin.right.on_plane (c.rear.band.inside mem)))
    (Eventually.of_forall fun i => ⟨inP (c.on i).1,inP (c.on i).2⟩)
    c.rear.band.compact c.rear.band.connected c.rear.rear c.rear.tip (c.behind hl ax hd) hl ax hd up
  obtain ⟨i,out,⟨F,hF,fig⟩,lift,fo⟩ :=
    (outside.and_eventually ((c.mono.tendsto_atTop.eventually pent).and
      ((c.cv.eventually c.rear.band.lift).and (ord early)))).exists
  obtain ⟨f,hf,ef⟩ := lift F hF
  exact forbidden_after_middle mix no (fo f hf) (c.q j) (c.q i) ef (c.g i) (c.t i) (c.on _).1
    out (c.rear.band.inside hF) (c.on _) c.planeP c.pos (c.danger _) fig

end
end Tame.Ray.Box.Mixed.Sweep
