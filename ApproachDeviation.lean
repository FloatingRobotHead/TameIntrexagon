module

public import FlatLimitBracket

@[expose] public section

/-!
# An open condition on independently moving contacts

At a collinear limit choose an anchor on either side of the limiting
line. If two nearby admissible contacts have unequal slopes, one of
the two fixed anchors gives strict pentagons along a sequence tending
to the limiting pair. Thus absence of a trefoil forces equality on
the whole neighborhood of admissible pairs.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {w g ep en e : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

private theorem FlatBracket.side (h : FlatBracket A P u w g ep en l D X)
    (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (plane : P ∈ A.P) (pos : Access K E 1 P) (hi : K.curve e ∈ A.I)
    (order : ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ∀ f ∈ uIcc w g,
      FiveOrder ![e,q.1,f,q.2,u 5]) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ¬ (K.curve q.1 ∈ A.P ∧ K.curve q.2 ∈ A.P ∧
      (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) ∧
      0 < (slope D X P (K.curve q.1) - slope D X P (K.curve q.2)) * X (K.curve e-P)) := by
  have fixed := h.fixed
  subst P
  let B := K.curve (u 5)
  let bad : Set (ℝ × ℝ) := {q | K.curve q.1 ∈ A.P ∧ K.curve q.2 ∈ A.P ∧
      (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) ∧
      0 < (slope D X B (K.curve q.1) - slope D X B (K.curve q.2)) * X (K.curve e-B)}
  by_contra often
  have mem : (u 1,u 4) ∈ closure bad := mem_closure_iff_frequently.mpr often
  obtain ⟨q,hit,cv⟩ := mem_closure_iff_seq_limit.mp mem
  let a (i : ℕ) := (q i).1
  let b (i : ℕ) := (q i).2
  have ca : Tendsto (fun i => K.curve (a i)-B) atTop (𝓝 (K.curve (u 1)-B)) :=
    ((K.continuous.tendsto _).comp cv.fst_nhds).sub_const B
  have cb : Tendsto (fun i => K.curve (b i)-B) atTop (𝓝 (K.curve (u 4)-B)) :=
    ((K.continuous.tendsto _).comp cv.snd_nhds).sub_const B
  have va := (D.continuous_of_finiteDimensional.tendsto _).comp ca
  have vb := (D.continuous_of_finiteDimensional.tendsto _).comp cb
  have xa : Tendsto (fun i => X (K.curve (a i)-B)) atTop (𝓝 0) := by
    rw [← h.ax]
    exact (X.continuous_of_finiteDimensional.tendsto _).comp ca
  have xb : Tendsto (fun i => X (K.curve (b i)-B)) atTop (𝓝 0) := by
    rw [← h.bx]
    exact (X.continuous_of_finiteDimensional.tendsto _).comp cb
  have qa : Tendsto (fun i => slope D X B (K.curve (a i))) atTop (𝓝 0) := by
    have hh := xa.div va h.va.ne'
    change Tendsto (fun i => slope D X B (K.curve (a i))) atTop (𝓝 (0 / D (K.curve (u 1)-B))) at hh
    simpa only [zero_div] using hh
  have qb : Tendsto (fun i => slope D X B (K.curve (b i))) atTop (𝓝 0) := by
    have hh := xb.div vb (h.va.trans h.vb).ne'
    change Tendsto (fun i => slope D X B (K.curve (b i))) atTop (𝓝 (0 / D (K.curve (u 4)-B))) at hh
    simpa only [zero_div] using hh
  have inP {Y : Space} (mem : Y ∈ A.P) : E.H Y = E.d := by rw [E.plane] at mem; exact mem
  apply no
  refine trefoil_of_deviation (a := a) (b := b) (e := e) (H := E.H) (d := E.d)
    h.axis h.va h.vb va vb qa qb (Eventually.frequently ?_)
  filter_upwards [cv.eventually order,va.eventually_const_lt h.va,
    vb.eventually_const_lt (h.va.trans h.vb)] with i ord ha hb
  obtain ⟨onA,onB,signs,dev⟩ := hit i
  refine ⟨⟨rfl,(div_mul_cancel₀ _ ha.ne').symm,rfl,(div_mul_cancel₀ _ hb.ne').symm,?_⟩,dev⟩
  intro f hf
  have out := A.pin.left.outside A.pin.right mix.distinct hi
  refine mix.signed_five (ord f hf) (h.rear f hf) ?_ pos
    (signs.imp_right fun h => ⟨h,Or.inl out⟩)
  intro j
  fin_cases j
  · exact inP (A.pin.left.on_plane hi)
  · exact inP onA
  · exact inP (A.pin.right.on_plane (h.rear f hf))
  · exact inP onB
  · exact inP plane

theorem Coherent.flat_slopes (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K) (h : FlatBracket A P u w g ep en l D X) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), 0 < D (K.curve q.1-P) ∧ 0 < D (K.curve q.2-P) ∧
      (K.curve q.1 ∈ A.P → K.curve q.2 ∈ A.P →
       (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) →
       slope D X P (K.curve q.1) = slope D X P (K.curve q.2)) := by
  have side₁ := h.side mix no c.planeP c.pos h.pos.1
    (h.order.mono fun _ ord f hf => (ord f hf).1)
  have side₂ := h.side mix no c.planeP c.pos h.neg.1
    (h.order.mono fun _ ord f hf => (ord f hf).2)
  have ct : Continuous (fun a => D (K.curve a-P)) :=
    D.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  filter_upwards [side₁,side₂,
    ((ct.comp continuous_fst).tendsto (u 1,u 4)).eventually_const_lt h.va,
    ((ct.comp continuous_snd).tendsto (u 1,u 4)).eventually_const_lt (h.va.trans h.vb)]
    with q hp hn ha hb
  refine ⟨ha,hb,?_⟩
  intro onA onB sig
  apply le_antisymm
  · exact le_of_not_gt fun lt => hp ⟨onA,onB,sig,mul_pos (sub_pos.mpr lt) h.pos.2⟩
  exact le_of_not_gt fun lt => hn ⟨onA,onB,sig,mul_pos_of_neg_of_neg (sub_neg.mpr lt) h.neg.2⟩

end
end Tame.Ray.Box.Mixed.Sweep
