module

public import JOrder
public import ArcShrink

@[expose] public section

/-! A transverse frame supplies one rear subarc on which all axial
contacts have negative station relative to the fixed point. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.axis_contact (c : Coherent A E rev P r ψ v u)
    {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < area l X (longitudinal r.A r.W r.Z p) (transverse r.W r.Z rev)) :
    ∃ w g : ℝ, uIcc w g ⊆ uIcc (u 2) (u 3) ∧ AxisContact K.curve l X P w g 0 := by
  let U := longitudinal r.A r.W r.Z p
  have lim : P = r.A + r.a • U := r.fixed_position c.fixed
  have blend : X ((1-p) • r.W + p • r.Z - P) = 0 := by
    have e : r.A + U = (1-p) • r.W + p • r.Z := add_sub_cancel _ _
    change X U = 0 at ax
    rw [← e,lim]
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ax,mul_zero,add_zero,sub_self]
  have apart : X (r.Z-r.W) ≠ 0 := by
    intro e
    unfold area at hd
    rw [ax,zero_mul,sub_zero] at hd
    cases rev <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,map_neg,e,neg_zero,
      mul_zero,lt_self_iff_false] at hd
  obtain ⟨⟨_,⟨w,hw,rfl⟩,neg⟩,_,⟨g,hg,rfl⟩,pos⟩ :=
    straddle_of_blend c.rear.rear c.rear.tip c.hp c.hs blend apart
  have sub : uIcc w g ⊆ uIcc (u 2) (u 3) := uIcc_subset_uIcc hw hg
  exact ⟨w,g,sub,mem_uIoo_of_lt neg pos,fun f hf =>
    c.behind hl ax hd _ ⟨f,sub hf,rfl⟩⟩

theorem Coherent.shrinking_signs (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (lim : K.curve (u 1) ∈ A.J) :
    ∀ᶠ i in atTop, K.curve (v i 1) ∈ A.J →
      ∀ q ∈ uIcc (u 1) (v i 1), ∀ F ∈ K.curve '' uIcc (u 2) (u 3),
      ∃ f, K.curve f = F ∧ SignedFive K E.H E.d ![v i 0,q,f,v i 4,v i 5] := by
  have head (i) : K.curve (v i 0) ∈ A.I := by rw [c.a]; exact c.anchors _
  have out (i) := A.pin.left.outside A.pin.right mix.distinct (head i)
  have left : K.curve (u 0) ≠ K.curve (u 1) := by
    have h := A.left_closed.mem_of_tendsto
      ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 0)) (Eventually.of_forall head)
    exact fun e => A.pin.left.outside A.pin.right mix.distinct h (e.symm ▸ lim)
  have eq {Y : Space} (h : Y ∈ A.P) : E.H Y = E.d := by
    rw [E.plane] at h
    exact h
  filter_upwards [shrinking_order c.cv c.ord left c.rear.band ⟨_,c.rear.rear⟩
    A.pin.right (listed_closed A.pin.listed) lim out] with i pick hi q hq F hF
  obtain ⟨hqJ,lift⟩ := pick hi q hq
  obtain ⟨f,hf,ord⟩ := lift F hF
  have fin : K.curve f ∈ A.J := by rw [hf]; exact c.rear.band.inside hF
  have high : Access K E 1 (K.curve (v i 4)) := by
    rw [c.g]
    apply (c.danger _).resolve_left
    rw [← c.q]
    intro neg
    have low : ∃ᶠ s in 𝓝 (v i 1), E.H (K.curve s) < E.d := by
      simpa [access_curve,neg_sub,sub_pos] using neg
    obtain ⟨_,lt,le⟩ := (low.and_eventually (mix.near_J _ hi)).exists
    exact lt.not_ge le
  refine ⟨f,hf,mix.signed_five ord fin ?_ ?_ (Or.inr ⟨high,Or.inl (out i)⟩)⟩
  · intro j
    fin_cases j
    · exact eq (A.pin.left.on_plane (head i))
    · exact eq (A.pin.right.on_plane hqJ)
    · exact eq (A.pin.right.on_plane fin)
    · change E.H (K.curve (v i 4)) = E.d
      rw [c.g]
      exact eq (c.on _).2
    · change E.H (K.curve (v i 5)) = E.d
      rw [c.t]
      exact eq c.planeP
  change Access K E 1 (K.curve (v i 5))
  rw [c.t]
  exact c.pos

end
end Tame.Ray.Box.Mixed.Sweep
