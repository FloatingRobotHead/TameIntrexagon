module

public import SweepTripleSlopes
public import Tame.ColorPair

@[expose] public section

/-!
# The rear crossing persists on a compact connected part of the curve

A transverse sign change supplies a zero for each nearby line through Y
and G. Compactness keeps *every* such zero behind Y, even for an infinite
contact set. The auxiliary section can be a subarc of the limiting rear
arc or a smaller compact neighborhood with points on both sides.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section
variable {C : Set Space} {P G₀ : Space} {l x : Space →ₗ[ℝ] ℝ}

theorem crossing_near (cc : IsCompact C) (conn : IsPreconnected C)
    (straddle : (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)))
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (axis : x (G₀-P) = 0) (ahead : 0 < l (G₀-P)) :
    ∀ᶠ q : Space × Space in 𝓝 (P,G₀), ∃ F ∈ C,
      x (F-q.1) * l (q.2-q.1) = l (F-q.1) * x (q.2-q.1) ∧ l (F-P) < l (q.1-P) := by
  obtain ⟨⟨A,ha,neg⟩,⟨B,hb,pos⟩⟩ := straddle
  let f (z : Space × Space × Space) :=
    x (z.1-z.2.1) * l (z.2.2-z.2.1) - l (z.1-z.2.1) * x (z.2.2-z.2.1)
  have cl := l.continuous_of_finiteDimensional
  have cx := x.continuous_of_finiteDimensional
  have cf : Continuous f := by
    have u : Continuous (fun z : Space × Space × Space => z.1-z.2.1) :=
      continuous_fst.sub continuous_snd.fst
    have v : Continuous (fun z : Space × Space × Space => z.2.2-z.2.1) :=
      continuous_snd.snd.sub continuous_snd.fst
    exact ((cx.comp u).mul (cl.comp v)).sub ((cl.comp u).mul (cx.comp v))
  have atAxis (F : Space) : f (F,P,G₀) = x (F-P) * l (G₀-P) := by
    simp only [f,axis,mul_zero,sub_zero]
  let N : Set (Space × Space × Space) := {z | f z ≠ 0 ∨ l (z.1-P) < l (z.2.1-P)}
  have op : IsOpen N :=
    (isClosed_eq cf continuous_const).isOpen_compl.union
      (isOpen_lt (cl.comp (continuous_fst.sub continuous_const))
        (cl.comp (continuous_snd.fst.sub continuous_const)))
  have sub : C ×ˢ ({(P,G₀)} : Set (Space × Space)) ⊆ N := by
    rintro ⟨F,q⟩ ⟨mem,eq⟩
    change q = (P,G₀) at eq
    subst q
    refine or_iff_not_imp_left.mpr fun hz => ?_
    have zero : f (F,P,G₀) = 0 := not_not.mp hz
    rw [atAxis] at zero
    simpa only [sub_self,map_zero] using
      (show l (F-P) < l (P-P) by
        rw [sub_self,map_zero]
        exact behind F mem ((mul_eq_zero.mp zero).resolve_right ahead.ne'))
  obtain ⟨U,V,_,vo,u,v,good⟩ := generalized_tube_lemma cc isCompact_singleton op sub
  have point (F : Space) : Continuous (fun q : Space × Space => f (F,q)) :=
    cf.comp (continuous_const.prodMk continuous_id)
  have lo : f (A,P,G₀) < 0 := by rw [atAxis]; exact mul_neg_of_neg_of_pos neg ahead
  have hi : 0 < f (B,P,G₀) := by rw [atAxis]; exact mul_pos pos ahead
  filter_upwards [vo.eventually_mem (v (mem_singleton _)),
    ((point A).tendsto (P,G₀)).eventually_lt_const lo,
    ((point B).tendsto (P,G₀)).eventually_const_lt hi] with q hq a b
  have cut : Continuous (fun F : Space => f (F,q)) := cf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨F,hF,eq⟩ := conn.intermediate_value ha hb cut.continuousOn
    (show 0 ∈ Icc (f (A,q)) (f (B,q)) from ⟨a.le,b.le⟩)
  exact ⟨F,hF,sub_eq_zero.mp eq,(good (a := (F,q)) ⟨u hF,hq⟩).resolve_left (not_not.mpr eq)⟩

/-- For a genuinely transverse limiting frame the two rear vertices
already give the required sign change. -/
theorem straddle_of_blend {W Z : Space} {p : ℝ} (hw : W ∈ C) (hz : Z ∈ C)
    (hp : 0 < p) (hs : p < 1) (blend : x ((1-p) • W + p • Z - P) = 0)
    (off : x (Z-W) ≠ 0) :
    (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)) := by
  have a : x (W-P) = -p * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  have b : x (Z-P) = (1-p) * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  rcases off.lt_or_gt with h|h
  · exact ⟨⟨Z,hz,b.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hs) h)⟩,
      ⟨W,hw,a.symm ▸ mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) h⟩⟩
  exact ⟨⟨W,hw,a.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) h)⟩,
    ⟨Z,hz,b.symm ▸ mul_pos (sub_pos.mpr hs) h⟩⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
