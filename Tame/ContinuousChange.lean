module

public import Tame.ChangedRay

@[expose] public section

/-!
# Continuity and exact stations of the switched ray
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type*} [TopologicalSpace X] {A U W Z u : X → Space}
    {k m r p μ : X → ℝ} {e : X → Point} {δ σ : ℝ}

theorem vector_cont (a : Continuous A) (b : Continuous U) (c : Continuous W)
    (hk : Continuous k) : Continuous (fun x => vector (A x) (U x) (W x) (k x)) :=
  c.sub (((continuous_const.sub hk).smul a).add (hk.smul b))

theorem ahead_cont (a : Continuous A) (b : Continuous U) (c : Continuous W)
    (d : Continuous u) (hk : Continuous k) :
    Continuous (fun x => ahead (A x) (U x) (W x) (u x) (k x)) :=
  (vector_cont a b c hk).inner d

theorem sample_cont (hd : 0 < δ) (a : Continuous A) (b : Continuous U)
    (c : Continuous W) (d : Continuous Z) (hk : Continuous k) (hm : Continuous m)
    (hr : Continuous r) (hp : Continuous p) (hμ : Continuous μ) (he : Continuous e) :
    Continuous (fun x => sample δ (A x) (U x) (W x) (Z x) (k x) (m x) (r x) (p x) (μ x) (e x)) := by
  have hs : Continuous (fun x => station δ (A x) (U x) (W x) (k x) (r x)) :=
    continuous_const.add (hr.div (continuous_const.max (vector_cont a b c hk).norm)
      (fun _ => (lt_of_lt_of_le hd (le_max_left _ _)).ne'))
  let q (x : X) := model (k x) (m x) (μ x) (station δ (A x) (U x) (W x) (k x) (r x)) + e x
  have hq : Continuous q :=
    (hs.prodMk ((hm.mul ((hμ.mul hs).sub ((hμ.mul (hs.sub continuous_const)).div_const _))).prodMk
      (((continuous_const.mul hk).sub continuous_const).mul (hs.sub continuous_const)))).add he
  simp only [sample,frameMap_apply]
  have mid := (a.add b).const_smul (1/2 : ℝ)
  exact mid.add (((hq.fst.smul ((((continuous_const.sub hp).smul c).add (hp.smul d)).sub mid)).add
    (hq.snd.fst.smul (d.sub c))).add (hq.snd.snd.smul ((a.sub b).const_smul (1/2 : ℝ))))

theorem change_cont (hd : 0 < δ) (σ : ℝ) (a : Continuous A) (b : Continuous U)
    (c : Continuous W) (d : Continuous Z) (du : Continuous u) (hk : Continuous k) (hm : Continuous m)
    (hr : Continuous r) (hp : Continuous p) (hμ : Continuous μ) (he : Continuous e) :
    Continuous (fun x => change δ σ (A x) (U x) (W x) (Z x) (u x) (k x) (m x)
      (r x) (p x) (μ x) (e x)) := by
  have st := c.add (hr.smul du)
  have v := (sample_cont hd a b c d hk hm hr hp hμ he).sub st
  have sw {f : X → ℝ} (h : Continuous f) : Continuous (fun x => switch (f x)) :=
    continuous_const.max (continuous_const.min h)
  have ha := ahead_cont a b c du hk
  exact st.add (((sw ((ha.div_const δ).sub continuous_const)).mul
    (sw (continuous_const.sub (v.norm.div_const σ)))).smul v)

theorem ahead_le (A U W u : Space) (k : ℝ) (unit : ‖u‖ = 1) :
    ahead A U W u k ≤ ‖vector A U W k‖ := by
  simpa only [ahead,unit,mul_one] using real_inner_le_norm (vector A U W k) u

theorem station_exact {A U W u : Space} {k : ℝ} (r : ℝ) (unit : ‖u‖ = 1)
    (h : δ ≤ ahead A U W u k) :
    station δ A U W k r = 1 + r / ‖vector A U W k‖ := by
  rw [station,max_eq_right (h.trans (ahead_le _ _ _ _ _ unit))]

theorem increase_cont {K : Knot} {l : X → LineParam} {a h : X → ℝ}
    (cl : Continuous l) (ca : Continuous a) (ch : Continuous h) :
    Continuous (fun x => increase K (l x) (a x) (h x)) := by
  have c := (line_normalization K).2
  have d := c.comp (cl.prodMk (ca.add ch))
  have e' := c.comp (cl.prodMk ca)
  exact d.sub e'

end
end Tame.Ray.Split
