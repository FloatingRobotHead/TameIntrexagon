module

public import MarkerPerturb

@[expose] public section

/-!
# Choosing marker heights when the tip starts at zero relative height

The three rates at the planar frame points may be changed by small
positive factors. Moving the factors in the weighted direction of the
rates themselves changes the tip coefficient at a strictly positive
speed, even if some rates vanish. Both orders of the marker are therefore
possible while preserving the available sides at all four contacts.
-/

namespace Tame.Triangle
open Filter Topology
noncomputable section

def rate (e f g : ℝ) (v : Coeff) := v.2.1*g + v.2.2.1*f - v.2.2.2*e

def Available (h : ℝ → ℝ) (d i e : ℝ) : Prop :=
  e ≠ 0 → ∃ᶠ x in 𝓝 i, 0 < (h x-d)*e

theorem Available.scale {h : ℝ → ℝ} {d i e a : ℝ}
    (H : Available h d i e) (ha : 0 < a) : Available h d i (e*a) := by
  intro ne
  exact (H (left_ne_zero_of_mul ne)).mono fun x hx => by
    rw [←mul_assoc]
    exact mul_pos hx ha

private def strictRates (v d : Coeff) (x y : ℝ) : Prop :=
  0 < x ∧ x*d.2.1 > y*v.2.1 ∧ x*d.2.2.1 > y*v.2.2.1 ∧ x*d.2.2.2 > y*v.2.2.2

private theorem strict_open :
    IsOpen {q : ℝ × ℝ × Coeff × Coeff | strictRates q.2.2.1 q.2.2.2 q.1 q.2.1} := by
  simp only [strictRates, gt_iff_lt, Set.setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

private theorem near_order {v d : Coeff} {e f g u : ℝ} (before : Bool)
    (core : markerCore v d) (sep : strictRates v d (rate e f g v) (rate e f g d-u))
    (side : if before then 0 < rate e f g d-u else rate e f g d-u < 0) :
    ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d), ∀ ε : ℝ, 0 < ε →
      p.1.1 = ε * rate e f g p.1 → p.2.1 = ε * (rate e f g p.2-u) →
      0 < p.1.1 ∧ (if before then Model.Ordered (cols p.1 p.2)
        else Model.Ordered (cols (swapV p.1) (swapD p.1 p.2))) := by
  have h := tendsto_id (x := 𝓝 (v,d))
  have c : Continuous (rate e f g) := by unfold rate; fun_prop
  have cx := (c.tendsto _).comp h.fst_nhds
  have cy := ((c.tendsto _).comp h.snd_nhds).sub_const u
  have sc : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      strictRates p.1 p.2 (rate e f g p.1) (rate e f g p.2-u) :=
    (cx.prodMk_nhds (cy.prodMk_nhds h)) (strict_open.mem_nhds sep)
  have ss : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      if before then 0 < rate e f g p.2-u else rate e f g p.2-u < 0 := by
    cases before
    · exact cy.eventually_lt_const side
    · exact cy.eventually_const_lt side
  have co : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d), markerCore p.1 p.2 := core_open.mem_nhds core
  filter_upwards [sc,ss,co] with p strict direction co' ε he eqv eqd
  obtain ⟨hv,hd,minors⟩ := co'
  obtain ⟨pos,hz,hw,ha⟩ := strict
  have pv : 0 < p.1.1 := by rw [eqv]; exact mul_pos he pos
  refine ⟨pv,?_⟩
  cases before
  · exact swap_order pv (by rw [eqd]; exact mul_neg_of_pos_of_neg he direction) hv hd minors
  · have lift {x y : ℝ} (lt : (rate e f g p.2-u)*x < rate e f g p.1*y) :
        p.2.1*x < p.1.1*y := by
      rw [eqv,eqd,mul_assoc,mul_assoc]
      exact mul_lt_mul_of_pos_left lt he
    exact direct_order pv (by rw [eqd]; exact mul_pos he direction) hv hd minors
      ⟨lift hz,lift hw,lift ha⟩

private theorem tiny_step {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x)
    (before : Bool) : ∃ x, P x ∧ if before then 0 < x else x < 0 := by
  cases before
  · exact ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and self_mem_nhdsWithin).exists
  · exact ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists

private theorem speed_pos {a z w e f g : ℝ} {v : Coeff}
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (good : 0 < rate e f g v) :
    0 < (a*e)^2 + (w*f)^2 + (z*g)^2 := by
  by_cases he : e = 0
  · by_cases hf : f = 0
    · have hg : g ≠ 0 := by intro h; simp [rate,he,hf,h] at good
      exact add_pos_of_nonneg_of_pos (by positivity)
        (sq_pos_of_ne_zero (mul_ne_zero hz.ne' hg))
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hw.ne' hf)))
        (sq_nonneg _)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ha.ne' he)) (sq_nonneg _))
      (sq_nonneg _)

theorem rates_near {a z w t l m e f g u : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t) (hl : 0 < l) (hm : 0 < m)
    (zero : rate e f g (nomD a z w) = u)
    (good : 0 < rate e f g (nomV a z w 0 t l m)) (before : Bool) :
    ∃ E F G U : ℝ, (∀ h : ℝ → ℝ, ∀ d i j k b : ℝ,
      Available h d i e → Available h d j f → Available h d k g → Available h d b u →
      Available h d i E ∧ Available h d j F ∧ Available h d k G ∧ Available h d b U) ∧
      ∀ᶠ p : Coeff × Coeff in 𝓝 (nomV a z w 0 t l m,nomD a z w),
        ∀ ε : ℝ, 0 < ε → p.1.1 = ε * rate E F G p.1 →
          p.2.1 = ε * (rate E F G p.2 - U) → 0 < p.1.1 ∧
            (if before then Model.Ordered (cols p.1 p.2)
             else Model.Ordered (cols (swapV p.1) (swapD p.1 p.2))) := by
  let v := nomV a z w 0 t l m
  let d := nomD a z w
  let E (x : ℝ) := e * (1 - x*(a*e))
  let F (x : ℝ) := f * (1 + x*(w*f))
  let G (x : ℝ) := g * (1 + x*(z*g))
  have core : markerCore v d := nominal_core ha hz hw ht hl hm
  have initial : strictRates v d (rate e f g v) 0 := by
    obtain ⟨dz,dw,da⟩ := core.2.1
    exact ⟨good,by simpa using mul_pos good dz,by simpa using mul_pos good dw,
      by simpa using mul_pos good da⟩
  have cx (c : Coeff) : Continuous (fun x => rate (E x) (F x) (G x) c) := by
    unfold rate E F G
    fun_prop
  have init : strictRates v d (rate (E 0) (F 0) (G 0) v) (rate (E 0) (F 0) (G 0) d-u) := by
    change rate e f g d = u at zero
    simpa [E,F,G,zero] using initial
  have sep : ∀ᶠ x in 𝓝 (0 : ℝ),
      strictRates v d (rate (E x) (F x) (G x) v) (rate (E x) (F x) (G x) d-u) :=
    ((cx v |>.tendsto 0).prodMk_nhds
      (((cx d |>.tendsto 0).sub_const u).prodMk_nhds (tendsto_const_nhds (x := (v,d)))))
        (strict_open.mem_nhds init)
  have pos (k : ℝ) : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + x*k :=
    (show Continuous (fun x : ℝ => 1 + x*k) by fun_prop).continuousAt.eventually_const_lt
      (by norm_num)
  have pe : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 - x*(a*e) := by
    simpa only [mul_neg,sub_eq_add_neg] using pos (-(a*e))
  obtain ⟨x,⟨ex,fx,gx,sx⟩,sign⟩ :=
    tiny_step (pe.and ((pos (w*f)).and ((pos (z*g)).and sep))) before
  refine ⟨E x,F x,G x,u,fun _ _ _ _ _ _ i j k b =>
    ⟨i.scale ex,j.scale fx,k.scale gx,b⟩, near_order before core sx ?_⟩
  have speed := speed_pos ha hz hw good
  have dif : rate (E x) (F x) (G x) d - u = x*((a*e)^2+(w*f)^2+(z*g)^2) := by
    rw [← zero]
    simp only [E,F,G,rate,d,nomD]
    ring
  rw [dif]
  cases before
  · exact mul_neg_of_neg_of_pos sign speed
  · exact mul_pos sign speed

end
end Tame.Triangle
