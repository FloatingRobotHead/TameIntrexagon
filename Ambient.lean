module
public import WeakSakuma
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Shrinking the boundary of a disk inside a coordinate neighborhood

A compactly supported family on the coordinate space descends through an
open embedding. Both directions of the ambient homeomorphisms are jointly
continuous. The radial formula rounds the square while shrinking it.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

/-- An ambient isotopy, requiring joint continuity in both directions. -/
def AmbientIsotopic (S T : Set R3) : Prop :=
  ∃ H : I → R3 ≃ₜ R3, Continuous (fun z : I × R3 => H z.1 z.2) ∧
    Continuous (fun z : I × R3 => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧ (H 1) '' S = T

/-- The unit circle in the horizontal plane. -/
def roundCircle : Set R3 := {x | x.1^2 + x.2.1^2 = 1 ∧ x.2.2 = 0}

/-- The boundary of the horizontal square. -/
def flatSquare : Set R3 := {x | ‖x‖ = 1 ∧ x.2.2 = 0}

namespace Ambient

/-- The spherical correction is nonnegative and homogeneous. -/
def delta (x : R3) := max 0 (‖Complex.mk x.1 x.2.1‖ - ‖x‖)

theorem delta_cont : Continuous delta := by
  unfold delta
  simp_rw [Complex.norm_def, Complex.normSq_mk]
  fun_prop

theorem delta_nonneg (x : R3) : 0 ≤ delta x := le_max_left _ _

theorem delta_smul {a : ℝ} (ha : 0 ≤ a) (x : R3) : delta (a • x) = a * delta x := by
  have e : Complex.mk (a • x).1 (a • x).2.1 = a • Complex.mk x.1 x.2.1 := by
    apply Complex.ext <;> simp
  unfold delta
  rw [e, norm_smul, norm_smul, Real.norm_of_nonneg ha, mul_max_of_nonneg _ _ ha,
    mul_zero, mul_sub]

def inner (r : ℝ) (t : I) (x : R3) := (1 - t.val) + t.val * r / (1 + delta x)
def outer (x : R3) := min 1 (max 0 (‖x‖ - 1))
def factor (r : ℝ) (t : I) (x : R3) := max (inner r t x) (outer x)
def radial (r : ℝ) (t : I) (x : R3) := factor r t x • x

theorem inner_pos {r : ℝ} (hr : 0 < r) (t : I) (x : R3) : 0 < inner r t x := by
  have h := t.property.1
  have h' := t.property.2
  have g := delta_nonneg x
  unfold inner
  rcases eq_or_lt_of_le h with hz | hz
  · simp [← hz]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h') (by positivity)

theorem factor_pos {r : ℝ} (hr : 0 < r) (t : I) (x : R3) : 0 < factor r t x :=
  lt_max_of_lt_left (inner_pos hr t x)

theorem inner_le {r : ℝ} (hr : r ≤ 1) (t : I) (x : R3) : inner r t x ≤ 1 := by
  have h := t.property.1
  have g := delta_nonneg x
  suffices t.val * r / (1 + delta x) ≤ t.val by unfold inner; linarith
  rw [div_le_iff₀ (by positivity : 0 < 1 + delta x)]
  exact mul_le_mul_of_nonneg_left (by linarith) h

theorem radial_cont (r : ℝ) : Continuous (fun p : I × R3 => radial r p.1 p.2) := by
  have f : Continuous (fun p : I × R3 => 1 + delta p.2) :=
    continuous_const.add (delta_cont.comp continuous_snd)
  have g : Continuous (fun p : I × R3 => inner r p.1 p.2) :=
    (continuous_const.sub continuous_fst.subtype_val).add
      ((continuous_fst.subtype_val.mul continuous_const).div f
        (fun x => ne_of_gt (by linarith [delta_nonneg x.2])))
  have o : Continuous outer := by unfold outer; fun_prop
  exact (g.max (o.comp continuous_snd)).smul continuous_snd

theorem radial_zero (r : ℝ) (x : R3) : radial r 0 x = x := by
  have h : outer x ≤ 1 := min_le_left _ _
  simp [radial,factor,inner,max_eq_left h]

theorem radial_fixed {r : ℝ} (hr : r ≤ 1) (t : I) {x : R3} (hx : 2 ≤ ‖x‖) :
    radial r t x = x := by
  have e : outer x = 1 := min_eq_left (le_max_of_le_right (by linarith))
  rw [radial,factor,e,max_eq_right (inner_le hr _ _),one_smul]

theorem inner_lt {r a : ℝ} (hr : 0 < r) (ha : 1 < a) (t : I) (x : R3) :
    inner r t x < inner r t (a • x) * a := by
  have h := t.property.1
  have h' := t.property.2
  have n := delta_nonneg x
  have ha' : 0 ≤ a := by linarith
  rw [inner,inner,delta_smul ha',add_mul]
  rcases eq_or_lt_of_le h with hz | hz
  · simpa [← hz] using ha
  apply add_lt_add_of_le_of_lt (le_mul_of_one_le_right (sub_nonneg.mpr h') ha.le)
  rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hz hr) (sub_pos.mpr ha)]

theorem factor_lt {r a : ℝ} (hr : 0 < r) (ha : 1 < a) (t : I) (x : R3) :
    factor r t x < factor r t (a • x) * a := by
  have h : outer x ≤ outer (a • x) := by
    unfold outer
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ a)]
    exact min_le_min le_rfl (max_le_max le_rfl
      (sub_le_sub (le_mul_of_one_le_left (norm_nonneg _) ha.le) le_rfl))
  apply max_lt
  · exact lt_of_lt_of_le (inner_lt hr ha t x)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  exact lt_of_le_of_lt (h.trans (le_max_right _ _))
    (lt_mul_of_one_lt_right (factor_pos hr _ _) ha)

theorem factor_not_lt {r : ℝ} (hr : 0 < r) {t : I} {x y : R3}
    (h : radial r t x = radial r t y) : ¬ factor r t y < factor r t x := by
  intro hl
  have hy := factor_pos hr t y
  let a := factor r t x / factor r t y
  have ha : 1 < a := (one_lt_div hy).mpr hl
  have ey : a • x = y := by
    unfold a
    rw [div_eq_inv_mul,mul_smul,← radial,h,radial,inv_smul_smul₀ hy.ne']
  have k := factor_lt hr ha t x
  rw [ey,show a = _ from rfl,mul_div_cancel₀ _ hy.ne'] at k
  exact lt_irrefl _ k

theorem radial_inj {r : ℝ} (hr : 0 < r) (t : I) : Injective (radial r t) := by
  intro x y eq
  have k : factor r t x = factor r t y :=
    le_antisymm (not_lt.mp (factor_not_lt hr eq)) (not_lt.mp (factor_not_lt hr eq.symm))
  unfold radial at eq
  rw [k] at eq
  have g := (factor_pos hr t y).ne'
  simpa [inv_smul_smul₀ g] using congrArg (fun z => (factor r t y)⁻¹ • z) eq

theorem radial_surj {r : ℝ} (hr : r ≤ 1) (t : I) : Surjective (radial r t) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0,by simp [radial,hy]⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let b := max 1 (2/‖y‖)
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : 0 ≤ b := by linarith
  have hby : 2 ≤ ‖b • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hb']
    exact (div_le_iff₀ hn).mp (le_max_right _ _)
  let f := fun a : ℝ => factor r t (a • y) * a
  have cf : Continuous f := by
    unfold f factor inner outer
    have cd := delta_cont.comp (show Continuous fun a : ℝ => a • y by fun_prop)
    have n : ∀ a : ℝ, 1 + delta (a • y) ≠ 0 :=
      fun a => ne_of_gt (by linarith [delta_nonneg (a • y)])
    exact ((continuous_const.add (continuous_const.div (continuous_const.add cd) n)).max
      (by fun_prop)).mul continuous_id
  have he : outer (b • y) = 1 := min_eq_left (le_max_of_le_right (by linarith))
  have k : 1 ∈ Icc (f 0) (f b) := by
    simp [f,factor,he,max_eq_right (inner_le hr t (b • y)),hb]
  obtain ⟨a,_,e⟩ := intermediate_value_Icc hb' cf.continuousOn k
  exact ⟨a • y,by rw [radial,smul_smul,show factor r t (a • y) * a = 1 from e,one_smul]⟩

/-- Continuity and closedness from a compact parameterization of the
moving part of the graph, with a closed fixed part. -/
theorem graph_cover {E : Type*} [TopologicalSpace E] [T2Space E]
    {A K : Set E} {f j v : E → E}
    (c : IsClosed A) (k : IsCompact K) (u : Continuous j) (w : Continuous v)
    (fixed : ∀ x ∈ A, f x = x) (eq : ∀ z, f (j z) = v z)
    (cover : ∀ x, x ∈ A ∨ x ∈ j '' K) :
    Continuous f ∧ IsClosedMap f := by
  constructor
  · apply continuous_iff_isClosed.mpr
    intro S hS
    have e : f ⁻¹' S = A ∩ S ∪ j '' (K ∩ v ⁻¹' S) := by
      ext x
      constructor
      · intro h
        change f x ∈ S at h
        rcases cover x with ha | ⟨z,hz,rfl⟩
        · exact Or.inl ⟨ha, (fixed x ha) ▸ h⟩
        exact Or.inr ⟨z,⟨hz,show v z ∈ S from (eq z) ▸ h⟩,rfl⟩
      · rintro (⟨ha,hs⟩ | ⟨z,⟨_,hs⟩,rfl⟩)
        · rw [mem_preimage,fixed _ ha]
          exact hs
        rw [mem_preimage,eq]
        exact hs
    rw [e]
    exact (c.inter hS).union ((k.inter_right (hS.preimage w)).image u).isClosed
  intro S hS
  have e : f '' S = A ∩ S ∪ v '' (K ∩ j ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases cover y with ha | ⟨z,hz,rfl⟩
      · rw [fixed _ ha]
        exact Or.inl ⟨ha,hy⟩
      exact Or.inr ⟨z,⟨hz,hy⟩,(eq z).symm⟩
    rintro (⟨ha,hs⟩ | ⟨z,⟨_,hs⟩,rfl⟩)
    · exact ⟨_,hs,fixed _ ha⟩
    exact ⟨j z,hs,eq z⟩
  rw [e]
  exact (c.inter hS).union ((k.inter_right (hS.preimage u)).image w).isClosed

def push (J : R3 → R3) (r : ℝ) (t : I) : R3 → R3 :=
  extend J (J ∘ radial r t) id

variable {J : R3 → R3} {r : ℝ}

theorem push_inside (hJ : IsOpenEmbedding J) (r : ℝ) (t : I) (x : R3) :
    push J r t (J x) = J (radial r t x) :=
  hJ.injective.extend_apply _ _ _

theorem push_outside (r : ℝ) (t : I) {x : R3} (hx : x ∉ range J) :
    push J r t x = x := extend_apply' _ _ _ hx

theorem push_zero (hJ : IsOpenEmbedding J) (r : ℝ) (x : R3) : push J r 0 x = x := by
  by_cases h : x ∈ range J
  · obtain ⟨z,rfl⟩ := h
    rw [push_inside hJ,radial_zero]
  exact push_outside _ _ h

theorem push_bij (hJ : IsOpenEmbedding J) (hr : 0 < r) (h1 : r ≤ 1) (t : I) :
    Bijective (push J r t) := by
  constructor
  · intro x y e
    by_cases hx : x ∈ range J
    · obtain ⟨u,rfl⟩ := hx
      rw [push_inside hJ] at e
      by_cases hy : y ∈ range J
      · obtain ⟨v,rfl⟩ := hy
        rw [push_inside hJ] at e
        exact congrArg J (radial_inj hr t (hJ.injective e))
      rw [push_outside _ _ hy] at e
      exact (hy ⟨_,e⟩).elim
    rw [push_outside _ _ hx] at e
    by_cases hy : y ∈ range J
    · obtain ⟨v,rfl⟩ := hy
      rw [push_inside hJ] at e
      exact (hx ⟨_,e.symm⟩).elim
    rw [push_outside _ _ hy] at e
    exact e
  intro y
  by_cases hy : y ∈ range J
  · obtain ⟨v,rfl⟩ := hy
    obtain ⟨u,rfl⟩ := radial_surj h1 t v
    exact ⟨_,push_inside hJ _ _ _⟩
  exact ⟨_,push_outside _ _ hy⟩

theorem push_product (hJ : IsOpenEmbedding J) (h1 : r ≤ 1) :
    Continuous (fun p : I × R3 => (p.1,push J r p.1 p.2)) ∧
      IsClosedMap (fun p : I × R3 => (p.1,push J r p.1 p.2)) := by
  let A := ((univ : Set I) ×ˢ (J '' Metric.ball 0 2))ᶜ
  let K := (univ : Set I) ×ˢ Metric.closedBall (0 : R3) 2
  let j := fun p : I × R3 => (p.1,J p.2)
  let v := fun p : I × R3 => (p.1,J (radial r p.1 p.2))
  have c : IsClosed A :=
    (isOpen_univ.prod (hJ.isOpenMap _ Metric.isOpen_ball)).isClosed_compl
  have k : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have cj : Continuous j := continuous_fst.prodMk (hJ.continuous.comp continuous_snd)
  have cv : Continuous v := continuous_fst.prodMk (hJ.continuous.comp (radial_cont r))
  refine graph_cover c k cj cv ?_ ?_ ?_
  · rintro ⟨t,y⟩ h
    refine Prod.ext rfl ?_
    change push J r t y = y
    by_cases hy : y ∈ range J
    · obtain ⟨z,rfl⟩ := hy
      have hn : 2 ≤ ‖z‖ := by
        apply le_of_not_gt
        intro lt
        exact h ⟨mem_univ t,z,by simpa using lt,rfl⟩
      rw [push_inside hJ,radial_fixed h1 _ hn]
    exact push_outside _ _ hy
  · exact fun p => Prod.ext rfl (push_inside hJ _ _ _)
  rintro ⟨t,y⟩
  by_cases m : y ∈ J '' Metric.ball 0 2
  · obtain ⟨x,hx,rfl⟩ := m
    exact Or.inr ⟨(t,x),⟨mem_univ _,Metric.ball_subset_closedBall hx⟩,rfl⟩
  exact Or.inl (fun h => m h.2)

def move (hJ : IsOpenEmbedding J) (hr : 0 < r) (h1 : r ≤ 1) (t : I) : R3 ≃ R3 :=
  Equiv.ofBijective _ (push_bij hJ hr h1 t)

theorem move_cont (hJ : IsOpenEmbedding J) (hr : 0 < r) (h1 : r ≤ 1) :
    Continuous (fun p : I × R3 => move hJ hr h1 p.1 p.2) ∧
    Continuous (fun p : I × R3 => (move hJ hr h1 p.1).symm p.2) := by
  have h := push_product hJ h1
  refine ⟨h.1.snd,?_⟩
  suffices Continuous (fun p : I × R3 => (p.1,(move hJ hr h1 p.1).symm p.2)) from this.snd
  apply continuous_iff_isClosed.mpr
  intro S hS
  convert h.2 S hS using 1
  ext ⟨t,x⟩
  constructor
  · intro e
    exact ⟨(t,(move hJ hr h1 t).symm x),e,Prod.ext rfl ((move hJ hr h1 t).apply_symm_apply x)⟩
  rintro ⟨⟨s,y⟩,hy,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  change (s,(move hJ hr h1 s).symm (move hJ hr h1 s y)) ∈ S
  rwa [Equiv.symm_apply_apply]

def length (x : R3) := ‖Complex.mk x.1 x.2.1‖

theorem length_smul {a : ℝ} (ha : 0 ≤ a) (x : R3) : length (a • x) = a * length x := by
  have e : Complex.mk (a • x).1 (a • x).2.1 = a • Complex.mk x.1 x.2.1 := by
    apply Complex.ext <;> simp
  unfold length
  rw [e, norm_smul, Real.norm_of_nonneg ha]

theorem plane_le {x : R3} (h : x.2.2 = 0) : ‖x‖ ≤ length x := by
  rw [Prod.norm_def,Prod.norm_def,h,norm_zero]
  let z := Complex.mk x.1 x.2.1
  exact max_le (Complex.abs_re_le_norm z) (max_le (Complex.abs_im_le_norm z) (norm_nonneg z))

theorem is_round {x : R3} : x ∈ roundCircle ↔ length x = 1 ∧ x.2.2 = 0 := by
  have hs : x.1^2 + x.2.1^2 = length x ^ 2 := by
    rw [length, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pow_two]
  have n : 0 ≤ length x := norm_nonneg _
  change x.1 ^ 2 + x.2.1 ^ 2 = 1 ∧ _ ↔ _
  rw [hs]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> nlinarith)

theorem radial_boundary (hr : 0 < r) {x : R3} (h : x ∈ flatSquare) :
    radial r 1 x = r • ((length x)⁻¹ • x) := by
  have g := plane_le h.2
  have e : delta x = length x - 1 := by
    change max 0 (length x - ‖x‖) = _
    rw [max_eq_right (sub_nonneg.mpr g),h.1]
  have o : outer x = 0 := by simp [outer,h.1]
  have a : 1 + delta x = length x := by rw [e]; ring
  rw [radial,factor,o,max_eq_left (inner_pos hr 1 x).le,inner,a]
  simp [div_eq_mul_inv,mul_smul]

theorem radial_image (hr : 0 < r) :
    radial r 1 '' flatSquare = (fun x => r • x) '' roundCircle := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    have hpos : 0 < length x := lt_of_lt_of_le (by linarith [h.1]) (plane_le h.2)
    refine ⟨(length x)⁻¹ • x,is_round.mpr ⟨?_,?_⟩,(radial_boundary hr h).symm⟩
    · rw [length_smul (by positivity),inv_mul_cancel₀ hpos.ne']
    simp [h.2]
  rintro ⟨x,h,rfl⟩
  have he := is_round.mp h
  have hn : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro e
    subst x
    have h0 : ‖(0 : ℂ)‖ = 1 := he.1
    simp at h0
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ flatSquare := by
    refine ⟨?_,by simp [y,h.2]⟩
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  refine ⟨y,hy,?_⟩
  rw [radial_boundary hr hy]
  unfold y
  rw [length_smul (by positivity),he.1,mul_one,inv_inv,smul_inv_smul₀ hn.ne']

end Ambient

theorem AmbientIsotopic.of_equiv {S T : Set R3}
    (H : I → R3 ≃ R3)
    (c : Continuous (fun p : I × R3 => H p.1 p.2))
    (d : Continuous (fun p : I × R3 => (H p.1).symm p.2))
    (zero : ∀ x, H 0 x = x) (one : (H 1) '' S = T) : AmbientIsotopic S T := by
  let G := fun t : I => (⟨H t,c.comp (continuous_const.prodMk continuous_id),
    d.comp (continuous_const.prodMk continuous_id)⟩ : R3 ≃ₜ R3)
  exact ⟨G,c,d,zero,one⟩

theorem AmbientIsotopic.trans {S T U : Set R3} (h : AmbientIsotopic S T)
    (g : AmbientIsotopic T U) : AmbientIsotopic S U := by
  obtain ⟨H,c,d,z,o⟩ := h
  obtain ⟨G,a,b,y,p⟩ := g
  refine ⟨fun t => (H t).trans (G t), a.comp (continuous_fst.prodMk c),
    d.comp (continuous_fst.prodMk b),?_,?_⟩
  · intro x
    change G 0 (H 0 x) = x
    rw [z,y]
  rw [← p,← o,image_image]
  rfl

open Ambient

/-- A chart carries the square boundary ambiently to the chart image
of any concentric round circle of radius at most one. -/
theorem ambient_shrink {J : R3 → R3} (hJ : IsOpenEmbedding J)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) :
    AmbientIsotopic (J '' flatSquare) ((fun x => J (r • x)) '' roundCircle) := by
  obtain ⟨c,d⟩ := move_cont hJ hr h1
  refine AmbientIsotopic.of_equiv (move hJ hr h1) c d (push_zero hJ r) ?_
  change push J r 1 '' (J '' flatSquare) = _
  rw [image_image,show (fun x => push J r 1 (J x)) = J ∘ radial r 1 from
      funext (push_inside hJ r 1),image_comp,radial_image hr,image_image]

/-- A translation and positive rescaling, varied continuously from the identity. -/
theorem ambient_normalize (c : R3) {r : ℝ} (hr : 0 < r) (S : Set R3) :
    AmbientIsotopic ((fun x => c + r • x) '' S) S := by
  let k := fun t : I => 1 - t.val + t.val * r
  have hk : ∀ t, k t ≠ 0 := by
    intro t
    apply ne_of_gt
    unfold k
    rcases eq_or_lt_of_le t.property.1 with e | h
    · simp [← e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h hr)
  let H : I → R3 ≃ R3 := fun t =>
    { toFun := fun x => (k t)⁻¹ • (x - t.val • c)
      invFun := fun x => k t • x + t.val • c
      left_inv := fun x => by dsimp only; rw [smul_inv_smul₀ (hk t),sub_add_cancel]
      right_inv := fun x => by dsimp only; rw [add_sub_cancel_right,inv_smul_smul₀ (hk t)] }
  have ct : Continuous (fun p : I × R3 => p.1.val) := continuous_fst.subtype_val
  have ck : Continuous (fun p : I × R3 => k p.1) :=
    (continuous_const.sub ct).add (ct.mul continuous_const)
  refine AmbientIsotopic.of_equiv H
    ((ck.inv₀ (fun _ => hk _)).smul (continuous_snd.sub (ct.smul continuous_const)))
    ((ck.smul continuous_snd).add (ct.smul continuous_const)) ?_ ?_
  · intro x
    change (k 0)⁻¹ • (x - (0 : I).val • c) = x
    simp [k]
  rw [image_image]
  have e : (fun x => H 1 (c + r • x)) = id := by
    funext x
    change (k 1)⁻¹ • (c + r • x - (1 : I).val • c) = x
    simp [k,inv_smul_smul₀ hr.ne']
  rw [e,image_id]

/-- The boundary of a square in a chart normalized by a translation
on a sufficiently small planar disk is an ambient unknot. -/
theorem ambient_of_normalized_chart {J : R3 → R3} (hJ : IsOpenEmbedding J)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (c : R3)
    (flat : ∀ x : R3, x.2.2 = 0 → ‖x‖ ≤ r → J x = c + x) :
    AmbientIsotopic (J '' flatSquare) roundCircle := by
  have e : (fun x => J (r • x)) '' roundCircle = (fun x => c + r • x) '' roundCircle := by
    apply image_congr
    intro x hx
    apply flat
    · simp [hx.2]
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ((plane_le hx.2).trans_eq (is_round.mp hx).1)
  have p := ambient_shrink hJ hr h1
  rw [e] at p
  exact p.trans (ambient_normalize c hr roundCircle)

namespace Ambient

/-- A rank-one modification of the identity, interpolated through
invertible rank-one modifications. -/
def rankOne (f : R3 →ₗ[ℝ] ℝ) (w : R3) : R3 →ₗ[ℝ] R3 :=
  LinearMap.id + f.smulRight w

theorem rankOne_ambient (f : R3 →ₗ[ℝ] ℝ) (w : R3) (h : 0 < 1 + f w)
    (S : Set R3) : AmbientIsotopic S (rankOne f w '' S) := by
  let k := fun t : I => 1 + t.val * f w
  have hk : ∀ t, k t ≠ 0 := by
    intro t
    apply ne_of_gt
    unfold k
    rcases eq_or_lt_of_le t.property.1 with e | a
    · simp [← e]
    nlinarith [mul_pos a h,t.property.2]
  let H : I → R3 ≃ R3 := fun t =>
    { toFun := fun x => x + (t.val * f x) • w
      invFun := fun x => x - (t.val * f x / k t) • w
      left_inv := fun x => by
        dsimp only
        rw [map_add,map_smul,smul_eq_mul]
        have e : t.val * (f x + t.val * f x * f w) / k t = t.val * f x := by
          rw [div_eq_iff (hk t)]
          unfold k
          ring
        rw [e,add_sub_cancel_right]
      right_inv := fun x => by
        dsimp only
        rw [map_sub,map_smul,smul_eq_mul]
        have e : t.val * (f x - t.val * f x / k t * f w) = t.val * f x / k t := by
          have hn := hk t
          field_simp
          unfold k
          ring
        rw [e,sub_add_cancel] }
  have ct : Continuous (fun p : I × R3 => p.1.val) := continuous_fst.subtype_val
  have ck : Continuous (fun p : I × R3 => k p.1) := continuous_const.add (ct.mul continuous_const)
  have cf := f.continuous_of_finiteDimensional
  have c := ct.mul (cf.comp continuous_snd)
  refine AmbientIsotopic.of_equiv H
    (continuous_snd.add (c.smul continuous_const))
    (continuous_snd.sub ((c.div ck (fun _ => hk _)).smul continuous_const)) ?_ ?_
  · intro x
    change x + ((0 : I).val * f x) • w = x
    simp
  apply image_congr
  intro x _
  change x + ((1 : I).val * f x) • w = x + f x • w
  simp

theorem preserves_inj (L : R3 →ₗ[ℝ] R3)
    (g : ∀ S, AmbientIsotopic S (L '' S)) : Injective L := by
  intro x y h
  obtain ⟨H,_,_,_,e⟩ := g {x,y}
  have a : H 1 x ∈ L '' {x,y} := by rw [← e]; exact mem_image_of_mem _ (by simp)
  have b : H 1 y ∈ L '' {x,y} := by rw [← e]; exact mem_image_of_mem _ (by simp)
  simp [h] at a b
  exact (H 1).injective (a.trans b.symm)

theorem pivot (e u : R3) (f : R3 →ₗ[ℝ] ℝ) (he : f e = 1) (hu : f u ≠ 0) :
    ∃ (L : R3 →ₗ[ℝ] R3) (s : ℝ), s^2 = 1 ∧ L u = s • e ∧
      (∀ x, f x = 0 → L x = x) ∧ ∀ S, AmbientIsotopic S (L '' S) := by
  obtain ⟨s,hs,hq⟩ : ∃ s : ℝ, s^2 = 1 ∧ 0 < s / f u := by
    rcases lt_or_gt_of_ne hu with h | h
    · exact ⟨-1,by norm_num,div_pos_of_neg_of_neg (by norm_num) h⟩
    exact ⟨1,by norm_num,div_pos (by norm_num) h⟩
  let w := (f u)⁻¹ • (s • e - u)
  have hw : 0 < 1 + f w := by
    have z : 1 + f w = s / f u := by
      unfold w
      rw [map_smul,map_sub,map_smul,he,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    exact z.symm ▸ hq
  refine ⟨rankOne f w,s,hs,?_,?_,rankOne_ambient _ _ hw⟩
  · change u + f u • w = s • e
    unfold w
    rw [smul_inv_smul₀ hu, add_sub_cancel]
  intro x hx
  change x + f x • w = x
  rw [hx,zero_smul,add_zero]

def e₁ : R3 := (1,0,0)
def e₂ : R3 := (0,1,0)
def p₁ : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def p₂ : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def p₃ : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

theorem pivot₁ {u : R3} (hu : u ≠ 0) :
    ∃ f : R3 →ₗ[ℝ] ℝ, f e₁ = 1 ∧ f u ≠ 0 := by
  by_cases x : u.1 = 0
  · by_cases y : u.2.1 = 0
    · refine ⟨p₁ + p₃,by change (1:ℝ)+0=1; simp,?_⟩
      change u.1 + u.2.2 ≠ 0
      rw [x,zero_add]
      exact fun z => hu (Prod.ext x (Prod.ext y z))
    exact ⟨p₁ + p₂,by change (1:ℝ)+0=1; simp,by change u.1 + u.2.1 ≠ 0; rwa [x,zero_add]⟩
  exact ⟨p₁,rfl,x⟩

theorem pivot₂ {u : R3} (hu : ∀ a : ℝ, u ≠ a • e₁) :
    ∃ f : R3 →ₗ[ℝ] ℝ, f e₂ = 1 ∧ f e₁ = 0 ∧ f u ≠ 0 := by
  by_cases y : u.2.1 = 0
  · refine ⟨p₂ + p₃,by change (1:ℝ)+0=1; simp,by change (0:ℝ)+0=0; simp,?_⟩
    change u.2.1 + u.2.2 ≠ 0
    rw [y,zero_add]
    intro z
    apply hu u.1
    exact Prod.ext (by simp [e₁]) (Prod.ext (by simp [y,e₁]) (by simp [z,e₁]))
  exact ⟨p₂,rfl,rfl,y⟩

theorem reflected_circle {s t : ℝ} (hs : s^2 = 1) (ht : t^2 = 1) :
    (fun x : R3 => (s*x.1,t*x.2.1, (0:ℝ))) '' roundCircle = roundCircle := by
  have h : ∀ x : R3, x ∈ roundCircle → (s*x.1,t*x.2.1,(0:ℝ)) ∈ roundCircle := by
    intro x hx
    refine ⟨?_,rfl⟩
    change (s*x.1)^2 + (t*x.2.1)^2 = 1
    rw [mul_pow,mul_pow,hs,ht,one_mul,one_mul]; exact hx.1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h y hy
  intro hx
  refine ⟨_,h x hx,?_⟩
  change (s*(s*x.1),t*(t*x.2.1),(0:ℝ)) = x
  rw [← mul_assoc,← mul_assoc,← pow_two,← pow_two,hs,ht,one_mul,one_mul,← hx.2]

/-- Two rank-one motions take any nondegenerate linear image of the
horizontal circle back to that circle. -/
theorem ellipse_round (A : R3 →ₗ[ℝ] R3)
    (inj : ∀ x : R3, x.2.2 = 0 → A x = 0 → x = 0) :
    AmbientIsotopic (A '' roundCircle) roundCircle := by
  have ha : A e₁ ≠ 0 := fun e => by
    have a : (1:ℝ) = 0 := congrArg Prod.fst (inj e₁ rfl e)
    exact one_ne_zero a
  obtain ⟨f,fe,fu⟩ := pivot₁ ha
  obtain ⟨L,s,hs,hl,_,l⟩ := pivot _ _ f fe fu
  have hb : ∀ a : ℝ, L (A e₂) ≠ a • e₁ := by
    intro a h
    have m : A e₂ = (a*s) • A e₁ := by
      apply preserves_inj L l
      rw [map_smul,hl,smul_smul,mul_assoc,← pow_two,hs,mul_one,h]
    have n : e₂ - (a*s) • e₁ = 0 := by
      apply inj _ (by simp [e₁,e₂])
      rw [map_sub,map_smul,m,sub_self]
    have z := congrArg (fun x : R3 => x.2.1) n
    simp [e₁,e₂] at z
  obtain ⟨g,ge,gf,gv⟩ := pivot₂ hb
  obtain ⟨M,t,ht,hm,fixed,m⟩ := pivot _ _ g ge gv
  have h := (l (A '' roundCircle)).trans (m _)
  have e : M '' (L '' (A '' roundCircle)) = roundCircle := by
    rw [image_image,image_image]
    refine Eq.trans (image_congr ?_) (reflected_circle hs ht)
    intro x hx
    have dec : x = x.1 • e₁ + x.2.1 • e₂ := by
      exact Prod.ext (by simp [e₁,e₂]) (Prod.ext (by simp [e₁,e₂]) (by simp [e₁,e₂,hx.2]))
    change M (L (A x)) = (s*x.1,t*x.2.1,(0:ℝ))
    conv_lhs => rw [dec]
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hl,
      map_add,map_smul,map_smul,map_smul,hm,fixed _ gf]
    simp [e₁,e₂,mul_comm]
  rwa [e] at h

end Ambient

/-- Only the restriction of the chart to the central horizontal
disk needs to agree with an affine map. Its linear part is arbitrary:
injectivity on the plane follows from injectivity of the chart. -/
theorem ambient_of_central_affine {J : R3 → R3} (hJ : IsOpenEmbedding J)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (c : R3) (A : R3 →ₗ[ℝ] R3)
    (flat : ∀ x : R3, x.2.2 = 0 → ‖x‖ ≤ r → J x = c + A x) :
    AmbientIsotopic (J '' flatSquare) roundCircle := by
  have inj : ∀ x : R3, x.2.2 = 0 → A x = 0 → x = 0 := by
    intro x h e
    by_contra hx
    have n : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let a := r / ‖x‖
    have ha : 0 < a := div_pos hr n
    have na : ‖a • x‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg ha.le,show a = _ from rfl,div_mul_cancel₀ _ n.ne']
    have z : a • x = 0 := by
      apply hJ.injective
      rw [flat _ (by simp [h]) na.le, flat _ rfl (by simpa using hr.le),
        map_smul,e,smul_zero,map_zero]
    rw [z,norm_zero] at na
    exact hr.ne na
  have e : (fun x => J (r • x)) '' roundCircle =
      (fun x => c + r • x) '' (A '' roundCircle) := by
    rw [image_image]
    apply image_congr
    intro x hx
    have hn : ‖r • x‖ ≤ r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le ((plane_le hx.2).trans_eq (is_round.mp hx).1)
    change J (r • x) = c + r • A x
    rw [flat _ (by simp [hx.2]) hn,map_smul]
  have p := ambient_shrink hJ hr h1
  rw [e] at p
  exact p.trans ((ambient_normalize c hr _).trans (ellipse_round A inj))

namespace Ambient

/-- A plateau of height one, tapering to zero at the unit sphere. -/
def plateau (a : ℝ) (x : R3) := max (min (1-‖x‖) a) 0 / a

theorem plateau_cont (a : ℝ) : Continuous (plateau a) := by
  unfold plateau
  fun_prop

theorem plateau_bound {a : ℝ} (ha : 0 < a) (x : R3) : plateau a x ∈ I := by
  exact ⟨div_nonneg (le_max_right _ _) ha.le,
    (div_le_one ha).mpr (max_le (min_le_right _ _) ha.le)⟩

theorem plateau_lip {a : ℝ} (ha : 0 < a) (x y : R3) :
    |plateau a x - plateau a y| ≤ ‖x-y‖ / a := by
  unfold plateau
  rw [← sub_div,abs_div,abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  simp

def shift (p : R3) (a : ℝ) (x : R3) := x + plateau a x • p

theorem shift_fixed (p : R3) (a : ℝ) {x : R3} (h : 1 ≤ ‖x‖) : shift p a x = x := by
  have e : min (1 - ‖x‖) a ≤ 0 := (min_le_left _ _).trans (by linarith)
  simp [shift,plateau,max_eq_right e]

theorem shift_center (p : R3) {a : ℝ} (ha : 0 < a) {x : R3} (hx : ‖x‖ ≤ 1 - a) :
    shift p a x = x + p := by
  have e : a ≤ 1 - ‖x‖ := by linarith
  simp [shift,plateau,min_eq_right e,max_eq_left ha.le,div_self ha.ne']

theorem shift_homeo {p : R3} {a : ℝ} (hp : ‖p‖ < a) : IsHomeomorph (shift p a) := by
  have ha := lt_of_le_of_lt (norm_nonneg _) hp
  have c : Continuous (shift p a) := continuous_id.add ((plateau_cont a).smul continuous_const)
  have closed : IsClosedMap (shift p a) := by
    refine (graph_cover (f := shift p a) (A := (Metric.ball 0 1)ᶜ)
      Metric.isOpen_ball.isClosed_compl (isCompact_closedBall (0 : R3) 1)
      continuous_id c ?_ (fun _ => rfl) ?_).2
    · intro x hx
      exact shift_fixed _ _ (by simpa using hx)
    intro x
    by_cases h : x ∈ Metric.ball (0 : R3) 1
    · exact Or.inr ⟨x,Metric.ball_subset_closedBall h,rfl⟩
    exact Or.inl h
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨c,closed,?_,?_⟩
  · intro x y e
    by_contra hn
    have h : x-y = (plateau a y - plateau a x) • p := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add]
      exact e.trans (add_comm _ _)
    have d : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have z : ‖x-y‖ < ‖x-y‖ := calc
      ‖x-y‖ = |plateau a x - plateau a y| * ‖p‖ := by
        rw [h,norm_smul,Real.norm_eq_abs,abs_sub_comm]
      _ ≤ ‖x-y‖ / a * ‖p‖ := mul_le_mul_of_nonneg_right (plateau_lip ha x y) (norm_nonneg _)
      _ < ‖x-y‖ / a * a := mul_lt_mul_of_pos_left hp (div_pos d ha)
      _ = ‖x-y‖ := div_mul_cancel₀ _ ha.ne'
    exact lt_irrefl _ z
  intro y
  let F := fun t : ℝ => t - plateau a (y - t • p)
  have f : Continuous F := continuous_id.sub ((plateau_cont a).comp
    (continuous_const.sub (continuous_id.smul continuous_const)))
  have hz : 0 ∈ Icc (F 0) (F 1) :=
    ⟨sub_nonpos.mpr (plateau_bound ha _).1,sub_nonneg.mpr (plateau_bound ha _).2⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one f.continuousOn hz
  have et : t = plateau a (y - t • p) := sub_eq_zero.mp ht
  exact ⟨y - t • p,by rw [shift,← et,sub_add_cancel]⟩

end Ambient

/-- A single affine patch anywhere in the interior of the horizontal
square suffices. The chart need only be topological away from the patch.
No isotopy or extension of any motion is assumed. -/
theorem ambient_of_affine_patch {J : R3 → R3} (hJ : IsOpenEmbedding J)
    {p : R3} (hin : ‖p‖ < 1)
    {ε : ℝ} (he : 0 < ε) (c : R3) (A : R3 →ₗ[ℝ] R3)
    (flat : ∀ x : R3, x.2.2 = 0 → ‖x‖ ≤ ε → J (x + p) = c + A x) :
    AmbientIsotopic (J '' flatSquare) roundCircle := by
  let a := (1+‖p‖)/2
  have ha : ‖p‖ < a := by unfold a; linarith
  have hm : a < 1 := by unfold a; linarith
  have h0 : 0 < a := (norm_nonneg _).trans_lt ha
  let r := min ε (1-a)
  have hr : 0 < r := lt_min he (sub_pos.mpr hm)
  have h1 : r ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hj := hJ.comp (shift_homeo ha).isOpenEmbedding
  have e : (J ∘ shift p a) '' flatSquare = J '' flatSquare := by
    apply image_congr
    intro x hx
    rw [comp_apply,shift_fixed _ _ hx.1.ge]
  rw [← e]
  apply ambient_of_central_affine hj hr h1 c A
  intro x hx hn
  rw [comp_apply,shift_center _ h0 (hn.trans (min_le_right _ _)),flat _ hx (hn.trans (min_le_left _ _))]


namespace Ambient

def horizontal (x : R3) : R3 := (x.1,x.2.1,0)

theorem horizontal_le (x : R3) : ‖horizontal x‖ ≤ ‖x‖ := by
  simp only [horizontal,Prod.norm_def,norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))

theorem horizontal_add (x y : R3) : horizontal (x + y) = horizontal x + horizontal y := by
  simp [horizontal]

theorem horizontal_id {x : R3} (h : x.2.2 = 0) : horizontal x = x := by
  exact Prod.ext rfl (Prod.ext rfl h.symm)

/-- Closed sets covering an open ball contain a whole smaller ball
when the cover is countable. -/
theorem affine_piece {ι : Type*} [Countable ι] (C : ι → Set R3)
    (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x : R3, ‖x‖ < 1 → ∃ i, x ∈ C i) :
    ∃ (i : ι) (p : R3) (ε : ℝ), ‖p‖ < 1 ∧ 0 < ε ∧ Metric.closedBall p ε ⊆ C i := by
  let B := Metric.ball (0 : R3) 1
  let D : Option ι → Set R3
    | none => Bᶜ
    | some i => C i
  have hc : ∀ i, IsClosed (D i) := by
    rintro (_|i)
    · exact Metric.isOpen_ball.isClosed_compl
    exact closed i
  have hu : ⋃ i, D i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ B
    · obtain ⟨i,hi⟩ := cover x (by simpa [B] using h)
      exact mem_iUnion.mpr ⟨some i,hi⟩
    exact mem_iUnion.mpr ⟨none,h⟩
  obtain ⟨p,hp,hb⟩ := (dense_iUnion_interior_of_closed hc hu).exists_mem_open
    (U := B) Metric.isOpen_ball ⟨0,Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  cases i with
  | none => exact ((show p ∉ B from interior_subset hi) hb).elim
  | some i =>
    obtain ⟨ε,he,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    exact ⟨i,p,ε,by simpa [B] using hb,he,h⟩

end Ambient

/-- It suffices that the restriction of an open chart to the open
horizontal square be given pointwise by any countable collection of
affine maps, as happens in particular for finitely many PL pieces. -/
theorem ambient_of_piecewise_affine {J : R3 → R3} (hJ : IsOpenEmbedding J)
    {ι : Type*} [Countable ι] (c : ι → R3) (A : ι → R3 →ₗ[ℝ] R3)
    (pieces : ∀ x : R3, x.2.2 = 0 → ‖x‖ < 1 → ∃ i, J x = c i + A i x) :
    AmbientIsotopic (J '' flatSquare) roundCircle := by
  let C := fun i => {x : R3 | J (horizontal x) = c i + A i (horizontal x)}
  have cq : Continuous horizontal := by unfold horizontal; fun_prop
  have closed : ∀ i, IsClosed (C i) := fun i => isClosed_eq (hJ.continuous.comp cq)
    (continuous_const.add ((A i).continuous_of_finiteDimensional.comp cq))
  obtain ⟨i,p,ε,hp,he,h⟩ := affine_piece C closed (fun x hx =>
    pieces (horizontal x) rfl ((horizontal_le x).trans_lt hx))
  apply ambient_of_affine_patch hJ ((horizontal_le p).trans_lt hp) he
    (c i + A i (horizontal p)) (A i)
  intro x hx hn
  have m : x + p ∈ Metric.closedBall p ε := by
    rwa [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_right]
  have e : J (horizontal (x+p)) = c i + A i (horizontal (x+p)) := h m
  rw [horizontal_add,horizontal_id hx,map_add,add_comm (A i x),← add_assoc] at e
  exact e

/-- The actual square boundary parametrization used by the solid torus. -/
def flatRim (s : T) : R3 := ((rim s).1,(rim s).2,0)

theorem flatRim_range : range flatRim = flatSquare := by
  have h : ∀ x : R3, x.2.2 = 0 → ‖x‖ = ‖(x.1,x.2.1)‖ := by
    intro x e
    rw [Prod.norm_def,Prod.norm_def,e,norm_zero,max_eq_left (norm_nonneg _),Prod.norm_def]
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨(h _ rfl).trans (rim_norm s),rfl⟩
  intro hx
  let y := (x.1,x.2.1)
  have eq : ‖y‖ = 1 := (h _ hx.2).symm.trans hx.1
  let s := angle y (by linarith)
  have es : rim s = y := by unfold s; rw [rim_angle,eq,inv_one,one_smul]
  exact ⟨s,by rw [flatRim,es]; exact horizontal_id hx.2⟩

open Radial

/-- The core of the tube is unknotted when it is the boundary of
a charted square disk whose interior is piecewise affine. -/
theorem core_ambient_of_chart {F : Domain → R3} {J : R3 → R3}
    (hJ : IsOpenEmbedding J) {ι : Type*} [Countable ι] (c : ι → R3) (A : ι → R3 →ₗ[ℝ] R3)
    (pieces : ∀ x : R3, x.2.2 = 0 → ‖x‖ < 1 → ∃ i, J x = c i + A i x)
    (bd : ∀ s, J (flatRim s) = F (s,0)) : AmbientIsotopic (core F) roundCircle := by
  have h : core F = J '' flatSquare := by
    rw [← flatRim_range]
    ext x
    constructor
    · rintro ⟨⟨s,v⟩,hv,rfl⟩
      change v = 0 at hv
      subst v
      exact ⟨_,mem_range_self s,bd s⟩
    rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨(s,0),rfl,(bd s).symm⟩
  rw [h]
  exact ambient_of_piecewise_affine hJ c A pieces

namespace Ambient

/-- An explicit reparametrization of an open cube by three-space,
equal to the identity on the unit cube. -/
def compress (b : ℝ) (x : R3) := (b / (b-1 + max 1 ‖x‖)) • x
def expand (b : ℝ) (y : R3) := ((b-1) / (b - max 1 ‖y‖)) • y

variable {b : ℝ}

theorem compress_fixed (hb : 1 < b) {x : R3} (hx : ‖x‖ ≤ 1) :
    compress b x = x := by
  have h : b ≠ 0 := by linarith
  simp [compress,max_eq_left hx,div_self h]

theorem compress_norm (hb : 1 < b) (x : R3) :
    ‖compress b x‖ = b * ‖x‖ / (b-1 + max 1 ‖x‖) := by
  have h : 0 < b - 1 := sub_pos.mpr hb
  have p : 0 < b := by linarith
  rw [compress,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]

theorem compress_mem (hb : 1 < b) (x : R3) : compress b x ∈ Metric.ball 0 b := by
  have h : 0 < b - 1 := sub_pos.mpr hb
  have p : 0 < b := by linarith
  rw [Metric.mem_ball,dist_zero_right,compress_norm hb,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith [le_max_right (1:ℝ) ‖x‖]) p

theorem expand_compress (hb : 1 < b) (x : R3) : expand b (compress b x) = x := by
  have h : 0 < b - 1 := sub_pos.mpr hb
  have p : 0 < b := by linarith
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [compress_fixed hb hx,expand,max_eq_left hx,div_self h.ne',one_smul]
  have hx' : 1 ≤ ‖compress b x‖ := by
    rw [compress_norm hb,max_eq_right hx,le_div_iff₀ (by positivity)]
    nlinarith
  rw [expand,max_eq_right hx',compress_norm hb,max_eq_right hx,compress,
    max_eq_right hx,smul_smul]
  have e : 0 < b - b * ‖x‖ / (b - 1 + ‖x‖) := by
    have z := compress_mem hb x
    rw [Metric.mem_ball,dist_zero_right,compress_norm hb,max_eq_right hx] at z
    exact sub_pos.mpr z
  suffices (b - 1) / (b - b * ‖x‖ / (b - 1 + ‖x‖)) * (b / (b - 1 + ‖x‖)) = 1 by
    rw [this,one_smul]
  rw [div_mul_eq_mul_div,div_eq_iff e.ne',one_mul]
  field_simp
  ring

theorem compress_expand (hb : 1 < b) {y : R3} (hy : ‖y‖ < b) :
    compress b (expand b y) = y := by
  have h : 0 < b - 1 := sub_pos.mpr hb
  have d : 0 < b - ‖y‖ := sub_pos.mpr hy
  rcases le_total ‖y‖ 1 with hx | hx
  · rw [expand,max_eq_left hx,div_self h.ne',one_smul,compress_fixed hb hx]
  have z : ‖expand b y‖ = (b - 1) * ‖y‖ / (b - ‖y‖) := by
    rw [expand,max_eq_right hx,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
  have hz : 1 ≤ ‖expand b y‖ := by
    rw [z,le_div_iff₀ d]
    nlinarith
  have t : 0 < b - 1 + (b - 1) * ‖y‖ / (b - ‖y‖) := by positivity
  rw [compress,max_eq_right hz,z,expand,max_eq_right hx,smul_smul]
  suffices b / (b-1 + (b-1)*‖y‖ / (b-‖y‖)) * ((b-1)/(b-‖y‖)) = 1 by
    rw [this,one_smul]
  field_simp
  ring

def cubeHomeo (hb : 1 < b) : R3 ≃ₜ ↥(Metric.ball (0 : R3) b) where
  toFun x := ⟨_,compress_mem hb x⟩
  invFun y := expand b y.val
  left_inv := expand_compress hb
  right_inv y := Subtype.ext (compress_expand hb (by simpa only [Metric.mem_ball,dist_zero_right] using y.property))
  continuous_toFun := by
    have h : 0 < b - 1 := sub_pos.mpr hb
    exact ((continuous_const.div (continuous_const.add (continuous_const.max continuous_id.norm))
      (fun x : R3 => ne_of_gt (by positivity : 0 < b - 1 + max 1 ‖x‖))).smul
      continuous_id).subtype_mk _
  continuous_invFun := by
    have d : ∀ y : Metric.ball (0 : R3) b, b - max 1 ‖y.val‖ ≠ 0 := by
      intro y
      exact (sub_pos.mpr (max_lt hb (by simpa only [Metric.mem_ball,dist_zero_right] using y.property))).ne'
    exact (continuous_const.div
      (continuous_const.sub (continuous_const.max continuous_subtype_val.norm)) d).smul
        continuous_subtype_val

abbrev Cube (b : ℝ) := ↥(Metric.closedBall (0 : R3) b)

def toCube (hb : 1 < b) : R3 → Cube b :=
  Set.inclusion Metric.ball_subset_closedBall ∘ cubeHomeo hb

theorem toCube_fixed (hb : 1 < b) {x : R3} (hx : ‖x‖ ≤ 1) : (toCube hb x).val = x :=
  compress_fixed hb hx

theorem cube_chart (hb : 1 < b) {J : Cube b → R3} (hJ : IsEmbedding J)
    (ho : IsOpen (J '' {x | ‖x.val‖ < b})) : IsOpenEmbedding (J ∘ toCube hb) := by
  have m : IsEmbedding (toCube hb) :=
    (IsEmbedding.inclusion Metric.ball_subset_closedBall).comp (cubeHomeo hb).isEmbedding
  refine ⟨hJ.comp m,?_⟩
  have eq : range (toCube hb) = {x | ‖x.val‖ < b} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change ‖compress b x‖ < b
      simpa using compress_mem hb x
    intro h
    exact ⟨expand b y.val,Subtype.ext (compress_expand hb h)⟩
  rwa [range_comp,eq]
end Ambient

/-- Compact bicollar form of the disk criterion. In the product norm
the source is the closed square of radius b times the closed interval
[-b,b]. The disk lies at height zero, with a margin around its boundary. -/
theorem ambient_of_bicollar {b : ℝ} (hb : 1 < b)
    {J : Cube b → R3} (hJ : IsEmbedding J) (ho : IsOpen (J '' {x | ‖x.val‖ < b}))
    {ι : Type*} [Countable ι] (c : ι → R3) (A : ι → R3 →ₗ[ℝ] R3)
    (pieces : ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ < 1 → ∃ i, J x = c i + A i x.val) :
    AmbientIsotopic (J '' {x | x.val ∈ flatSquare}) roundCircle := by
  have eq : toCube hb '' flatSquare = {x | x.val ∈ flatSquare} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (toCube hb x).val ∈ flatSquare
      rwa [toCube_fixed hb hx.1.le]
    intro h
    change y.val ∈ flatSquare at h
    exact ⟨_,h,Subtype.ext (toCube_fixed hb h.1.le)⟩
  rw [← eq,← image_comp]
  apply ambient_of_piecewise_affine (cube_chart hb hJ ho) c A
  intro x hz hx
  have e := toCube_fixed hb hx.le
  obtain ⟨i,hi⟩ := pieces (toCube hb x) (by rwa [e]) (by rwa [e])
  exact ⟨i,by rwa [e] at hi⟩


namespace Ambient

/-- Squeeze just the direction transverse to the disk. -/
def squeeze (q : ℝ) (x : R3) : R3 := (x.1,x.2.1,q*x.2.2)

theorem squeeze_id (q : ℝ) {x : R3} (h : x.2.2 = 0) : squeeze q x = x := by
  exact Prod.ext rfl (Prod.ext rfl (by simp [squeeze,h]))

theorem squeeze_le {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) (x : R3) : ‖squeeze q x‖ ≤ ‖x‖ := by
  simp only [squeeze,Prod.norm_def,norm_mul,Real.norm_of_nonneg hq]
  exact max_le_max le_rfl (max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) h1))

theorem squeeze_homeo {q : ℝ} (hq : 0 < q) : IsHomeomorph (squeeze q) := by
  refine isHomeomorph_iff_exists_inverse.mpr ⟨by unfold squeeze; fun_prop,squeeze q⁻¹,
    ?_,?_,by unfold squeeze; fun_prop⟩
  · intro x
    simp [squeeze,hq.ne']
  intro x
  simp [squeeze,hq.ne']

theorem image_open_of_interior {X : Type*} [TopologicalSpace X]
    {J : X → R3} (hJ : IsEmbedding J) {S : Set X} (hs : IsOpen S)
    (hi : ∀ x ∈ S, J x ∈ interior (range J)) : IsOpen (J '' S) := by
  obtain ⟨U,hu,e⟩ := hJ.isInducing.isOpen_iff.mp hs
  have eq : J '' S = U ∩ interior (range J) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show y ∈ J ⁻¹' U from e.symm ▸ hy,hi _ hy⟩
    rintro ⟨xU,xJ⟩
    obtain ⟨y,rfl⟩ := interior_subset xJ
    exact ⟨y,by rwa [← e,mem_preimage],rfl⟩
  rw [eq]
  exact hu.inter isOpen_interior

end Ambient

/-- No openness condition is needed at the outer edges of the collar.
It suffices that just the horizontal disk, including its rim, lie in
the ambient interior of the compact bicollar image. -/
theorem ambient_of_local_bicollar {b : ℝ} (hb : 1 < b)
    {J : Cube b → R3} (hJ : IsEmbedding J)
    (inside : ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ ≤ 1 → J x ∈ interior (range J))
    {ι : Type*} [Countable ι] (c : ι → R3) (A : ι → R3 →ₗ[ℝ] R3)
    (pieces : ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ < 1 → ∃ i, J x = c i + A i x.val) :
    AmbientIsotopic (J '' {x | x.val ∈ flatSquare}) roundCircle := by
  let F := fun x : Cube b => max ‖x.val‖ (1 + ‖x.val.2.2‖)
  have cf : Continuous F := by unfold F; fun_prop
  let K := (J ⁻¹' interior (range J))ᶜ
  have ck : IsCompact K := (isOpen_interior.preimage hJ.continuous).isClosed_compl.isCompact
  have m : ∀ x ∈ K, 1 < F x := by
    intro x hx
    by_contra! h
    have v := max_le_iff.mp h
    have z : x.val.2.2 = 0 := norm_le_zero_iff.mp (by linarith [v.2])
    exact hx (inside _ z v.1)
  obtain ⟨d,hd,far⟩ := ck.exists_forall_le' cf.continuousOn m
  let a := min d b
  have ha : 1 < a := lt_min hd hb
  have ha0 : 0 < a := by linarith
  let q := (a-1)/a
  have hq : 0 < q := div_pos (sub_pos.mpr ha) ha0
  have h1 : q ≤ 1 := (div_le_one ha0).mpr (by linarith)
  have bound : ∀ x : Cube a, squeeze q x.val ∈ Metric.closedBall (0 : R3) b := by
    intro x
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (squeeze_le hq.le h1 _).trans
      ((show ‖x.val‖ ≤ a by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property).trans
        (min_le_right _ _))
  let i : Cube a → Cube b := fun x => ⟨_,bound x⟩
  have ei : IsEmbedding i := ((squeeze_homeo hq).isEmbedding.comp
    IsEmbedding.subtypeVal).codRestrict _ bound
  let S := {x : Cube a | ‖x.val‖ < a}
  have op : IsOpen (i '' S) := by
    have e : i '' S = Subtype.val ⁻¹' (squeeze q '' Metric.ball 0 a) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,by rwa [Metric.mem_ball,dist_zero_right],rfl⟩
      rintro ⟨x,hx,h⟩
      exact ⟨⟨x,Metric.ball_subset_closedBall hx⟩,by simpa [S, Metric.mem_ball, dist_zero_right] using hx,Subtype.ext h⟩
    rw [e]
    exact ((squeeze_homeo hq).isOpenMap _ Metric.isOpen_ball).preimage continuous_subtype_val
  have ho : IsOpen ((J ∘ i) '' S) := by
    rw [image_comp]
    apply image_open_of_interior hJ op
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have fd := far (i x) hn
    have small : F (i x) < a := by
      apply max_lt
      · exact (squeeze_le hq.le h1 _).trans_lt hx
      change 1 + ‖q*x.val.2.2‖ < a
      have lt : ‖x.val.2.2‖ < a :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt
          (show max ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖) < a from hx)
      have hh := mul_lt_mul_of_pos_left lt hq
      have eq : q * a = a - 1 := div_mul_cancel₀ _ ha0.ne'
      rw [norm_mul,Real.norm_of_nonneg hq.le]
      linarith
    exact (not_lt_of_ge fd) (small.trans_le (min_le_left _ _))
  have eq : i '' {x | x.val ∈ flatSquare} = {x | x.val ∈ flatSquare} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x.val ∈ flatSquare at hx
      change squeeze q x.val ∈ flatSquare
      rwa [squeeze_id q hx.2]
    intro hy
    change y.val ∈ flatSquare at hy
    have h : y.val ∈ Metric.closedBall (0 : R3) a := by
      rw [Metric.mem_closedBall,dist_zero_right,hy.1]
      exact ha.le
    exact ⟨⟨_,h⟩,hy,Subtype.ext (squeeze_id q hy.2)⟩
  rw [← eq,← image_comp]
  apply ambient_of_bicollar ha (hJ.comp ei) ho c A
  intro x h n
  have z : (i x).val = x.val := squeeze_id q h
  obtain ⟨j,hj⟩ := pieces (i x) (by rwa [z]) (by rwa [z])
  exact ⟨j,by rwa [z] at hj⟩
end
end WeakSakuma
end
