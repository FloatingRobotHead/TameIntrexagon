module

public import Complement
public import Tame.Affine

@[expose] public section
open Set Real MO202487
namespace Tame.Direct
noncomputable section
def radxy (p : R3) := √(p 0 ^ 2 + p 1 ^ 2)
def clip (r : ℝ) := max 1 (min 3 r)
def restore (r : ℝ) := (13 - 3 / max (1/3) (min 3 r))/4
def k (t : ℝ) := 3/(t*(13-4*t))
def j (t : ℝ) := 4/(13-4*t)
def scale (a b : ℝ) (p : R3) : R3 := ![a*p 0,a*p 1,b*p 2]
lemma rs (a b : ℝ) (p : R3) (ha : 0 < a) : radxy (scale a b p) = a*radxy p := by
  change √((a*p 0)^2+(a*p 1)^2) = _
  rw [show (a*p 0)^2+(a*p 1)^2 = a^2*(p 0^2+p 1^2) by ring,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rfl
lemma clipb (r : ℝ) : clip r ∈ Icc (1 : ℝ) 3 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma rb (r : ℝ) : restore r ∈ Icc (1 : ℝ) 3 := by
  let a := max (1/3 : ℝ) (min 3 r)
  have l : 1/3 ≤ a := le_max_left _ _
  have h : a ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have p : 0 < a := by linarith
  change 1 ≤ (13-3/a)/4 ∧ (13-3/a)/4 ≤ 3
  have x : 3/a ≤ 9 := (div_le_iff₀ p).mpr (by linarith)
  have y : 1 ≤ 3/a := (le_div_iff₀ p).mpr (by linarith)
  constructor <;> linarith
lemma kp {t : ℝ} (h : t ∈ Icc (1:ℝ) 3) : 0 < k t ∧ 0 < j t := by
  have a : 0 < t := by linarith [h.1]
  have b : 0 < 13-4*t := by linarith [h.2]
  unfold k j
  constructor <;> positivity
lemma rc (r : ℝ) : restore (k (clip r)*r) = clip r := by
  rcases le_total r 1 with l|l
  · rw [show clip r = 1 by unfold clip; rw [max_eq_left (min_le_of_right_le l)]]
    unfold restore k
    rw [max_eq_left (min_le_of_right_le (by linarith : 3/(1*(13-4*1))*r ≤ 1/3))]
    norm_num
  rcases le_total 3 r with h|h
  · rw [show clip r = 3 by simp [clip,min_eq_left h]]
    unfold restore k
    rw [min_eq_left (by linarith : 3 ≤ 3/(3*(13-4*3))*r)]
    norm_num
  have d : 0 < 13-4*r := by linarith
  have p : 0 < r := by linarith
  rw [show clip r = r by simp [clip,min_eq_right h,max_eq_right l]]
  have e : k r*r = 3/(13-4*r) := by unfold k; field_simp
  have lo : 1/3 ≤ 3/(13-4*r) := (le_div_iff₀ d).mpr (by linarith)
  have hi : 3/(13-4*r) ≤ 3 := (div_le_iff₀ d).mpr (by linarith)
  unfold restore
  rw [e,min_eq_right hi,max_eq_right lo]
  field_simp; ring
lemma cr (r : ℝ) : clip ((k (restore r))⁻¹*r) = restore r := by
  rcases le_total r (1/3) with l|l
  · have e : restore r = 1 := by unfold restore; rw [max_eq_left (min_le_of_right_le l)]; norm_num
    rw [e]; unfold clip k
    exact max_eq_left (min_le_of_right_le (by linarith))
  rcases le_total 3 r with h|h
  · have e : restore r = 3 := by unfold restore; rw [min_eq_left h]; norm_num
    rw [e]; unfold clip k
    rw [min_eq_left (by linarith : 3 ≤ (3/(3*(13-4*3)))⁻¹*r)]
    norm_num
  have e : (k (restore r))⁻¹*r = restore r := by
    have p : 0 < r := by linarith
    unfold k restore
    rw [min_eq_right h,max_eq_right l,inv_div]
    field_simp; ring
  rw [e]; exact max_eq_right (by rw [min_eq_right (rb r).2]; exact (rb r).1) |>.trans (min_eq_right (rb r).2)

lemma cscale {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => scale (f p) (g p) p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [scale] <;> fun_prop
lemma ckj {f : R3 → ℝ} (hf : Continuous f) (b : ∀ p, f p ∈ Icc (1:ℝ) 3) :
    Continuous (fun p => k (f p)) ∧ Continuous (fun p => j (f p)) := by
  have d : ∀ p, 13-4*f p ≠ 0 := fun p => by linarith [(b p).2]
  exact ⟨continuous_const.div (hf.mul (continuous_const.sub (continuous_const.mul hf)))
    (fun p => mul_ne_zero (by linarith [(b p).1]) (d p)),
    continuous_const.div (continuous_const.sub (continuous_const.mul hf)) d⟩

def radial : R3 ≃ₜ R3 where
  toFun p := scale (k (clip (radxy p))) (j (clip (radxy p))) p
  invFun p := scale (k (restore (radxy p)))⁻¹ (j (restore (radxy p)))⁻¹ p
  left_inv p := by
    obtain ⟨a,b⟩ := kp (clipb (radxy p))
    simp only [rs _ _ _ a,rc]
    funext i; fin_cases i <;> simp [scale,a.ne',b.ne']
  right_inv p := by
    obtain ⟨a,b⟩ := kp (rb (radxy p))
    simp only [rs _ _ _ (inv_pos.mpr a),cr]
    funext i; fin_cases i <;> simp [scale,a.ne',b.ne']
  continuous_toFun := by
    obtain ⟨a,b⟩ := ckj (f := fun p => clip (radxy p)) (by unfold clip radxy; fun_prop) (fun _ => clipb _)
    exact cscale a b
  continuous_invFun := by
    have c : Continuous (fun p => restore (radxy p)) := by
      unfold restore radxy
      have nz (p : R3) : max (1/3 : ℝ) (min 3 (√(p 0^2+p 1^2))) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      fun_prop (disch := exact nz)
    obtain ⟨a,b⟩ := ckj c (fun _ => rb _)
    exact cscale (a.inv₀ fun p => (kp (rb _)).1.ne') (b.inv₀ fun p => (kp (rb _)).2.ne')

def coord : Space ≃ₜ R3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph
theorem coordcircle : coord '' roundCircle = hopf₁ := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t,rfl⟩
  rintro ⟨h,e⟩
  let z : Circle := ⟨⟨x 0,x 1⟩,by
    change (⟨x 0,x 1⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_def,Complex.normSq_apply]
    simp only
    rw [← sq,← sq,h,Real.sqrt_one]⟩
  have eq : phase (Complex.arg z) = (z : ℂ) := congrArg (fun a : Circle => (a:ℂ)) (Circle.exp_arg z)
  refine ⟨_,⟨Complex.arg z,rfl⟩,?_⟩
  funext i; fin_cases i
  · exact (phase_re _).symm.trans (congrArg Complex.re eq)
  · exact (phase_im _).symm.trans (congrArg Complex.im eq)
  · exact e.symm

lemma match_torus : (coord.trans radial) '' torusTrefoil false = range A := by
  rw [torusTrefoil,← range_comp]
  apply congrArg range
  funext t
  let r := 2+cos (3*t)
  have l : 1 ≤ r := by unfold r; linarith [neg_one_le_cos (3*t)]
  have h : r ≤ 3 := by unfold r; linarith [cos_le_one (3*t)]
  have p : 0 < r := by linarith
  let X : R3 := ![r*cos (2*t),r*sin (2*t),sin (3*t)]
  have er : radxy X = r := by
    change √((r*cos (2*t))^2+(r*sin (2*t))^2) = r
    rw [show (r*cos (2*t))^2+(r*sin (2*t))^2 = r^2 by
      linear_combination r^2 * Real.cos_sq_add_sin_sq (2*t),Real.sqrt_sq p.le]
  change scale (k (clip (radxy X))) (j (clip (radxy X))) X = A t
  rw [er,show clip r = r by simp [clip,min_eq_right h,max_eq_right l]]
  have d : 13-4*r = den t := by unfold r den; ring
  have hd := den_pos t
  funext i
  fin_cases i <;> simp [scale,k,j,d,X,A,rad,height] <;> field_simp

theorem obstruction (m : Bool) : ¬ ∃ H : Space ≃ₜ Space, H '' torusTrefoil m = roundCircle := by
  rintro ⟨H,h⟩
  let F := AffineHexagon.mirrorHomeomorph m
  have e : F '' torusTrefoil false = torusTrefoil m := by
    change AffineHexagon.mirrorPoint m '' torusTrefoil false = torusTrefoil m
    simpa using AffineHexagon.mirror_torus m false
  apply not_homeomorphic_knot
  refine ⟨(coord.trans radial).symm.trans (F.trans (H.trans coord)),?_⟩
  rw [← match_torus]
  change (coord ∘ H ∘ F ∘ (coord.trans radial).symm) '' _ = _
  rw [image_comp,image_comp,image_comp,Homeomorph.image_symm,preimage_image_eq _ (coord.trans radial).injective,e,h,coordcircle]
end
end Tame.Direct
