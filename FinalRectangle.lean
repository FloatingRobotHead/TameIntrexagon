module
public import SweepBase
public import PLThree

/-!
# The last square

An interior axis-aligned square can be chosen in one affine region of
any embedded PL square disk. Two elementary rank-one ambient motions
straighten the resulting parallelogram. A radial isotopy rounds it.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Ambient
noncomputable section

namespace Ambient

theorem reflected_square {s t : ℝ} (hs : s^2 = 1) (ht : t^2 = 1) :
    (fun x : R3 => (s*x.1,t*x.2.1, (0:ℝ))) '' flatSquare = flatSquare := by
  have sign {v : ℝ} (h : v^2 = 1) : |v| = 1 := by
    rcases sq_eq_one_iff.mp h with rfl | rfl <;> norm_num
  have h : ∀ x : R3, x ∈ flatSquare → (s*x.1,t*x.2.1,(0:ℝ)) ∈ flatSquare := by
    intro x hx
    refine ⟨?_,rfl⟩
    have a := hx.1
    simp only [Prod.norm_def,Real.norm_eq_abs,hx.2,abs_zero] at a
    simpa only [Prod.norm_def,Real.norm_eq_abs,abs_mul,sign hs,sign ht,one_mul,abs_zero] using a
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h y hy
  intro hx
  refine ⟨_,h x hx,?_⟩
  change (s*(s*x.1),t*(t*x.2.1),(0:ℝ)) = x
  rw [← mul_assoc,← mul_assoc,← pow_two,← pow_two,hs,ht,one_mul,one_mul,← hx.2]

theorem square_round : AmbientIsotopic flatSquare roundCircle := by
  simpa using ambient_shrink (J := id) IsOpenEmbedding.id
    (show (0:ℝ) < 1 from zero_lt_one) le_rfl

/-- Only injectivity on the horizontal plane is needed. -/
theorem parallelogram_round (A : R3 →ₗ[ℝ] R3)
    (inj : ∀ x : R3, x.2.2 = 0 → A x = 0 → x = 0) :
    AmbientIsotopic (A '' flatSquare) roundCircle := by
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
  have h := (l (A '' flatSquare)).trans (m _)
  have e : M '' (L '' (A '' flatSquare)) = flatSquare := by
    rw [image_image,image_image]
    refine Eq.trans (image_congr ?_) (reflected_square hs ht)
    intro x hx
    have dec : x = x.1 • e₁ + x.2.1 • e₂ := by
      exact Prod.ext (by simp [e₁,e₂]) (Prod.ext (by simp [e₁,e₂]) (by simp [e₁,e₂,hx.2]))
    change M (L (A x)) = (s*x.1,t*x.2.1,(0:ℝ))
    conv_lhs => rw [dec]
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hl,
      map_add,map_smul,map_smul,map_smul,hm,fixed _ gf]
    simp [e₁,e₂,mul_comm]
  rw [e] at h
  exact h.trans square_round

def xy : R3 →ₗ[ℝ] Plane := p₁.prod p₂

theorem xy_le (x : R3) : ‖xy x‖ ≤ ‖x‖ := by
  change ‖(x.1,x.2.1)‖ ≤ ‖x‖
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (le_max_left _ _)

theorem xy_zero {x : R3} (h : x.2.2 = 0) (e : xy x = 0) : x = 0 :=
  Prod.ext (congrArg (@Prod.fst ℝ ℝ) e) (Prod.ext (congrArg (@Prod.snd ℝ ℝ) e) h)

variable {a : T → R3} {U : Set R3}

theorem affine_square (D : SquareFilling a U) :
    ∃ (q : Plane) (r : ℝ) (c : R3) (A : R3 →ₗ[ℝ] R3),
      0 < r ∧ ‖q‖ + r < 1 ∧
      (∀ x : R3, ‖x‖ ≤ r → D.d (q + xy x) = c + A x) ∧
      (∀ x : R3, x.2.2 = 0 → A x = 0 → x = 0) := by
  obtain ⟨ι,hι,R,c,u,v,cover,regions⟩ := D.polyhedral
  let C := fun i => xy ⁻¹' R i
  have closed (i) : IsClosed (C i) :=
    (regions i).2.2.2.1.isClosed.preimage xy.continuous_of_finiteDimensional
  obtain ⟨i,p,ε,hp,he,h⟩ := affine_piece C closed
    (fun x hx => cover (xy x) ((xy_le x).trans hx.le))
  let r := min ε ((1-‖p‖)/2)
  have hr : 0 < r := lt_min he (by linarith)
  have hqr : ‖xy p‖ + r < 1 := by
    have e : r ≤ (1-‖p‖)/2 := min_le_right _ _
    linarith [xy_le p]
  let A := p₁.smulRight (u i) + p₂.smulRight (v i)
  let z := c i + p.1 • u i + p.2.1 • v i
  have region (x : R3) (hx : ‖x‖ ≤ r) : xy p + xy x ∈ R i := by
    rw [← map_add]
    apply h
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact hx.trans (min_le_left _ _)
  have aff (x : R3) (hx : ‖x‖ ≤ r) : D.d (xy p + xy x) = z + A x := by
    rw [(regions i).2.2.2.2 _ (region x hx)]
    change c i + (p.1 + x.1) • u i + (p.2.1 + x.2.1) • v i =
      (c i + p.1 • u i + p.2.1 • v i) + (x.1 • u i + x.2.1 • v i)
    rw [add_smul,add_smul]
    abel
  refine ⟨xy p,r,z,A,hr,hqr,aff,?_⟩
  intro x hz e
  by_contra ne
  have n := norm_pos_iff.mpr ne
  let k := r / ‖x‖
  have hk : 0 < k := div_pos hr n
  have eq : ‖k • x‖ = r := by
    rw [norm_smul_of_nonneg hk.le]
    exact div_mul_cancel₀ _ n.ne'
  have low : ‖(0:R3)‖ ≤ r := by simpa using hr.le
  have a := D.inj ((regions i).1 (region (k • x) eq.le)) ((regions i).1 (region 0 low))
    (by rw [aff _ eq.le,aff _ low,map_smul,e,smul_zero,map_zero])
  have g : xy (k • x) = 0 := (add_left_cancel a).trans (map_zero xy)
  have m : k • x = 0 := xy_zero (by simp [hz]) g
  rw [m,norm_zero] at eq
  exact hr.ne eq

theorem rectRim_eq (q : Plane) {r : ℝ} (hr : 0 < r) :
    rectRim (q.1-r) (q.1+r) (q.2-r) (q.2+r) =
      (fun x : R3 => q + xy (r • x)) '' flatSquare := by
  have norm (x : R3) (hz : x.2.2 = 0) : ‖xy x‖ = ‖x‖ := by
    change ‖(x.1,x.2.1)‖ = ‖x‖
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,hz,norm_zero,max_eq_left (norm_nonneg _)]
  ext z
  have iff : z ∈ rectRim (q.1-r) (q.1+r) (q.2-r) (q.2+r) ↔ ‖z - q‖ = r := by
    simp only [rectRim,mem_setOf_eq,Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,
      max_eq_iff,abs_le,abs_eq hr.le]
    grind
  rw [iff]
  constructor
  · intro hz
    let u := r⁻¹ • (z-q)
    let x : R3 := (u.1,u.2,0)
    have eq : xy x = u := rfl
    refine ⟨x,⟨?_,rfl⟩,?_⟩
    · rw [← norm x rfl,eq]
      unfold u
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le),hz,inv_mul_cancel₀ hr.ne']
    change q + xy (r • x) = z
    rw [map_smul,eq,show r • u = z - q from smul_inv_smul₀ hr.ne' (z-q),add_sub_cancel]
  rintro ⟨x,hx,rfl⟩
  rw [add_sub_cancel_left,map_smul,norm_smul_of_nonneg hr.le,norm _ hx.2,hx.1,mul_one]

end Ambient

/-- Every embedded piecewise affine square contains a smaller
axis-aligned square whose image boundary is ambiently roundable. -/
theorem inner_rectangle {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    ∃ l r b t : ℝ, -1 < l ∧ l < r ∧ r < 1 ∧ -1 < b ∧ b < t ∧ t < 1 ∧
      AmbientIsotopic (D.d '' rectRim l r b t) roundCircle := by
  obtain ⟨q,r,c,A,hr,hqr,h,inj⟩ := affine_square D
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hqr
  have u := abs_le.mp (le_max_left |q.1| |q.2|)
  have v := abs_le.mp (le_max_right |q.1| |q.2|)
  refine ⟨q.1-r,q.1+r,q.2-r,q.2+r,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,?_⟩
  have eq : D.d '' rectRim (q.1-r) (q.1+r) (q.2-r) (q.2+r) =
      (fun x => c + r • x) '' (A '' flatSquare) := by
    rw [rectRim_eq q hr,image_image,image_image]
    apply image_congr
    intro x hx
    change D.d (q + xy (r • x)) = c + r • A x
    rw [h _ (by rw [norm_smul_of_nonneg hr.le,hx.1,mul_one]),map_smul]
  rw [eq]
  exact (ambient_normalize c hr _).trans (parallelogram_round A inj)

end
end WeakSakuma
end
