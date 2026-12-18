module
public import SweepBase

/-!
# Bounds for a closed trapezoid

The two affine functions interpolated from its vertical sides bound the
trapezoid even when one side is a point. Strict separation on the right
then suffices for a segment to miss the trapezoid away from the left.
-/
@[expose] public section
namespace WeakSakuma.Sweep
open Set
noncomputable section

def trap (l r : ℝ) (x y : Plane) :=
  convexHull ℝ ({(l,y.1),(l,x.1),(r,x.2),(r,y.2)} : Set Plane)

/-- Width times the vertical distance above the supporting line. -/
def over (l r : ℝ) (x p : Plane) : ℝ :=
  (r-l)*p.2 - (r-p.1)*x.1 - (p.1-l)*x.2

theorem over_blend (l r : ℝ) (x p q : Plane) {a b : ℝ} (h : a+b=1) :
    over l r x (a • p + b • q) = a * over l r x p + b * over l r x q := by
  simp only [over,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show b = 1-a by linarith]
  ring

theorem over_left (l r : ℝ) (x : Plane) (s : ℝ) :
    over l r x (l,s) = (r-l)*(s-x.1) := by
  simp only [over]
  ring

theorem over_right (l r : ℝ) (x : Plane) (s : ℝ) :
    over l r x (r,s) = (r-l)*(s-x.2) := by
  simp only [over]
  ring

theorem trap_lines {l r : ℝ} {x y p : Plane} (lr : l < r)
    (c : x.1 ≤ y.1) (d : x.2 ≤ y.2) (m : p ∈ trap l r x y) :
    l ≤ p.1 ∧ p.1 ≤ r ∧ 0 ≤ over l r x p ∧ over l r y p ≤ 0 := by
  let S := {q : Plane | l ≤ q.1 ∧ q.1 ≤ r ∧ 0 ≤ over l r x q ∧ over l r y q ≤ 0}
  have conv : Convex ℝ S := by
    rintro p ⟨lp,pr,lo₁,hi₁⟩ q ⟨lq,qr,lo₂,hi₂⟩ a b ha hb h
    change l ≤ a*p.1+b*q.1 ∧ a*p.1+b*q.1 ≤ r ∧
      0 ≤ over l r x (a • p + b • q) ∧ over l r y (a • p + b • q) ≤ 0
    rw [over_blend _ _ _ _ _ h,over_blend _ _ y _ _ h]
    refine ⟨?_,?_,add_nonneg (mul_nonneg ha lo₁) (mul_nonneg hb lo₂),
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hi₁)
        (mul_nonpos_of_nonneg_of_nonpos hb hi₂)⟩
    · calc
        l = a*l+b*l := by rw [← add_mul,h,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lp ha) (mul_le_mul_of_nonneg_left lq hb)
    calc
      _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left pr ha) (mul_le_mul_of_nonneg_left qr hb)
      _ = r := by rw [← add_mul,h,one_mul]
  have sub : ({(l,y.1),(l,x.1),(r,x.2),(r,y.2)} : Set Plane) ⊆ S := by
    have wl := sub_nonneg.mpr lr.le
    simp only [insert_subset_iff,singleton_subset_iff,S,mem_setOf_eq,over_left,over_right,lr.le,
      le_refl,sub_self,mul_zero,true_and,and_true]
    exact ⟨mul_nonneg wl (sub_nonneg.mpr c),
      mul_nonpos_of_nonneg_of_nonpos wl (sub_nonpos.mpr c),
      mul_nonpos_of_nonneg_of_nonpos wl (sub_nonpos.mpr d),
      mul_nonneg wl (sub_nonneg.mpr d)⟩
  exact convexHull_min sub conv m

theorem trap_bounds {l r b t : ℝ} {x y p : Plane} (lr : l < r) (a : b ≤ x.1)
    (b' : b ≤ x.2) (c : x.1 ≤ y.1) (d : x.2 ≤ y.2) (e : y.1 ≤ t) (f : y.2 ≤ t)
    (m : p ∈ trap l r x y) :
    l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t ∧
    (p.1 = l → x.1 ≤ p.2 ∧ p.2 ≤ y.1) ∧
    (p.1 = r → x.2 ≤ p.2 ∧ p.2 ≤ y.2) ∧
    (y.2 < t → p.2 = t → p.1 = l) := by
  obtain ⟨lp,pr,lower,upper⟩ := trap_lines lr c d m
  have w := sub_pos.mpr lr
  have u := sub_nonneg.mpr pr
  have v := sub_nonneg.mpr lp
  unfold over at lower upper
  refine ⟨lp,pr,?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ w
    linarith [mul_le_mul_of_nonneg_left a u,mul_le_mul_of_nonneg_left b' v]
  · apply le_of_mul_le_mul_left _ w
    linarith [mul_le_mul_of_nonneg_left e u,mul_le_mul_of_nonneg_left f v]
  · intro h
    rw [h] at lower upper
    constructor <;> apply le_of_mul_le_mul_left _ w <;> linarith
  · intro h
    rw [h] at lower upper
    constructor <;> apply le_of_mul_le_mul_left _ w <;> linarith
  intro ylt atTop
  rw [atTop] at upper
  by_contra ne
  have q := mul_lt_mul_of_pos_left ylt (sub_pos.mpr (lp.lt_of_ne (Ne.symm ne)))
  linarith [mul_le_mul_of_nonneg_left e u]

theorem trap_above {l r t : ℝ} {x p : Plane} {u v : ℝ} (lr : l < r)
    (lo : x.1 ≤ u) (hi : x.2 < t) (uv : u ≤ v) (m : p ∈ trap l r (u,t) (v,t))
    (z : p ∈ segment ℝ (l,x.1) (r,x.2)) : p = (l,u) := by
  have low := (trap_lines (x := (u,t)) (y := (v,t)) lr uv le_rfl m).2.2.1
  obtain ⟨a,b,ha,hb,h,rfl⟩ := z
  rw [over_blend _ _ _ _ _ h,over_left,over_right] at low
  have wl := sub_pos.mpr lr
  have first := mul_nonpos_of_nonneg_of_nonpos ha
    (mul_nonpos_of_nonneg_of_nonpos wl.le (sub_nonpos.mpr lo))
  have bz : b = 0 := by
    by_contra ne
    have second := mul_neg_of_pos_of_neg (hb.lt_of_ne (Ne.symm ne))
      (mul_neg_of_pos_of_neg wl (sub_neg.mpr hi))
    exact (not_lt_of_ge low) (add_neg_of_nonpos_of_neg first second)
  have az : a = 1 := by linarith
  have x₁ : x.1 = u := by
    rw [az,bz,one_mul,zero_mul,add_zero] at low
    exact lo.antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right low wl))
  rw [az,bz,one_smul,zero_smul,add_zero,x₁]

end
end WeakSakuma.Sweep
end
