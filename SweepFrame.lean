module
public import SweepBase
public import PolyImage

/-!
# The polygon at an intermediate point of a rectangular sweep

Two straight segments cross a vertical strip. Their left endpoints
are joined along the old side. Their right endpoints are joined around
the outside of the rectangle. The upper segment ends at the top
right corner of the strip.
-/
@[expose] public section
namespace WeakSakuma.Sweep
open Set
noncomputable section

variable {l r w b t u v : ℝ} {x y p : Plane}

def vert (l b t : ℝ) : Set Plane := {p | p.1 = l ∧ b ≤ p.2 ∧ p.2 ≤ t}
def horiz (b l r : ℝ) : Set Plane := {p | p.2 = b ∧ l ≤ p.1 ∧ p.1 ≤ r}
def seam (l r : ℝ) (x : Plane) : Set Plane := segment ℝ (l,x.1) (r,x.2)

theorem between {s t z : ℝ} (st : s ≤ t) :
    (∃ k : ℝ, k ∈ Icc 0 1 ∧ s + k * (t-s) = z) ↔ s ≤ z ∧ z ≤ t := by
  constructor
  · rintro ⟨k,⟨a,c⟩,rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg a (sub_nonneg.mpr st)),by
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr st) c]⟩
  rintro ⟨a,c⟩
  rcases st.eq_or_lt with eq|lt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have pos := sub_pos.mpr lt
  exact ⟨(z-s)/(t-s),⟨div_nonneg (sub_nonneg.mpr a) pos.le,
    (div_le_one pos).mpr (by linarith)⟩,
    by rw [div_mul_cancel₀ _ pos.ne']; ring⟩

theorem seg_vert (l : ℝ) (h : b ≤ t) : segment ℝ (l,t) (l,b) = vert l b t := by
  rw [segment_symm,segment_eq_image']
  ext p
  simp only [mem_image,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,
    sub_self,mul_zero,add_zero,Prod.ext_iff,vert,mem_setOf_eq]
  constructor
  · rintro ⟨k,hk,m,n⟩
    exact ⟨m.symm,(between h).mp ⟨k,hk,n⟩⟩
  rintro ⟨e,pb,pt⟩
  obtain ⟨k,hk,n⟩ := (between h).mpr ⟨pb,pt⟩
  exact ⟨k,hk,e.symm,n⟩

theorem seg_horiz (b : ℝ) (h : l ≤ r) : segment ℝ (l,b) (r,b) = horiz b l r := by
  rw [segment_eq_image']
  ext p
  simp only [mem_image,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,
    sub_self,mul_zero,add_zero,Prod.ext_iff,horiz,mem_setOf_eq]
  constructor
  · rintro ⟨k,hk,m,n⟩
    exact ⟨n.symm,(between h).mp ⟨k,hk,m⟩⟩
  rintro ⟨e,pb,pt⟩
  obtain ⟨k,hk,n⟩ := (between h).mpr ⟨pb,pt⟩
  exact ⟨k,hk,n,e.symm⟩

theorem seam_const (h : l ≤ r) (b : ℝ) : seam l r (b,b) = horiz b l r :=
  seg_horiz _ h

theorem vert_split (x : ℝ) (uv : b ≤ u) (vt : u ≤ t) :
    vert x b t = vert x b u ∪ vert x u t := by
  ext q
  simp only [vert,mem_setOf_eq,mem_union]
  grind

def frame (r w b t : ℝ) := horiz b r w ∪ horiz t r w ∪ vert w b t

def track (l r w b t : ℝ) (x : Plane) (u : ℝ) :=
  frame r w b t ∪ vert r b x.2 ∪ vert l x.1 u ∪ seam l r x ∪ seam l r (u,t)

def lowerRest (l r w b t : ℝ) (x y : Plane) :=
  frame r w b t ∪ vert r b x.2 ∪ vert l y.1 t ∪ seam l r (t,t)

def topRest (l r w b t : ℝ) (x : Plane) (u : ℝ) :=
  frame r w b t ∪ vert r b x.2 ∪ vert l x.1 u ∪ seam l r x

def lastRest (r w b t : ℝ) (x : Plane) := frame r w b t ∪ vert r b x.2

theorem start (a : l ≤ r) (c : r ≤ w) (h : b ≤ t) :
    track l r w b t (b,b) t = rectRim l w b t := by
  ext p
  simp only [track,frame,seam_const a,rectRim,horiz,vert,mem_union,mem_setOf_eq]
  grind

theorem finish (c : r ≤ w) (h : b ≤ x.2) (k : x.2 ≤ t) :
    lastRest r w b t x ∪ segment ℝ (r,t) (r,x.2) = rectRim r w b t := by
  rw [seg_vert _ k]
  ext p
  simp only [lastRest,frame,rectRim,horiz,vert,mem_union,mem_setOf_eq]
  grind

theorem lower_old (c : x.1 ≤ y.1) (e : y.1 ≤ t) :
    track l r w b t x t = lowerRest l r w b t x y ∪
      (segment ℝ (l,y.1) (l,x.1) ∪ segment ℝ (l,x.1) (r,x.2)) := by
  rw [seg_vert _ c]
  unfold track lowerRest
  rw [vert_split l c e]
  unfold seam
  ac_rfl

theorem lower_new (c : b ≤ x.2) (e : x.2 ≤ y.2) :
    track l r w b t y t = lowerRest l r w b t x y ∪
      (segment ℝ (l,y.1) (r,y.2) ∪ segment ℝ (r,y.2) (r,x.2)) := by
  rw [seg_vert _ e]
  unfold track lowerRest
  rw [vert_split r c e]
  unfold seam
  ac_rfl

theorem upper_old (c : x.1 ≤ u) (e : u ≤ v) :
    track l r w b t x v = topRest l r w b t x u ∪
      (segment ℝ (l,v) (l,u) ∪ segment ℝ (l,v) (r,t)) := by
  rw [seg_vert _ e]
  unfold track topRest
  rw [vert_split l c e]
  unfold seam
  simp only
  ac_rfl

theorem upper_new :
    track l r w b t x u = topRest l r w b t x u ∪ segment ℝ (l,u) (r,t) := rfl

theorem last_old (c : x.1 ≤ u) :
    track l r w b t x u = lastRest r w b t x ∪
      ((segment ℝ (l,u) (l,x.1) ∪ segment ℝ (l,x.1) (r,x.2)) ∪
        segment ℝ (l,u) (r,t)) := by
  rw [seg_vert _ c]
  unfold track lastRest seam
  simp only
  ac_rfl

end
end WeakSakuma.Sweep
end
