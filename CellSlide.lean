module
public import Corner

/-!
# Moving the boundary across one convex trapezoid

The diagonal between the two retained endpoints splits the move into two
triangle moves. A vertical side is allowed to collapse at a vertex.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section
namespace CellSlide
variable {K : Set Plane} {d : Plane → R3} {a b x : Plane}

/-- Coordinates of a convex combination, with the coefficient at a implicit. -/
def point {E : Type} [AddCommGroup E] [Module ℝ E] (a b x : E) (u v : ℝ) :=
  (1-u-v) • a + u • b + v • x

theorem point_mem (ck : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ K)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) :
    point a b x u v ∈ K := by
  have eq := ck.sum_mem (t := Finset.univ) (z := ![a,b,x]) (w := ![1-u-v,u,v])
    (by simp [Fin.forall_fin_succ,hu,hv]; linarith)
    (by simp [Fin.sum_univ_succ])
    (by simp [Fin.forall_fin_succ,ha,hb,hx])
  simpa [point,Fin.sum_univ_succ,add_assoc] using eq

def Formula (K : Set Plane) (d : Plane → R3) :=
  ∃ c i j : R3, ∀ p ∈ K, d p = c + p.1 • i + p.2 • j

theorem point_map (ck : Convex ℝ K) (f : Formula K d)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ K)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) :
    d (point a b x u v) = point (d a) (d b) (d x) u v := by
  obtain ⟨c,i,j,h⟩ := f
  rw [h _ (point_mem ck ha hb hx hu hv hs),h _ ha,h _ hb,h _ hx]
  simp only [point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

theorem blend (ck : Convex ℝ K) (f : Formula K d) (ha : a ∈ K) (hb : b ∈ K)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    d (u • a + v • b) = u • d a + v • d b := by
  have h := point_map ck f ha hb ha hv (le_refl 0) (by linarith)
  simpa only [point,sub_zero,show 1-v=u by linarith,zero_smul,add_zero] using h

theorem image_convex (ck : Convex ℝ K) (f : Formula K d) : Convex ℝ (d '' K) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv hs
  exact ⟨_,ck ha hb hu hv hs,blend ck f ha hb hu hv hs⟩

theorem image_segment (ck : Convex ℝ K) (f : Formula K d) (ha : a ∈ K) (hb : b ∈ K) :
    d '' segment ℝ a b = segment ℝ (d a) (d b) := by
  ext z
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,hs,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,hs,(blend ck f ha hb hu hv hs).symm⟩
  rintro ⟨u,v,hu,hv,hs,rfl⟩
  exact ⟨_,⟨u,v,hu,hv,hs,rfl⟩,blend ck f ha hb hu hv hs⟩

theorem triangle_clear (ck : Convex ℝ K) (f : Formula K d) (ha : a ∈ K) (hb : b ∈ K)
    (hx : x ∈ K) {S : Set R3} (meet : ∀ p ∈ K, d p ∈ S → p = a ∨ p = b) :
    ∀ z ∈ S, z ∈ convexHull ℝ ({d a,d x,d b} : Set R3) → z = d a ∨ z = d b := by
  have sub : ({d a,d x,d b} : Set R3) ⊆ d '' K := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image_of_mem d ha,mem_image_of_mem d hx,mem_image_of_mem d hb⟩
  intro z hz ht
  obtain ⟨p,hp,rfl⟩ := convexHull_min sub (image_convex ck f) ht
  exact (meet p hp hz).imp (congrArg d) (congrArg d)

theorem shift {E : Type} [AddCommGroup E] [Module ℝ E] (a b x : E) (e s t : ℝ) :
    point a b x (1/4 + e*s) (1/4 + e*t) - point a b x (1/4) (1/4) =
      e • (s • (b-a) + t • (x-a)) := by
  unfold point
  module

/-- Any dependence could be scaled down to a collision of two points
inside this triangle. This uses no condition on the affine formula
away from the closed trapezoid. -/
theorem independent (ck : Convex ℝ K) (f : Formula K d) (inj : InjOn d K)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ K)
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0) :
    ∀ s t : ℝ, s • (d b-d a) + t • (d x-d a) = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  let D := 4 * (|s| + |t| + 1)
  have hd : 0 < D := by unfold D; positivity
  let e := D⁻¹
  have he : e ≠ 0 := (inv_pos.mpr hd).ne'
  have bound (r : ℝ) (hr : |r| ≤ |s| + |t|) : |e * r| ≤ 1/4 := by
    rw [show e = D⁻¹ from rfl,inv_mul_eq_div,abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by unfold D; linarith)
  have bs := abs_le.mp (bound s (by linarith [abs_nonneg t]))
  have bt := abs_le.mp (bound t (by linarith [abs_nonneg s]))
  have p : 0 ≤ 1/4 + e*s := by linarith
  have q : 0 ≤ 1/4 + e*t := by linarith
  have r : (1/4 + e*s) + (1/4 + e*t) ≤ 1 := by linarith
  have z : (0:ℝ) ≤ 1/4 := by norm_num
  have w : (1:ℝ)/4 + 1/4 ≤ 1 := by norm_num
  have eq := inj (point_mem ck ha hb hx p q r) (point_mem ck ha hb hx z z w) (by
    rw [point_map ck f ha hb hx p q r,point_map ck f ha hb hx z z w]
    apply sub_eq_zero.mp
    rw [shift,h,smul_zero])
  apply ind
  have zero := sub_eq_zero.mpr eq
  rw [shift,smul_eq_zero] at zero
  exact zero.resolve_left he

theorem vertical {a b x : Plane} (diff : a.1 ≠ b.1)
    (loc : x.1 = a.1 ∧ x.2 ≠ a.2 ∨ x.1 = b.1 ∧ x.2 ≠ b.2) :
    ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  have eq := congrArg Prod.fst h
  have eq' := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_zero,Prod.snd_zero,smul_eq_mul] at eq eq'
  have ne := sub_ne_zero.mpr diff.symm
  rcases loc with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx,sub_self,mul_zero,add_zero] at eq
    have u := (mul_eq_zero.mp eq).resolve_right ne
    rw [u,zero_mul,zero_add] at eq'
    exact ⟨u,(mul_eq_zero.mp eq').resolve_right (sub_ne_zero.mpr hy)⟩
  rw [hx,← add_mul] at eq
  have u := (mul_eq_zero.mp eq).resolve_right ne
  have v : t * (x.2-b.2) = 0 := by
    rw [show s = -t by linarith] at eq'
    linarith
  have w := (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr hy)
  exact ⟨by linarith,w⟩

end CellSlide



namespace CellSlide
variable {K : Set Plane} {d : Plane → R3} {a b x : Plane}

theorem replace {S : Set R3} (poly : Polygonal S)
    (ck : Convex ℝ K) (f : Formula K d) (inj : InjOn d K)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ K)
    (meet : ∀ p ∈ K, d p ∈ S → p = a ∨ p = b)
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0) :
    AmbientIsotopic (S ∪ d '' (segment ℝ a x ∪ segment ℝ x b))
      (S ∪ d '' segment ℝ a b) := by
  rw [image_union,image_segment ck f ha hx,image_segment ck f hx hb,image_segment ck f ha hb]
  exact corner_slide poly (independent ck f inj ha hb hx ind) (triangle_clear ck f ha hb hx meet)

end CellSlide

open CellSlide

/-- Slide the two sides of a trapezoid to the other two sides,
with either vertical side allowed to have length zero. -/
theorem cell_slide {l r L U R V : ℝ} (lr : l < r) (left : L ≤ U) (right : R ≤ V)
    {d : Plane → R3} {S : Set R3} (poly : Polygonal S)
    (inj : InjOn d (convexHull ℝ {(l,U),(l,L),(r,R),(r,V)}))
    (aff : ∃ c i j : R3, ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,R),(r,V)},
      d p = c + p.1 • i + p.2 • j)
    (meet : ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,R),(r,V)},
      d p ∈ S → p = (l,U) ∨ p = (r,R)) :
    AmbientIsotopic (S ∪ d '' (segment ℝ (l,U) (l,L) ∪ segment ℝ (l,L) (r,R)))
      (S ∪ d '' (segment ℝ (l,U) (r,V) ∪ segment ℝ (r,V) (r,R))) := by
  let K := convexHull ℝ {(l,U),(l,L),(r,R),(r,V)}
  have ck : Convex ℝ K := convex_convexHull _ _
  have ha : (l,U) ∈ K := subset_convexHull _ _ (by simp)
  have hb : (r,R) ∈ K := subset_convexHull _ _ (by simp)
  have hx : (l,L) ∈ K := subset_convexHull _ _ (by simp)
  have hy : (r,V) ∈ K := subset_convexHull _ _ (by simp)
  have side : AmbientIsotopic (S ∪ d '' (segment ℝ (l,U) (l,L) ∪ segment ℝ (l,L) (r,R)))
      (S ∪ d '' segment ℝ (l,U) (r,R)) := by
    rcases left.eq_or_lt with eq|lt
    · rw [eq,segment_same,singleton_union,insert_eq_of_mem (left_mem_segment _ _ _)]
      exact .refl _
    exact CellSlide.replace poly ck aff inj ha hb hx meet
      (vertical lr.ne (Or.inl ⟨rfl,lt.ne⟩))
  refine side.trans (AmbientIsotopic.symm ?_)
  rcases right.eq_or_lt with eq|lt
  · rw [eq,segment_same,union_singleton,insert_eq_of_mem (right_mem_segment _ _ _)]
    exact .refl _
  exact CellSlide.replace poly ck aff inj ha hb hy meet
    (vertical lr.ne (Or.inr ⟨rfl,lt.ne'⟩))

end
end WeakSakuma
end
