module
public import CellSlide

/-!
# Last moves on a strip

When the right side has positive length the three other sides can
be collapsed onto it. If the right side has shrunk to a point,
one can instead collapse the left and upper sides to the lower edge.
-/
@[expose] public section
namespace WeakSakuma
open Set Function CellSlide
noncomputable section
namespace CellSlide
variable {l r L U R V : ℝ}

def side (l r U R : ℝ) (p : Plane) := (r-l) * (p.2-U) - (R-U) * (p.1-l)

theorem side_blend (p q : Plane) {u v : ℝ} (hs : u+v=1) :
    side l r U R (u • p + v • q) = u * side l r U R p + v * side l r U R q := by
  rw [show u=1-v by linarith]
  simp only [side,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

theorem below (lr : l < r) (left : L ≤ U)
    {p : Plane} (hp : p ∈ convexHull ℝ {(l,U),(l,L),(r,R)}) :
    side l r U R p ≤ 0 := by
  have cv : Convex ℝ {q | side l r U R q ≤ 0} := by
    intro a ha b hb u v hu hv hs
    change side l r U R (u • a + v • b) ≤ 0
    rw [side_blend _ _ hs]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha) (mul_nonpos_of_nonneg_of_nonpos hv hb)
  have sub : ({(l,U),(l,L),(r,R)} : Set Plane) ⊆ {q | side l r U R q ≤ 0} := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_setOf_eq,side]
    exact ⟨by simp,by simpa using (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lr.le) (sub_nonpos.mpr left)),by nlinarith⟩
  exact convexHull_min sub cv hp

theorem side_pos (lr : l < r) (right : R < V) : 0 < side l r U R (r,V) := by
  exact (mul_pos (sub_pos.mpr lr) (sub_pos.mpr right)).trans_eq (by unfold side; ring)

theorem cut_touch (lr : l < r) (left : L ≤ U) (right : R < V)
    {p : Plane} (hp : p ∈ convexHull ℝ {(l,U),(l,L),(r,R)})
    (h : p ∈ segment ℝ (l,U) (r,V)) : p = (l,U) := by
  obtain ⟨u,v,_,hv,hs,rfl⟩ := h
  have le := below lr left hp
  rw [side_blend _ _ hs,show side l r U R (l,U) = 0 by simp [side],mul_zero,zero_add] at le
  have eq : v = 0 := hv.eq_or_lt.elim Eq.symm fun h =>
    False.elim ((mul_pos h (side_pos lr right)).not_ge le)
  simp only [eq,add_zero] at hs
  rw [eq,hs,zero_smul,one_smul,add_zero]

theorem final_ind (lr : l < r) (right : R < V) (U : ℝ) :
    ∀ s t : ℝ, s • ((r,R) - (r,V)) + t • ((l,U) - (r,V)) = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_zero,Prod.snd_zero,smul_eq_mul,sub_self,mul_zero,zero_add] at x y
  have ht := (mul_eq_zero.mp x).resolve_right (sub_ne_zero.mpr lr.ne)
  rw [ht,zero_mul,add_zero] at y
  exact ⟨(mul_eq_zero.mp y).resolve_right (sub_ne_zero.mpr right.ne),ht⟩

end CellSlide


theorem cell_collapse {l r L U R V : ℝ} (lr : l < r) (left : L ≤ U) (right : R < V)
    {d : Plane → R3} {S : Set R3} (poly : Polygonal S)
    (inj : InjOn d (convexHull ℝ {(l,U),(l,L),(r,R),(r,V)}))
    (aff : ∃ c i j : R3, ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,R),(r,V)},
      d p = c + p.1 • i + p.2 • j)
    (meet : ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,R),(r,V)},
      d p ∈ S → p = (r,V) ∨ p = (r,R)) :
    AmbientIsotopic
      (S ∪ d '' ((segment ℝ (l,U) (l,L) ∪ segment ℝ (l,L) (r,R)) ∪ segment ℝ (l,U) (r,V)))
      (S ∪ d '' segment ℝ (r,V) (r,R)) := by
  let K := convexHull ℝ {(l,U),(l,L),(r,R),(r,V)}
  let D := convexHull ℝ {(l,U),(l,L),(r,R)}
  have ck : Convex ℝ K := convex_convexHull _ _
  have cd : Convex ℝ D := convex_convexHull _ _
  have dk : D ⊆ K := convexHull_mono (by simp [insert_subset_iff])
  have ha : (l,U) ∈ D := subset_convexHull _ _ (by simp)
  have hb : (r,R) ∈ D := subset_convexHull _ _ (by simp)
  have hx : (l,L) ∈ D := subset_convexHull _ _ (by simp)
  have hy : (r,V) ∈ K := subset_convexHull _ _ (by simp)
  let Z := S ∪ d '' segment ℝ (l,U) (r,V)
  have z : Polygonal Z := by
    unfold Z
    rw [image_segment ck aff (dk ha) hy]
    exact poly.union (Polygonal.segment _ _)
  have zd (p : Plane) (hp : p ∈ D) (m : d p ∈ Z) : p = (l,U) ∨ p = (r,R) := by
    rcases m with h|⟨q,hq,eq⟩
    · right
      refine (meet p (dk hp) h).resolve_left ?_
      intro e
      have le := below lr left hp
      rw [e] at le
      exact (side_pos lr right).not_ge le
    have e := inj (ck.segment_subset (dk ha) hy hq) (dk hp) eq
    subst q
    exact Or.inl (cut_touch lr left right hp hq)
  have fd : Formula D d := by
    obtain ⟨c,i,j,h⟩ := aff
    exact ⟨c,i,j,fun p hp => h p (dk hp)⟩
  have first : AmbientIsotopic (Z ∪ d '' (segment ℝ (l,U) (l,L) ∪ segment ℝ (l,L) (r,R)))
      (Z ∪ d '' segment ℝ (l,U) (r,R)) := by
    rcases left.eq_or_lt with eq|lt
    · rw [eq,segment_same,singleton_union,insert_eq_of_mem (left_mem_segment _ _ _)]
      exact .refl _
    exact CellSlide.replace z cd fd (inj.mono dk) ha hb hx zd
      (vertical lr.ne (Or.inl ⟨rfl,lt.ne⟩))
  have last := CellSlide.replace poly ck aff inj hy (dk hb) (dk ha) meet
    (final_ind lr right U)
  rw [segment_symm ℝ (r,V) (l,U),image_union,← union_assoc] at last
  rw [image_union,union_comm (d '' (segment ℝ (l,U) (l,L) ∪ segment ℝ (l,L) (r,R))),← union_assoc]
  exact first.trans last

theorem cell_top {l r L U t : ℝ} (lr : l < r) (left : L ≤ U)
    {d : Plane → R3} {S : Set R3} (poly : Polygonal S)
    (inj : InjOn d (convexHull ℝ {(l,U),(l,L),(r,t),(r,t)}))
    (aff : ∃ c i j : R3, ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,t),(r,t)},
      d p = c + p.1 • i + p.2 • j)
    (meet : ∀ p ∈ convexHull ℝ {(l,U),(l,L),(r,t),(r,t)},
      d p ∈ S → p = (l,L) ∨ p = (r,t)) :
    AmbientIsotopic (S ∪ d '' (segment ℝ (l,U) (l,L) ∪ segment ℝ (l,U) (r,t)))
      (S ∪ d '' segment ℝ (l,L) (r,t)) := by
  let K := convexHull ℝ {(l,U),(l,L),(r,t),(r,t)}
  have ck : Convex ℝ K := convex_convexHull _ _
  have ha : (l,U) ∈ K := subset_convexHull _ _ (by simp)
  have hb : (r,t) ∈ K := subset_convexHull _ _ (by simp)
  have hx : (l,L) ∈ K := subset_convexHull _ _ (by simp)
  rcases left.eq_or_lt with eq|lt
  · rw [eq,segment_same,singleton_union,insert_eq_of_mem (left_mem_segment _ _ _)]
    exact .refl _
  rw [segment_symm ℝ (l,U) (l,L)]
  exact CellSlide.replace poly ck aff inj hx hb ha meet
    (vertical lr.ne (Or.inl ⟨rfl,lt.ne'⟩))

end
end WeakSakuma
end
