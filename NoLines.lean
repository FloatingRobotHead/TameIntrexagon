module
public import SakumaIII

/-!
# Avoiding finitely many affine lines in three dimensions

For each endpoint and each forbidden line choose a plane containing
both. A point off all these planes joins to the endpoints by straight
segments missing the lines. The argument also covers constant lines.
-/
@[expose] public section
namespace WeakSakuma
open Set Metric
noncomputable section
variable {I : Type} [Fintype I] (a b : I → R3)

omit [Fintype I] in
private theorem lines_planes (x : R3) :
    ∃ p : I → PlaneTest, ∀ i, (p i).eval x = 0 ∧ ∀ t : ℝ, (p i).eval (a i + t • b i) = 0 := by
  choose p h using fun i => PlaneTest.contains (a i) (b i) (x - a i)
  exact ⟨p,fun i => ⟨by simpa using h i 0 1,fun t => by simpa using h i t 0⟩⟩

theorem lines_dense : Dense {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} := by
  obtain ⟨p,h⟩ := lines_planes a b 0
  apply (PlaneTest.avoid (finite_range p)).mono
  intro z hz
  rintro ⟨i,t,rfl⟩
  exact hz _ (mem_range_self i) ((h i).2 t)

omit [Fintype I] in
private theorem line_segment {y z : R3}
    (hy : ¬ ∃ i : I, ∃ t : ℝ, y = a i + t • b i) (p : I → PlaneTest)
    (h : ∀ i, (p i).eval y = 0 ∧ ∀ t : ℝ, (p i).eval (a i + t • b i) = 0)
    (hz : ∀ i, (p i).eval z ≠ 0) :
    segment ℝ y z ⊆ {w | ¬ ∃ i : I, ∃ t : ℝ, w = a i + t • b i} := by
  rintro _ ⟨u,v,_,_,sum,rfl⟩ ⟨i,t,eq⟩
  have zero := (h i).2 t
  rw [← eq,(p i).eval_mix _ _ sum,(h i).1,mul_zero,zero_add] at zero
  have ev := (mul_eq_zero.mp zero).resolve_right (hz i)
  have eu : u = 1 := by simpa [ev] using sum
  exact hy ⟨i,t,by simpa [eu,ev] using eq⟩

theorem no_lines (x : R3) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r \ {z | ∃ i : I, ∃ t : ℝ, z = a i + t • b i}) := by
  apply isPreconnected_of_forall_pair
  intro y hy w hw
  obtain ⟨p,hp⟩ := lines_planes a b y
  obtain ⟨q,hq⟩ := lines_planes a b w
  obtain ⟨z,hz,free⟩ :=
    (PlaneTest.avoid ((finite_range p).union (finite_range q))).inter_open_nonempty
      (ball x r) isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨segment ℝ y z ∪ segment ℝ w z,union_subset ?_ ?_,
    Or.inl (left_mem_segment _ _ _),Or.inr (left_mem_segment _ _ _),
    (convex_segment y z).isPreconnected.union z (right_mem_segment _ _ _)
      (right_mem_segment _ _ _) (convex_segment w z).isPreconnected⟩
  · intro t ht
    exact ⟨(convex_ball x r).segment_subset hy.1 hz ht,
      line_segment a b hy.2 p hp (fun i => free _ (Or.inl (mem_range_self i))) ht⟩
  intro t ht
  exact ⟨(convex_ball x r).segment_subset hw.1 hz ht,
    line_segment a b hw.2 q hq (fun i => free _ (Or.inr (mem_range_self i))) ht⟩

end
end WeakSakuma
end
