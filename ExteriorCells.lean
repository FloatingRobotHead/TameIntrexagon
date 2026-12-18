module
public import PlaneCover

/-!
# The compact exterior as a union of closed cells

The walls containing the boundary may extend well beyond the boundary.
At a point lying on several walls we take an off-wall point on the
specified open side first. Every weak sign specialization of the original
point can be approached along a segment from that off-wall point. This
also proves the corresponding closed-tube assertion with the sides reversed.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

namespace PlaneTest

variable {S : Set PlaneTest} {A B : Set R3} {x y : R3}

/-- A point in the closure of an open set can be approached from that
set while avoiding every wall and preserving each previously strict sign. -/
theorem strict_near (hs : S.Finite) (op : IsOpen A) (hx : x ∈ closure A) :
    ∃ q ∈ A, ∀ p ∈ S, p.eval q ≠ 0 ∧
      (0 < p.eval x → 0 < p.eval q) ∧ (p.eval x < 0 → p.eval q < 0) := by
  let region (p : PlaneTest) :=
    {z | (0 < p.eval x → 0 < p.eval z) ∧ (p.eval x < 0 → p.eval z < 0)}
  have o (p : PlaneTest) : IsOpen (region p) := by
    rcases lt_trichotomy (p.eval x) 0 with n|e|t
    · have eq : region p = {z | p.eval z < 0} := by ext; simp [region,n,n.not_gt]
      rw [eq]
      exact isOpen_lt p.eval_cont continuous_const
    · simp [region,e]
    have eq : region p = {z | 0 < p.eval z} := by ext; simp [region,t,t.not_gt]
    rw [eq]
    exact isOpen_lt continuous_const p.eval_cont
  have op' := hs.isOpen_biInter (fun p _ => o p)
  have near := mem_closure_iff.mp hx _ op' (mem_iInter₂.mpr fun _ _ => ⟨id,id⟩)
  obtain ⟨q,⟨h,hq⟩,away⟩ := (avoid hs).inter_open_nonempty _ (op'.inter op) near
  exact ⟨q,hq,fun p hp => ⟨away p hp,mem_iInter₂.mp h p hp⟩⟩

/-- Specializing signs preserves either closed side of the boundary.
In particular no point of such a cell can enter the other open side,
even when the entire cell lies in a boundary plane. -/
theorem closure_specialize (hs : S.Finite) (oa : IsOpen A) (ob : IsOpen B)
    (dis : Disjoint A B)
    (cover : ∀ z, z ∉ A → z ∉ B → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ closure A)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ closure A := by
  obtain ⟨q,hq,sign⟩ := strict_near hs oa hx
  let path (t : ℝ) := (1-t) • q + t • y
  have cont : Continuous path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have avoids (t : ℝ) (ht : t ∈ Ico 0 1) (p : PlaneTest) (hp : p ∈ S) :
      p.eval (path t) ≠ 0 := by
    unfold path
    rw [p.eval_mix _ _ (sub_add_cancel 1 t)]
    obtain ⟨nz,plus,minus⟩ := sign p hp
    rcases nz.lt_or_gt with n|u
    · have s := neg p hp (le_of_not_gt fun e => n.not_gt (plus e))
      exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) n)
        (mul_nonpos_of_nonneg_of_nonpos ht.1 s)).ne
    have s := pos p hp (le_of_not_gt fun e => u.not_gt (minus e))
    exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) u)
      (mul_nonneg ht.1 s)).ne'
  have one_side : path '' Ico 0 1 ⊆ A ∪ B := by
    rintro _ ⟨t,ht,rfl⟩
    by_contra e
    obtain ⟨p,hp,z⟩ := cover (path t) (fun h => e (Or.inl h)) (fun h => e (Or.inr h))
    exact avoids t ht p hp z
  have within : path '' Ico 0 1 ⊆ A := by
    intro z hz
    rcases one_side hz with h|h
    · exact h
    have hit : (path '' Ico 0 1 ∩ A).Nonempty :=
      ⟨q,⟨0,⟨le_rfl,zero_lt_one⟩,by simp [path]⟩,hq⟩
    obtain ⟨w,_,a,b⟩ := (isPreconnected_Ico.image path cont.continuousOn)
      A B oa ob one_side hit ⟨z,hz,h⟩
    exact False.elim (disjoint_left.mp dis a b)
  apply closure_mono within
  apply image_closure_subset_closure_image cont
  refine ⟨1,?_,by simp [path]⟩
  rw [closure_Ico zero_ne_one]
  exact ⟨zero_le_one,le_rfl⟩

end PlaneTest

variable {F : Domain → R3} {S : Set PlaneTest} {x y : R3} {R : ℝ}

theorem outer_tube_closure (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    closure (F '' Tube)ᶜ = (F '' OpenTube)ᶜ := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine Subset.antisymm (closure_minimal (compl_subset_compl.mpr sub)
    (unit_open F cf hi ho).isClosed_compl) ?_
  intro x hx
  obtain ⟨H,c,z,out,_⟩ := exists_push F cf hi ho
  let u : Radial.exterior F := ⟨x,hx⟩
  let path : I → R3 := fun t => H (t,u)
  have cont : Continuous path := c.comp (continuous_id.prodMk continuous_const)
  have good : path '' Ioc 0 1 ⊆ (F '' Tube)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact out t ht.1 u
  apply closure_mono good
  apply image_closure_subset_closure_image cont
  refine ⟨0,?_,z u⟩
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩

theorem tube_cells (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (hs : S.Finite)
    (cover : ∀ z ∈ F '' Tube, z ∉ F '' OpenTube → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ F '' Tube)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ F '' Tube := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  have cl : closure (F '' OpenTube) = F '' Tube := by
    refine Subset.antisymm (closure_minimal sub (compact_tube.image cf).isClosed) ?_
    rw [← tube_closure]
    exact image_closure_subset_closure_image cf
  rw [← cl] at hx ⊢
  exact PlaneTest.closure_specialize hs (unit_open F cf hi ho)
    (compact_tube.image cf).isClosed.isOpen_compl
    (disjoint_left.mpr fun _ h g => g (sub h))
    (fun z a b => cover z (not_not.mp b) a) hx pos neg

theorem exterior_cells (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (hs : S.Finite)
    (cover : ∀ z ∈ F '' Tube, z ∉ F '' OpenTube → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ exterior F R) (hy : y ∈ Metric.closedBall (0:R3) R)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ exterior F R := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  have xmem : x ∈ closure (F '' Tube)ᶜ := by
    rw [outer_tube_closure cf hi ho]
    exact hx.2
  have ymem := PlaneTest.closure_specialize hs (compact_tube.image cf).isClosed.isOpen_compl
    (unit_open F cf hi ho) (disjoint_left.mpr fun _ h g => h (sub g))
    (fun z a b => cover z (not_not.mp a) b) xmem pos neg
  rw [outer_tube_closure cf hi ho] at ymem
  exact ⟨hy,ymem⟩

end
end WeakSakuma
end
