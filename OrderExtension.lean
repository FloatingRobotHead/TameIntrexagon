module

public import OrderEnvelope
public import MonoMotion

@[expose] public section

/-!
# Extending a prescribed order along all vertical lines at once

First extend nondecreasing data using a compact minimum with a penalty
for moving across lines or upwards. For strictly ordered data, apply the
construction in both directions. The two resulting ambient motions meet
at the sum of the old and new heights.
-/
namespace Tame.PairArc
open Set
noncomputable section
variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

private def cost (p q : E) : ℝ := dist p.2 q.2 + max (p.1 - q.1) 0

private theorem cost_cont : Continuous (Function.uncurry cost) := by
  unfold Function.uncurry cost
  fun_prop

private theorem cost_zero {p q : E} (e : cost p q = 0) : p.2 = q.2 ∧ p.1 ≤ q.1 := by
  unfold cost at e
  have h : 0 ≤ max (p.1 - q.1) 0 := le_max_right _ _
  have d : 0 ≤ dist p.2 q.2 := dist_nonneg
  exact ⟨dist_eq_zero.mp (by linarith),by linarith [le_max_left (p.1-q.1) 0]⟩

theorem mono_extension (u : A → E) (v : A → ℝ) (cu : Continuous u) (cv : Continuous v)
    (ord : ∀ a b, (u a).2 = (u b).2 → (u a).1 ≤ (u b).1 → v a ≤ v b) :
    ∃ B : E → ℝ, Continuous B ∧ (∀ z : ℂ, Monotone (fun x : ℝ => B (x,z))) ∧
      ∀ a, B (u a) = v a := by
  let f (q : A × A) := cost (u q.1) (u q.2)
  let g (q : A × A) := v q.1 - v q.2
  have cf : Continuous f := cost_cont.comp ((cu.comp continuous_fst).prodMk (cu.comp continuous_snd))
  have cg : Continuous g := (cv.comp continuous_fst).sub (cv.comp continuous_snd)
  have nn : ∀ a, 0 ≤ f a := fun _ => add_nonneg dist_nonneg (le_max_right _ _)
  have eq : ∀ a, f a = 0 → g a ≤ 0 := by
    intro a h
    obtain ⟨e,l⟩ := cost_zero (p := u a.1) (q := u a.2) h
    exact sub_nonpos.mpr (ord _ _ e l)
  obtain ⟨w,cw,mw,zw,bound⟩ := continuous_majorant cf cg nn eq
  let V (p : E) (a : A) := v a + w (cost p (u a))
  have cV : Continuous (Function.uncurry V) :=
    (cv.comp continuous_snd).add (cw.comp (cost_cont.comp
      (continuous_fst.prodMk (cu.comp continuous_snd))))
  have low (p) : BddBelow (V p '' univ) :=
    (isCompact_univ.image (cV.comp (continuous_const.prodMk continuous_id))).bddBelow
  refine ⟨fun p => sInf (V p '' univ),isCompact_univ.continuous_sInf (f := V) cV,?_,?_⟩
  · intro z x y le
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨a,_,rfl⟩
    refine le_trans (csInf_le (low (x,z)) (mem_image_of_mem _ (mem_univ a))) ?_
    exact add_le_add le_rfl (mw (add_le_add le_rfl
      (max_le_max (sub_le_sub le le_rfl) le_rfl)))
  · intro a
    apply le_antisymm
    · refine le_trans (csInf_le (low (u a)) (mem_image_of_mem _ (mem_univ a))) ?_
      simp [V,cost,zw]
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨b,_,rfl⟩
    exact (sub_le_iff_le_add'.mp (bound (a,b)))

theorem ordered_motion {S : Set E} (c : IsCompact S) (ne : S.Nonempty)
    (h : E → ℝ) (ch : Continuous h)
    (ord : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → x.1 < y.1 → h x < h y) :
    Motion S ((fun x : E => (h x,x.2)) '' S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp c
  letI : Nonempty S := ne.to_subtype
  let u (a : S) := a.val
  let v (a : S) := (h a.val,a.val.2)
  have cu : Continuous u := continuous_subtype_val
  have cv : Continuous v := (ch.comp cu).prodMk cu.snd
  have fw : ∀ a b, (u a).2 = (u b).2 → (u a).1 ≤ (u b).1 → (v a).1 ≤ (v b).1 := by
    intro a b e l
    rcases l.eq_or_lt with le|lt
    · exact le_of_eq (congrArg h (Prod.ext le e))
    exact (ord _ a.property _ b.property e lt).le
  have bw : ∀ a b, (v a).2 = (v b).2 → (v a).1 ≤ (v b).1 → (u a).1 ≤ (u b).1 := by
    intro a b e l
    exact le_of_not_gt fun lt => l.not_gt (ord _ b.property _ a.property e.symm lt)
  obtain ⟨F,cF,mF,eF⟩ := mono_extension u _ cu cv.fst fw
  obtain ⟨G,cG,mG,eG⟩ := mono_extension v _ cv cu.fst bw
  apply (add_mono_motion F cF mF S).trans
  apply Motion.symm
  have back := add_mono_motion G cG mG ((fun x : E => (h x,x.2)) '' S)
  rw [image_image] at back
  convert back using 1
  apply image_congr
  intro x hx
  have l : F x = h x := eF ⟨x,hx⟩
  have r : G (h x,x.2) = x.1 := eG ⟨x,hx⟩
  simp only [l,r,add_comm]

end
end Tame.PairArc
