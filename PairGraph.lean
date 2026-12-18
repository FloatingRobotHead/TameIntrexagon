module

public import PairShear
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Reading a projected loop as a pair of arcs

The triangular wave has one minimum at the period seam and one maximum
halfway around the loop. It descends to a continuous height on the
embedded image, so a single shear replaces the original height by it.
-/
namespace Tame.PairArc
open Set Topology Function
noncomputable section

private def wave (t : ℝ) := min (4*t-1) (3-4*t)

private theorem wave_height (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ h : E → ℝ, Continuous h ∧ ∀ t ∈ Icc (0:ℝ) 1, h (u t) = wave t := by
  let π (x : Time) := u x.val
  have cp : Continuous π := cu.comp continuous_subtype_val
  let pr : C(Time,range π) := ⟨rangeFactorization π,cp.subtype_mk _⟩
  let b : C(Time,ℝ) := ⟨fun x => wave x.val,by unfold wave; fun_prop⟩
  have repr (x : Time) : ∃ t ∈ Ico (0:ℝ) 1, u t = π x ∧ b x = wave t := by
    rcases x.property.2.eq_or_lt with e|lt
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,by simp [π,e,show u 1 = u 0 by simpa using per 0],
        by change wave x.val = wave 0; rw [e]; norm_num [wave]⟩
    exact ⟨x.val,⟨x.property.1,lt⟩,rfl,rfl⟩
  have fac : FactorsThrough b pr := by
    intro x y h
    obtain ⟨s,hs,es,bs⟩ := repr x
    obtain ⟨t,ht,et,bt⟩ := repr y
    have xy : π x = π y := congrArg Subtype.val h
    have eq : s = t := inj hs ht (congrArg Prod.snd (es.trans (xy.trans et.symm)))
    exact bs.trans ((congrArg wave eq).trans bt.symm)
  have q : IsQuotientMap pr := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) pr.continuous
  obtain ⟨h,he⟩ := (q.lift b fac).exists_restrict_eq (isCompact_range cp).isClosed
  refine ⟨h,h.continuous,?_⟩
  intro t ht
  let x : Time := ⟨t,ht⟩
  exact (DFunLike.congr_fun he (pr x)).trans (DFunLike.congr_fun (q.lift_comp b fac) x)


theorem shear_graph (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      f (-1) = g (-1) ∧ f 1 = g 1 ∧ (∀ x ∈ Ioo (-1:ℝ) 1, f x ≠ g x) ∧
      Motion (range u) (curve f g) := by
  let a := fun t : ℝ => (t+1)/4
  let b := fun t : ℝ => 1 - (t+1)/4
  let f := fun t => (u (a t)).2
  let g := fun t => (u (b t)).2
  have cut (t : ℝ) : u (Int.fract t) = u t := by
    simpa only [Int.fract,mul_one] using per.sub_int_mul_eq (x := t) ⌊t⌋
  have rng : range u = u '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    exact ⟨Int.fract t,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,cut t⟩
  have cp : IsCompact (range u) := rng.symm ▸ isCompact_Icc.image cu
  have ip : InjOn Prod.snd (range u) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    have eq : Int.fract s = Int.fract t :=
      inj ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
        (by simp only [comp_apply,cut]; exact e)
    exact (cut s).symm.trans ((congrArg u eq).trans (cut t))
  refine ⟨f,g,by unfold f a; fun_prop,by unfold g b; fun_prop,?_,?_,?_,?_⟩
  · simpa [f,g,a,b] using congrArg Prod.snd (per 0).symm
  · unfold f g a b
    norm_num
  · intro x hx e
    have lt := hx.1
    have gt := hx.2
    have k : a x = b x := inj ⟨by unfold a; linarith,by unfold a; linarith⟩
      ⟨by unfold b; linarith,by unfold b; linarith⟩ e
    unfold a b at k
    linarith
  obtain ⟨h,ch,he⟩ := wave_height u cu per inj
  have m := shear cp ip h ch.continuousOn
  suffices (fun z : E => (h z,z.2)) '' range u = curve f g by rwa [this] at m
  rw [rng,image_image]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    change h (u t) ∈ Icc (-1:ℝ) 1 ∧ ((u t).2 = f (h (u t)) ∨ (u t).2 = g (h (u t)))
    rw [he t ht,wave]
    obtain ⟨lo,hi⟩ := ht
    rcases le_total (4*t-1) (3-4*t) with h1|h2
    · rw [min_eq_left h1]
      refine ⟨⟨by linarith,by linarith⟩,Or.inl ?_⟩
      unfold f a
      rw [show (4*t-1+1)/4 = t by ring]
    rw [min_eq_right h2]
    refine ⟨⟨by linarith,by linarith⟩,Or.inr ?_⟩
    unfold g b
    rw [show 1-(3-4*t+1)/4 = t by ring]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ Icc (-1:ℝ) 1 at hx
  obtain ⟨lo,hi⟩ := hx
  change y = f x ∨ y = g x at hy
  rcases hy with rfl|rfl
  · have mem : a x ∈ Icc (0:ℝ) 1 := by unfold a; constructor <;> linarith
    refine ⟨a x,mem,Prod.ext ?_ rfl⟩
    change h (u (a x)) = x
    rw [he _ mem,wave,min_eq_left (by unfold a; linarith)]
    unfold a
    ring
  have mem : b x ∈ Icc (0:ℝ) 1 := by unfold b; constructor <;> linarith
  refine ⟨b x,mem,Prod.ext ?_ rfl⟩
  change h (u (b x)) = x
  rw [he _ mem,wave,min_eq_right (by unfold b; linarith)]
  unfold b
  ring

end
end Tame.PairArc

