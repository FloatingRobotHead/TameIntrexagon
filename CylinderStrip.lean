module

public import CylinderPeriodDef

@[expose] public section

/-!
# Changing coordinates on two overlapping closed strips

On the common part use the actual coordinate change. On the part outside
the overlap use the collar map, then shift by one period. Endpoint
compatibility gives agreement on the seam. The sign of the shift is a
parameter so the same construction applies to the inverse.
-/
namespace Tame.Cylinder
open Set Function Topology
noncomputable section

variable {S Z : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace Z] [T2Space Z]

theorem undo_cont {A B : Set Z} (k : IsCompact A) {F U : Z → Z}
    (cf : ContinuousOn F A) (bf : BijOn F A B) (left : LeftInvOn U F A) :
    ContinuousOn U B := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp k
  have q := IsQuotientMap.of_surjective_continuous bf.bijective.2
    (cf.restrict.subtype_mk _)
  rw [continuousOn_iff_continuous_domRestrict,q.continuous_iff]
  exact continuous_subtype_val.congr fun x => (left x.property).symm

private theorem strip_undo (t : S × unitInterval → Z) (ct : Continuous t)
    (it : Injective t) : ContinuousOn (invFun t) (range t) := by
  have q : IsQuotientMap (rangeFactorization t) :=
    IsQuotientMap.of_surjective_continuous (by rintro ⟨_,p,rfl⟩; exact ⟨p,rfl⟩)
      (ct.subtype_mk _)
  rw [continuousOn_iff_continuous_domRestrict,q.continuous_iff]
  exact continuous_id.congr fun p => (leftInverse_invFun it p).symm

theorem change_strip (s t : S × unitInterval → Z) (cs : Continuous s)
    (ct : Continuous t) (it : Injective t) (A D B : Set Z)
    (ka : IsCompact A) (kd : IsCompact D)
    (rs : range s = A ∪ D) (rt : range t = B ∪ D)
    (i j : unitInterval) (k : ℤ)
    (shift : ∀ x : S, move k (embed (x,j)) = embed (x,i))
    (over : A ∩ D = range (fun x : S => t (x,i)))
    (si : ∀ x, s (x,i) ∈ A) (sj : ∀ x, s (x,j) ∈ D)
    (F : Z → Z) (cf : ContinuousOn F A) (bf : BijOn F A B)
    (fs : ∀ x, F (s (x,i)) = s (x,j)) (ft : ∀ x, F (t (x,i)) = t (x,j)) :
    ∃ g : S × unitInterval → S × ℝ, Continuous g ∧
      (∀ p q, s p ∈ D → s p = t q → g p = embed q) ∧
      (∀ p q, s p ∈ A → F (s p) = t q → g p = move k (embed q)) ∧
      (∀ x, g (x,i) = move k (g (x,j))) := by
  classical
  let u := embed ∘ invFun t
  have ue (p) : u (t p) = embed p := congrArg embed (leftInverse_invFun it p)
  have cu : ContinuousOn u (range t) :=
    (continuous_fst.prodMk continuous_snd.subtype_val).comp_continuousOn (strip_undo t ct it)
  have coin (z : Z) (ha : z ∈ A) (hd : z ∈ D) : move k (u (F z)) = u z := by
    have h : z ∈ A ∩ D := ⟨ha,hd⟩
    rw [over] at h
    obtain ⟨x,rfl⟩ := h
    rw [ft,ue,ue,shift]
  let h (z : Z) := if z ∈ D then u z else move k (u (F z))
  have ed (z) (hz : z ∈ D) : h z = u z := if_pos hz
  have ea (z) (hz : z ∈ A) : h z = move k (u (F z)) := by
    by_cases hd : z ∈ D
    · exact (ed z hd).trans (coin z hz hd).symm
    exact if_neg hd
  have cd : ContinuousOn h D := (cu.mono (by rw [rt]; exact subset_union_right)).congr
    (fun z hz => ed z hz)
  have ca : ContinuousOn h A := by
    have cm : Continuous (move k : S × ℝ → S × ℝ) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have fm : MapsTo F A (range t) := by rw [rt]; exact bf.mapsTo.mono_right subset_union_left
    exact (cm.comp_continuousOn (cu.comp cf fm)).congr fun z hz => ea z hz
  have ch : ContinuousOn h (range s) := by
    rw [rs]
    exact ca.union_of_isClosed cd ka.isClosed kd.isClosed
  refine ⟨h ∘ s,ch.comp_continuous cs (fun p => mem_range_self p),?_,?_,?_⟩
  · intro p q hp eq
    exact (ed _ hp).trans ((congrArg u eq).trans (ue q))
  · intro p q hp eq
    simp only [comp_apply,ea _ hp,eq,ue]
  intro x
  simp only [comp_apply,ea _ (si x),ed _ (sj x),fs]

end
end Tame.Cylinder
