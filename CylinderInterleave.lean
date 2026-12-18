module

public import CylinderOpenCollar
public import CylinderOverlap

@[expose] public section

/-!
# Extending the transition of two overlapping open cylinders

For a compact cross-section, interleaved ends alone suffice. The two
closed unit bands are cut along their common part. Their complements,
with the cut faces restored, are compact and admit opposite terminal
collars. No assumptions on intermediate level sets are needed.
-/
namespace Tame.Cylinder
open Set Topology
noncomputable section

variable {S Z : Type} [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace Z] [T2Space Z]

omit [CompactSpace S] in
private def reflectHeight : (S × ℝ) ≃ₜ (S × ℝ) where
  toFun p := (p.1,1-p.2)
  invFun p := (p.1,1-p.2)
  left_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_const.sub continuous_snd)

omit [CompactSpace S] in
private theorem reflect_band : reflectHeight '' band S 0 1 = band S 0 1 := by
  have h (p : S × ℝ) (hp : p ∈ band S 0 1) : reflectHeight p ∈ band S 0 1 := by
    change 0 ≤ 1-p.2 ∧ 1-p.2 ≤ 1
    exact ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact h q hq
  · exact fun hp => ⟨reflectHeight p,h p hp,reflectHeight.left_inv p⟩

omit [CompactSpace S] [T2Space Z] in
private theorem interior_band {s : S × ℝ → Z} (hs : IsOpenEmbedding s) {z : Z}
    (hz : z ∈ s '' band S 0 1) (h0 : ∀ x, z ≠ s (x,0)) (h1 : ∀ x, z ≠ s (x,1)) :
    z ∈ interior (s '' band S 0 1) := by
  obtain ⟨⟨x,t⟩,⟨ht,ht'⟩,rfl⟩ := hz
  let I := {p : S × ℝ | 0 < p.2 ∧ p.2 < 1}
  have oi : IsOpen I := by
    change IsOpen ({p : S × ℝ | (0 : ℝ) < p.2} ∩ {p : S × ℝ | p.2 < 1})
    exact isOpen_lt continuous_const continuous_snd |>.inter (isOpen_lt continuous_snd continuous_const)
  refine interior_maximal (image_mono ?_) (hs.isOpenMap I oi) ⟨(x,t),⟨?_,?_⟩,rfl⟩
  · exact fun _ hp => ⟨hp.1.le,hp.2.le⟩
  · exact lt_of_le_of_ne ht (fun eq => h0 x (congrArg s (Prod.ext rfl eq.symm)))
  · exact lt_of_le_of_ne ht' (fun eq => h1 x (congrArg s (Prod.ext rfl eq)))

private theorem cut_band {L : Set Z} (kl : IsCompact L) (t : S × ℝ → Z)
    (ht : IsOpenEmbedding t) (inside : ∀ x, t (x,0) ∈ interior L)
    (outside : ∀ x, t (x,1) ∉ L) {fixed : S → Z} (cf : Continuous fixed)
    (hf : ∀ x, fixed x ∈ L) (away : ∀ x, fixed x ∉ t '' band S 0 1) :
    ∃ C : Set Z, IsCompact C ∧ L = C ∪ (L ∩ t '' band S 0 1) ∧
      C ∩ (L ∩ t '' band S 0 1) = range (fun x : S => t (x,0)) ∧
      (∀ x, fixed x ∈ C) ∧
      TerminalCollar C (L ∪ t '' band S 0 1) fixed (fun x => t (x,0)) (fun x => t (x,1)) := by
  let I := {p : S × ℝ | 0 < p.2 ∧ p.2 < 1}
  have oi : IsOpen I := by
    change IsOpen ({p : S × ℝ | (0 : ℝ) < p.2} ∩ {p : S × ℝ | p.2 < 1})
    exact isOpen_lt continuous_const continuous_snd |>.inter (isOpen_lt continuous_snd continuous_const)
  have ib : t '' I ⊆ t '' band S 0 1 := image_mono (fun _ hp => ⟨hp.1.le,hp.2.le⟩)
  let C := L \ t '' I
  have sub : C ⊆ L := fun _ h => h.1
  have kc : IsCompact C := kl.of_isClosed_subset (kl.isClosed.sdiff (ht.isOpenMap _ oi)) sub
  have cover : L = C ∪ (L ∩ t '' band S 0 1) := by
    ext z
    constructor
    · intro h
      by_cases h' : z ∈ t '' I
      · exact Or.inr ⟨h,ib h'⟩
      · exact Or.inl ⟨h,h'⟩
    · exact fun h => h.elim (fun x => x.1) (fun x => x.1)
  have edge : C ∩ t '' band S 0 1 = range (fun x : S => t (x,0)) := by
    ext z
    constructor
    · rintro ⟨hz,⟨x,u⟩,⟨h₀,h₁⟩,rfl⟩
      change 0 ≤ u at h₀
      change u ≤ 1 at h₁
      rcases h₀.eq_or_lt with eq | lt
      · exact ⟨x,congrArg t (Prod.ext rfl eq)⟩
      rcases h₁.eq_or_lt with eq | lt'
      · exact False.elim (outside x ((congrArg t (Prod.ext rfl eq) : t (x,u) = t (x,1)) ▸ hz.1))
      · exact False.elim (hz.2 ⟨(x,u),⟨lt,lt'⟩,rfl⟩)
    · rintro ⟨x,rfl⟩
      refine ⟨⟨interior_subset (inside x),?_⟩,(x,0),⟨le_rfl,zero_le_one⟩,rfl⟩
      rintro ⟨p,hp,eq⟩
      exact (ne_of_gt hp.1) (congrArg Prod.snd (ht.isEmbedding.injective eq))
  have fmem : ∀ x, fixed x ∈ C := fun x => ⟨hf x,fun h => away x (ib h)⟩
  refine ⟨C,kc,cover,?_,fmem,TerminalCollar.of_open_chart t ht kc.isClosed ?_ edge
    (fun x => interior_mono subset_union_left (inside x)) cf fmem ?_⟩
  · rw [← inter_assoc,inter_eq_self_of_subset_left sub,edge]
  · ext z
    constructor
    · rintro (h | h)
      · by_cases h' : z ∈ t '' I
        · exact Or.inr (ib h')
        · exact Or.inl ⟨h,h'⟩
      · exact Or.inr h
    · exact Or.imp (fun h => h.1) id
  · intro x y eq
    exact away y ⟨(x,0),⟨le_rfl,zero_le_one⟩,eq⟩

omit [TopologicalSpace S] [CompactSpace S] in
private theorem embed_band : range (embed (S := S)) = band S 0 1 := by
  ext ⟨x,u⟩
  constructor
  · rintro ⟨p,h⟩
    exact h ▸ (show embed p ∈ band S 0 1 from p.2.property)
  · exact fun h => ⟨(x,⟨u,h⟩),rfl⟩

/-- Extend the chart transition on the overlap of two closed unit bands.
Only the relative positions of their four end faces are needed. -/
theorem extend_open_overlap [Nonempty S] (s t : S × ℝ → Z)
    (hs : IsOpenEmbedding s) (ht : IsOpenEmbedding t)
    (s₀ : ∀ x, s (x,0) ∉ t '' band S 0 1)
    (t₀ : ∀ x, t (x,0) ∈ s '' band S 0 1)
    (s₁ : ∀ x, s (x,1) ∈ t '' band S 0 1)
    (t₁ : ∀ x, t (x,1) ∉ s '' band S 0 1)
    (apart : ∀ x y, s (x,1) ≠ t (y,0)) :
    ∃ G : S × ℝ ≃ₜ S × ℝ,
      (∀ p ∈ band S 0 1, ∀ q ∈ band S 0 1, s p = t q → G p = q) ∧
      (∀ n z, G (move n z) = move n (G z)) ∧
      (∃ B : ℝ, ∀ z, |(G z).2 - z.2| ≤ B) := by
  have kb : IsCompact (band S 0 1) := by
    rw [← embed_band]
    exact isCompact_range (continuous_fst.prodMk continuous_snd.subtype_val)
  have ks := kb.image hs.continuous
  have kt := kb.image ht.continuous
  have tin (x) : t (x,0) ∈ interior (s '' band S 0 1) :=
    interior_band hs (t₀ x)
      (fun y eq => s₀ y ⟨(x,0),⟨le_rfl,zero_le_one⟩,eq⟩)
      (fun y => (apart y x).symm)
  have sin (x) : s (x,1) ∈ interior (t '' band S 0 1) :=
    interior_band ht (s₁ x) (apart x)
      (fun y eq => t₁ y ⟨(x,1),⟨zero_le_one,le_rfl⟩,eq⟩)
  obtain ⟨C₀,k₀,rs,a,cs₀,upper⟩ := cut_band ks t ht tin t₁ (fixed := fun x => s (x,0))
    (hs.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x => ⟨(x,0),⟨le_rfl,zero_le_one⟩,rfl⟩) s₀
  let r := s ∘ reflectHeight
  have r0 (x) : r (x,0) = s (x,1) := by simp [r,reflectHeight]
  have r1 (x) : r (x,1) = s (x,0) := by simp [r,reflectHeight]
  have rb : r '' band S 0 1 = s '' band S 0 1 := by rw [image_comp,reflect_band]
  obtain ⟨C₁,k₁,rt,b,ct₁,lower⟩ := cut_band kt r (hs.comp reflectHeight.isOpenEmbedding)
    (fun x => (r0 x).symm ▸ sin x) (fun x => (r1 x).symm ▸ s₀ x)
    (fixed := fun x => t (x,1)) (ht.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x => ⟨(x,1),⟨zero_le_one,le_rfl⟩,rfl⟩) (fun x => rb.symm ▸ t₁ x)
  rw [rb,inter_comm,union_comm] at rt
  rw [rb,inter_comm (t '' _),inter_comm C₁] at b
  rw [rb,union_comm] at lower
  simp only [r0,r1] at b lower
  have ce : Continuous (embed (S := S)) := continuous_fst.prodMk continuous_snd.subtype_val
  have ie : Function.Injective (embed (S := S)) :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst S ℝ) h) (Subtype.ext (congrArg Prod.snd h))
  obtain ⟨G,hG,per,bd⟩ := extend_overlap (s ∘ embed) (t ∘ embed)
    (hs.continuous.comp ce) (ht.continuous.comp ce)
    (hs.isEmbedding.injective.comp ie) (ht.isEmbedding.injective.comp ie)
    C₀ _ C₁ k₀ (ks.inter kt) k₁
    (by rw [range_comp,embed_band]; exact rs) (by rw [range_comp,embed_band]; exact rt)
    a b cs₀ ct₁ _ upper lower
  refine ⟨G,?_,per,bd⟩
  intro p hp q hq eq
  have hD : s p ∈ (s '' band S 0 1) ∩ (t '' band S 0 1) :=
    ⟨⟨p,hp,rfl⟩,⟨q,hq,eq.symm⟩⟩
  rw [← embed_band] at hp hq
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  exact hG p q hD eq

end
end Tame.Cylinder
