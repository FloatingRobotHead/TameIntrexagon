module
public import BandOpen

/-!
# Moving along a closed embedded band

An injective reparametrization of the interval, fixing both ends,
extends to an embedding of the whole disk. The two closed pieces
used for gluing are the entire band and the complement of its open
annulus. They agree on both boundary circles.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

theorem band_shift {b : T × I → StandardDisk} (eb : IsEmbedding b) (r : I → I)
    (cr : Continuous r) (ir : Injective r) (zero : r 0 = 0) (one : r 1 = 1) :
    ∃ G : StandardDisk → StandardDisk, IsEmbedding G ∧
      (∀ s t, G (b (s,t)) = b (s,r t)) ∧ (∀ x, x ∉ range b → G x = x) := by
  let A := b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}
  have op : IsOpen A := band_open eb
  let f : T × I → T × I := fun p => (p.1,r p.2)
  have cf : Continuous f := continuous_fst.prodMk (cr.comp continuous_snd)
  have fi : Injective f := by
    intro p q eq
    have a := congrArg Prod.fst eq
    have c := congrArg Prod.snd eq
    exact Prod.ext a (ir c)
  let G := extend b (b ∘ f) id
  have onBand (p) : G (b p) = b (f p) := eb.injective.extend_apply _ _ p
  have off (x) (h : x ∉ range b) : G x = x := extend_apply' (f := b) (b ∘ f) id x h
  have fixed (x) (h : x ∈ Aᶜ) : G x = x := by
    by_cases m : x ∈ range b
    · obtain ⟨⟨s,t⟩,rfl⟩ := m
      have e : r t = t := by
        by_cases t₀ : t = 0
        · rwa [t₀]
        by_cases t₁ : t = 1
        · rwa [t₁]
        exact (h ⟨(s,t),⟨lt_of_le_of_ne (show (0:I) ≤ t from t.property.1) (Ne.symm t₀),
          lt_of_le_of_ne (show t ≤ (1:I) from t.property.2) t₁⟩,rfl⟩).elim
      rw [onBand]
      exact congrArg b (Prod.ext rfl e)
    exact off _ m
  have cg : Continuous G := by
    have part : ContinuousOn G (range b) := by
      rw [← image_univ]
      apply eb.isInducing.continuousOn_image_iff.mpr
      rw [show G ∘ b = b ∘ f from funext onBand]
      exact (eb.continuous.comp cf).continuousOn
    have cover : range b ∪ Aᶜ = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases h : x ∈ A
      · exact Or.inl (image_subset_range _ _ h)
      exact Or.inr h
    apply continuousOn_univ.mp
    rw [← cover]
    exact part.union_of_isClosed (continuous_id.continuousOn.congr fixed)
      (isCompact_range eb.continuous).isClosed op.isClosed_compl
  have gi : Injective G := by
    intro x y e
    by_cases hx : x ∈ range b
    · obtain ⟨p,rfl⟩ := hx
      rw [onBand] at e
      by_cases hy : y ∈ range b
      · obtain ⟨q,rfl⟩ := hy
        rw [onBand] at e
        exact congrArg b (fi (eb.injective e))
      rw [off y hy] at e
      exact (hy ⟨_,e⟩).elim
    rw [off x hx] at e
    by_cases hy : y ∈ range b
    · obtain ⟨q,rfl⟩ := hy
      rw [onBand] at e
      exact (hx ⟨_,e.symm⟩).elim
    exact e.trans (off y hy)
  exact ⟨G,(cg.isClosedEmbedding gi).isEmbedding,fun s t => onBand (s,t),off⟩

end
end WeakSakuma
end
