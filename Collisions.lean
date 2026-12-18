module
public import Exterior

/-!
# Projecting a disk through an actual two-sheeted cover

The ordered double locus is compact, even though it is defined off
the diagonal. Its involution is free and its two coordinate projections
are embeddings. All identifications lie a uniform distance inside the rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]

def collisions (f : StandardDisk → X) : Set (StandardDisk × StandardDisk) :=
  {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

variable {p : ConnectedCover X} {d : StandardDisk → p.E}

omit [T2Space X] in
theorem other_lift (two : p.Two) (x : p.E) :
    ∃! y, x ≠ y ∧ p.q x = p.q y := by
  obtain ⟨a,b,ne,ea,eb,h⟩ := two (p.q x)
  rcases h x rfl with rfl|rfl
  · refine ⟨b,⟨ne,eb.symm⟩,fun z e => ?_⟩
    exact (h z e.2.symm).resolve_left (Ne.symm e.1)
  refine ⟨a,⟨ne.symm,ea.symm⟩,fun z e => ?_⟩
  exact (h z e.2.symm).resolve_right (Ne.symm e.1)

omit [T2Space X] in
theorem collisions_closed (two : p.Two) (hd : IsEmbedding d) :
    IsClosed (collisions (p.q ∘ d)) := by
  obtain ⟨τ,_,free,proj⟩ := double_deck p.cov (other_lift two)
  have eq : collisions (p.q ∘ d) =
      {v : StandardDisk × StandardDisk | τ (d v.1) = d v.2} := by
    ext v
    change (v.1 ≠ v.2 ∧ p.q (d v.1) = p.q (d v.2)) ↔ _
    rw [proj]
    exact ⟨fun h => h.2.resolve_left (fun e => h.1 (hd.injective e)),fun e =>
      ⟨fun bad => free _ (e.trans (congrArg d bad.symm)),Or.inr e⟩⟩
  rw [eq]
  exact isClosed_eq (τ.continuous.comp (hd.continuous.comp continuous_fst))
    (hd.continuous.comp continuous_snd)

omit [T2Space X] in
theorem collisions_pairing (two : p.Two) (hd : IsEmbedding d) :
    ∃ τ : ↥(collisions (p.q ∘ d)) ≃ₜ ↥(collisions (p.q ∘ d)),
      Involutive τ ∧ (∀ u, τ u ≠ u) ∧ (∀ u, (τ u).val = u.val.swap) ∧
      IsClosedEmbedding (fun u : ↥(collisions (p.q ∘ d)) => u.val.1) := by
  let S := collisions (p.q ∘ d)
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp (collisions_closed two hd).isCompact
  let t : ↥S → ↥S := fun u => ⟨u.val.swap,Ne.symm u.property.1,u.property.2.symm⟩
  have ct : Continuous t := (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
  have it : Involutive t := fun _ => rfl
  let τ : ↥S ≃ₜ ↥S := ⟨⟨t,t,it,it⟩,ct,ct⟩
  refine ⟨τ,it,fun u e => u.property.1 (congrArg (fun v : ↥S => v.val.1) e.symm),
    fun _ => rfl,?_⟩
  apply (continuous_fst.comp continuous_subtype_val).isClosedEmbedding
  intro x y eq
  change x.val.1 = y.val.1 at eq
  refine Subtype.ext (Prod.ext eq (hd.injective ?_))
  apply (other_lift two (d x.val.1)).unique
  · exact ⟨fun e => x.property.1 (hd.injective e),x.property.2⟩
  rw [eq]
  exact ⟨fun e => y.property.1 (hd.injective e),y.property.2⟩

omit [T2Space X] in
theorem protected_projection (two : p.Two) (hd : IsEmbedding d) {a : T → X} {U : Set X}
    (ia : Injective a) (outside : ∀ s, a s ∉ U)
    (edge : ∀ s, p.q (d (diskBoundary s)) = a s)
    (inside : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z w : StandardDisk, r < ‖z.val‖ → p.q (d z) = p.q (d w) → z = w := by
  let S := collisions (p.q ∘ d)
  have lt (u : StandardDisk × StandardDisk) (hu : u ∈ S) : ‖u.1.val‖ < 1 := by
    rcases disk_cases u.1 with ⟨s,hs⟩|h
    · exfalso
      have eq : a s = p.q (d u.2) := (edge s).symm.trans
        ((congrArg (p.q ∘ d) hs).trans hu.2)
      rcases disk_cases u.2 with ⟨t,ht⟩|h
      · have st : s = t := ia (eq.trans ((congrArg (p.q ∘ d) ht.symm).trans (edge t)))
        exact hu.1 (hs.symm.trans ((congrArg diskBoundary st).trans ht))
      exact outside s (eq.symm ▸ inside _ h)
    exact h
  by_cases he : S.Nonempty
  · obtain ⟨u,hu,hm⟩ := (collisions_closed two hd).isCompact.exists_isMaxOn he
      (f := fun v => ‖v.1.val‖) continuous_fst.subtype_val.norm.continuousOn
    refine ⟨_,norm_nonneg _,lt u hu,fun z w hz e => ?_⟩
    by_contra bad
    exact hz.not_ge (hm (show (z,w) ∈ S from ⟨bad,e⟩))
  exact ⟨0,le_rfl,zero_lt_one,fun z w _ e => by
    by_contra bad
    exact he ⟨(z,w),bad,e⟩⟩

end
end WeakSakuma
end
