module

public import Tame.KnotRay
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Lifting a connected section of the knot

Cut the parameter circle at a point outside the closed section. Taking the
period containing the prescribed lift gives a compact set of representatives
of its component. On that set the knot is injective, so the representatives
form a connected interval. This works for every closed section, including a
plane section with infinitely many components.
-/

namespace Tame.Knot
open Set Topology
noncomputable section

variable (K : Knot) {P : Set Space} {t : ℝ}

/-- The spatial component through a point of a closed section is the image
of the parameter component through any chosen lift of that point. -/
theorem section_lift (hP : IsClosed P) (ht : K.curve t ∈ P) :
    connectedComponentIn (range K.curve ∩ P) (K.curve t) =
      K.curve '' connectedComponentIn (K.curve ⁻¹' P) t := by
  let C := connectedComponentIn (range K.curve ∩ P) (K.curve t)
  have sub : C ⊆ range K.curve ∩ P := connectedComponentIn_subset _ _
  have ht' : K.curve t ∈ range K.curve ∩ P := ⟨mem_range_self _,ht⟩
  apply Subset.antisymm
  case h₂ =>
    apply (K.continuous.image_connectedComponentIn_subset
      (show t ∈ K.curve ⁻¹' P from ht)).trans
    exact connectedComponentIn_mono _ (subset_inter (image_subset_range _ _)
      (image_preimage_subset _ _))
  by_cases all : ∀ s, K.curve s ∈ P
  · intro y hy
    obtain ⟨s,rfl⟩ := (sub hy).1
    exact ⟨s,isPreconnected_univ.subset_connectedComponentIn (mem_univ t)
      (fun x _ => all x) (mem_univ s),rfl⟩
  obtain ⟨r,hr⟩ := not_forall.mp all
  let a := r - (⌊r + 1 - t⌋ : ℝ)
  have off : K.curve a ∉ P := by
    have e : K.curve a = K.curve r := by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := r) ⌊r + 1 - t⌋
    exact e ▸ hr
  have bt : t ∈ Icc a (a+1) := by
    unfold a
    exact ⟨by linarith [Int.lt_floor_add_one (r+1-t)], by linarith [Int.floor_le (r+1-t)]⟩
  let D := Icc a (a+1) ∩ (K.curve ⁻¹' C)
  have closed : IsClosed C := by
    unfold C
    rw [connectedComponentIn_eq_image ht']
    exact ((Ray.knot_compact K).isClosed.inter hP).isClosedMap_subtype_val _
      isClosed_connectedComponent
  have cd : IsCompact D := isCompact_Icc.inter_right (closed.preimage K.continuous)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp cd
  let f : D → Space := fun u => K.curve u.val
  have c : Continuous f := K.continuous.comp continuous_subtype_val
  have lo (u : D) : a < u.val :=
    u.property.1.1.lt_of_ne (fun e => off (e.symm ▸ (sub u.property.2).2))
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    rcases lt_trichotomy u.val v.val with h|h|h
    · exact (Ray.knot_distinct K h (by linarith [lo u,v.property.1.2]) e).elim
    · exact h
    exact (Ray.knot_distinct K h (by linarith [lo v,u.property.1.2]) e.symm).elim
  have im : range f = C := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact u.property.2
    intro y hy
    obtain ⟨s,rfl⟩ := (sub hy).1
    have e : K.curve (s - (⌊s-a⌋ : ℝ)) = K.curve s := by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-a⌋
    exact ⟨⟨_,⟨⟨by linarith [Int.floor_le (s-a)],by linarith [Int.lt_floor_add_one (s-a)]⟩,
      show K.curve (s - (⌊s-a⌋ : ℝ)) ∈ C from e.symm ▸ hy⟩⟩,e⟩
  have pc : IsPreconnected (univ : Set D) := by
    rw [← (c.isClosedEmbedding inj).isEmbedding.isInducing.isPreconnected_image, image_univ, im]
    exact isPreconnected_connectedComponentIn
  have conn : IsPreconnected D := by
    have h := pc.image Subtype.val continuous_subtype_val.continuousOn
    rwa [image_univ,Subtype.range_val] at h
  have inside : D ⊆ K.curve ⁻¹' P := fun _ h => (sub h.2).2
  have td : t ∈ D := ⟨bt,mem_connectedComponentIn ht'⟩
  intro y hy
  obtain ⟨u,rfl⟩ := show y ∈ range f from im.symm ▸ (show y ∈ C from hy)
  exact ⟨u.val,conn.subset_connectedComponentIn td inside u.property,rfl⟩

/-- The lift can be joined to the fixed lift by an entire parameter interval
of the original curve lying in the section. -/
theorem section_interval (hP : IsClosed P) (ht : K.curve t ∈ P) {y : Space}
    (hy : y ∈ connectedComponentIn (range K.curve ∩ P) (K.curve t)) :
    ∃ s, K.curve s = y ∧ ∀ u ∈ uIcc t s, K.curve u ∈ P := by
  rw [K.section_lift hP ht] at hy
  obtain ⟨s,hs,rfl⟩ := hy
  have sub := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
    (mem_connectedComponentIn (show t ∈ K.curve ⁻¹' P from ht)) hs
  exact ⟨s,rfl,fun _ hu => connectedComponentIn_subset (K.curve ⁻¹' P) t (sub hu)⟩

end
end Tame.Knot
