module

public import PlaneLoop
public import LocalCharts

@[expose] public section

/-!
# A test for an arbitrary polygonalizing homeomorphism

One auxiliary continuous loop suffices. Its two projections can use
unrelated directions in the source and target. No conditions on the
positions of the loop and the original knot relative to one another
are required.
-/
namespace Tame
open Set Ray
variable {H : Space ≃ₜ Space} {S : Set Space} {K : Knot}

def OmitsDirection (S : Set Space) : Prop :=
  ∃ v : Space, v ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, x-y = r • v → x = y

theorem OmitsDirection.unknot (h : OmitsDirection (range K.curve)) :
    IsUnknot (range K.curve) := by
  obtain ⟨_,hv,inj⟩ := h
  exact unknot_of_line_injective K hv inj

theorem IsUnknot.of_projected_image (h : OmitsDirection (H '' range K.curve)) :
    IsUnknot (H '' range K.curve) := by
  rw [← range_comp] at h ⊢
  obtain ⟨_,hv,inj⟩ := h
  exact PairArc.projected_in_direction (H ∘ K.curve) (H.continuous.comp K.continuous)
    (fun x => congrArg H (K.periodic x)) (H.injective.comp_injOn K.embedded) hv inj

def ProjectedWitness (H : Space ≃ₜ Space) : Prop :=
  ∃ J : Knot, OmitsDirection (range J.curve) ∧ OmitsDirection (H '' range J.curve)

theorem ProjectedWitness.preserves (h : ProjectedWitness H) : PreservesRound H := by
  obtain ⟨J,p,q⟩ := h
  exact PreservesRound.of_common_loop p.unknot (IsUnknot.of_projected_image q)

theorem all_directions_of_failure (bad : ¬ PreservesRound H)
    (J : Knot) (unk : IsUnknot (range J.curve)) (v : Space) (nv : v ≠ 0) :
    ∃ x ∈ range J.curve, ∃ y ∈ range J.curve, x ≠ y ∧ ∃ r : ℝ, H x - H y = r • v := by
  by_contra! no
  apply bad
  refine PreservesRound.of_common_loop unk (IsUnknot.of_projected_image ⟨v,nv,?_⟩)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r eq
  by_cases e : x = y
  · exact congrArg H e
  exact (no x hx y hy e r eq).elim

/-- Every planar simple closed curve would have to acquire a chord in
every direction, even when confined to an arbitrarily small patch. -/
theorem all_directions_planar (bad : ¬ PreservesRound H)
    (J : Knot) {P : Set Space} (hp : Ray.Box.IsPlane P) (sub : range J.curve ⊆ P)
    (v : Space) (nv : v ≠ 0) :
    ∃ x ∈ range J.curve, ∃ y ∈ range J.curve, x ≠ y ∧ ∃ r : ℝ, H x - H y = r • v :=
  all_directions_of_failure bad J (unknot_of_planar J hp sub) v nv

end Tame
