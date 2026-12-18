module

public import RoundV

@[expose] public section

namespace Tame
open Set Ray Ray.Box
noncomputable section

/-- For each affine plane, all open subarcs it contains lie on a
single line. Different planes may use different lines. -/
def StraightPlanarParts (K : Knot) : Prop :=
  ∀ P, IsPlane P → ∃ A n : Space, MapsTo K.curve (interior (K.curve ⁻¹' P)) (axisLine A n)

theorem NoPlanarArc.straight {K : Knot} (h : NoPlanarArc K) : StraightPlanarParts K := by
  rintro _ ⟨H,d,hn,rfl⟩
  refine ⟨0,0,?_⟩
  intro t ht
  have eq : H (K.curve t) = d := show t ∈ K.curve ⁻¹' {y | H y = d} from interior_subset ht
  have same : {y | H y = d} = {y | y - K.curve t ∈ LinearMap.ker H} := by
    ext y
    change H y = d ↔ H (y - K.curve t) = 0
    rw [map_sub,eq,sub_eq_zero]
  rw [same,h _ _ (fun full => hn (LinearMap.ker_eq_top.mp full))] at ht
  exact ht.elim

theorem StraightPlanarParts.thin {K : Knot} (h : StraightPlanarParts K) : ThinPlanarParts K := by
  intro P hp
  obtain ⟨A,n,cov⟩ := h P hp
  obtain ⟨H,d,hn,rfl⟩ := hp
  obtain ⟨z,hz⟩ : ∃ z, H z ≠ 0 := by
    by_contra! all
    exact hn (LinearMap.ext fun z => all z)
  let v : Bool → Space := fun i => if i then z else n
  let M := Submodule.span ℝ (range v)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := v) eq
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨G,gn,kill⟩ := M.exists_le_ker_of_lt_top proper
  have zero : G n = 0 := kill (Submodule.subset_span ⟨false,rfl⟩)
  have zero' : G z = 0 := kill (Submodule.subset_span ⟨true,rfl⟩)
  refine ⟨{y | G y = G A},⟨G,G A,gn,rfl⟩,?_,?_⟩
  · intro eq
    have ha : H A = d := Set.ext_iff.mp eq A |>.mpr rfl
    have hb : H (A+z) = d := (Set.ext_iff.mp eq (A+z)).mpr
      (show G (A+z) = G A by rw [map_add,zero',add_zero])
    rw [map_add,ha] at hb
    exact hz (add_eq_left.mp hb)
  intro t ht
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (cov ht)
  change G (K.curve t) = G A
  apply sub_eq_zero.mp
  rw [← map_sub,← hr,map_smul,zero,smul_zero]

theorem intrexagon_with_patches (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (patches : DenseSmoothPatches K) (parts : StraightPlanarParts K) :
    HasTrefoilHexagon K :=
  dense_smooth_intrexagon weak tame ne patches parts.thin

theorem intrexagon_of_regular_chart (weak : WeakSakuma.WindingOnePL)
    {K : Knot} {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space)
    (inj : Function.Injective (polygonMap v)) (im : H '' range K.curve = range (polygonMap v))
    (a : Space) (A : Space ≃L[ℝ] Space) (d : HasFDerivAt H A.toContinuousLinearMap a)
    (ne : ¬ IsUnknot (range K.curve))
    (patches : DenseSmoothPatches K) (parts : StraightPlanarParts K) :
    HasTrefoilHexagon K :=
  dense_smooth_with_witness weak v H inj im (PreservesRound.regular H a A d) ne patches parts.thin

end
end Tame
