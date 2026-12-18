module

public import FullTuples
public import AlternatingOrder

@[expose] public section

/-! Projection of a family of ordered sextuples to its four frame times. -/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {S : Set (FullBase τ)} {z : FullBase τ}

theorem RegularTuple.project (r : RegularTuple w S z) : RegularAt w (Prod.fst '' S) z.1 := by
  intro i U hU
  have pre : Prod.fst ⁻¹' U ∈ 𝓝 z := continuous_fst.continuousAt hU
  refine interior_mono ?_ (r i _ pre)
  rintro _ ⟨y,⟨hy,h⟩,rfl⟩
  exact ⟨y.1,⟨hy,mem_image_of_mem _ h⟩,rfl⟩

theorem FullFamily.project (R : FullFamily K hw hs S) :
    RegularFamily K hw hs (Prod.fst '' S) := by
  refine ⟨R.compact.image continuous_fst,R.nonempty.image Prod.fst,?_,?_,?_,?_⟩
  · let π : S → ↥(Prod.fst '' S) := fun y => ⟨y.val.1,mem_image_of_mem _ y.property⟩
    have cp : Continuous π := continuous_subtype_val.fst.subtype_mk _
    have sp : Function.Surjective π := by
      rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    exact sp.denseRange.dense_of_mapsTo cp R.regular (fun _ h => RegularTuple.project h)
  · rintro _ ⟨y,hy,rfl⟩
    exact (R.complete y hy).forget.completed
  · rintro _ ⟨y,hy,rfl⟩
    exact R.active y hy
  · rintro _ ⟨y,hy,rfl⟩
    exact R.nonflat y hy

theorem RegularTuple.alternating_rectangle (r : RegularTuple w S z)
    (R : FullFamily K hw hs S) {N : Set (FullBase τ)} (hn : N ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 (clock w z.1 0), ∃ V ∈ 𝓝 (clock w z.1 2),
      ∀ A ∈ U, ∀ C ∈ V, ∃ y ∈ N ∩ S, clock w y.1 0 = A ∧ clock w y.1 2 = C ∧
        ForwardTuple K hw hs y ∧ Alternates K A C := by
  let i : FramePair := ⟨(0,2),by decide⟩
  have h := mem_interior_iff_mem_nhds.mp (r i N hn)
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp h
  refine ⟨U,hU,V,hV,?_⟩
  intro A ha C hc
  obtain ⟨y,hy,e⟩ := sub (show (A,C) ∈ U ×ˢ V from ⟨ha,hc⟩)
  have a : clock w y.1 0 = A := congrArg Prod.fst e
  have c : clock w y.1 2 = C := congrArg Prod.snd e
  refine ⟨y,hy,a,c,R.complete y hy.2,?_⟩
  rw [← a,← c]
  exact (R.complete y hy.2).forget.alternating

end
end Tame.Ray.Box
