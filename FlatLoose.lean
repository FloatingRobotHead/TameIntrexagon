module
public import PLMarkedCap
public import PLLoose
public import FlatSpan
public import MarkedExterior

/-!
# Realizing a spanning disk in finitely many planes

Mark the original polygonal boundary in an affine triangulation of the
disk. The face bounded by this cycle admits a PL square parametrization.
Composing it with the original embedding retains the exterior constraint.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Terminal
noncomputable section

theorem Polygonal.hulls {S : Set R3} (h : Polygonal S) : FiniteHulls S 2 := by
  obtain ⟨J,inst,a,b,eq⟩ := h
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite univ) ?_ ?_
  · intro j _
    refine ⟨by simp,?_⟩
    by_cases e : a j = b j
    · simp [e]
    exact (ncard_pair e).le
  simpa only [convexHull_pair,mem_univ,iUnion_true] using eq

theorem slope_hulls {F : Domain → R3} (cf : Continuous F) (pl : ChartFormulas F) (m : ℤ) :
    FiniteHulls (range (slope F m)) 2 := (slope_polygonal cf pl m).hulls

theorem FlatSpan.loose {a : T → R3} {U : Set R3} (H : FlatSpan id a U)
    (lines : FiniteHulls (range a) 2) : LooseDisk id (range a) U := by
  obtain ⟨f,ef,edge,inside,planes⟩ := H
  have rimEq : f ∘ diskBoundary = a := funext edge
  obtain ⟨D,v,lin⟩ := disk_marked ef.isEmbedding planes (by rw [rimEq]; exact lines)
  obtain ⟨S,h⟩ := D.pl_cap ef.isEmbedding lin
  have sub : S \ range diskBoundary ⊆ f ⁻¹' U := by
    rintro z ⟨_,hz⟩
    obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective z
    have pos : 0 < t.val := t.property.1.lt_of_ne fun eq =>
      hz ⟨s,by rw [show t = 0 from Subtype.ext eq.symm]; rfl⟩
    exact inside _ (by rw [diskPoint_norm]; exact sub_lt_self _ pos)
  obtain ⟨g,cg,ig,form,bd,allow⟩ := h.loose sub
  refine ⟨f ∘ g,ef.continuous.comp_continuousOn cg,ef.injective.injOn.comp ig (mapsTo_univ _ _),
    form,?_,allow⟩
  rw [comp_assoc,range_comp,bd,← range_comp,rimEq]

end
end WeakSakuma
end
