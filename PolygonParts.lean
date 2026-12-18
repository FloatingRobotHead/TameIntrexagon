module

public import ArrayEnds
public import ConnectedFinite

@[expose] public section

/-!
# Nontrivial plane sections of polygonal traces

Every edge outside the plane meets it in at most one point. Removing
the union of the coplanar edges therefore leaves at most finitely many
points of the section.
-/
namespace Tame.Ray.Box
open Set

theorem IsPlane.edge_section {P : Set Space} (hp : IsPlane P) {a b : Space}
    (off : ¬ (a ∈ P ∧ b ∈ P)) : (segment ℝ a b ∩ P).Subsingleton := by
  obtain ⟨H,d,_,rfl⟩ := hp
  rw [segment_eq_image]
  rintro _ ⟨⟨s,_,rfl⟩,hs⟩ _ ⟨⟨t,_,rfl⟩,ht⟩
  simp only [mem_setOf_eq,map_add,map_smul,smul_eq_mul] at hs ht
  have eq : (s-t) * (H b - H a) = 0 := by linarith
  rcases mul_eq_zero.mp eq with e|e
  · rw [sub_eq_zero.mp e]
  have same := sub_eq_zero.mp e
  rw [same] at hs
  have ha : H a = d := by linarith
  exact (off ⟨ha,same.trans ha⟩).elim

theorem section_on_edges {K : Knot} {n : ℕ} (v : Fin (n+3) → Space)
    (trace : range K.curve = range (polygonMap v)) {P I : Set Space}
    (hp : IsPlane P) (sectionI : SectionInterval K P I) :
    I ⊆ ⋃ i : Fin (n+3), ⋃ (_ : v i ∈ P ∧ v (i+1) ∈ P), segment ℝ (v i) (v (i+1)) := by
  obtain ⟨t,_,_,eq,non⟩ := sectionI
  have conn : IsPreconnected I := eq.symm ▸ isPreconnected_connectedComponentIn
  have sub : I ⊆ range K.curve ∩ P := by rw [eq]; exact connectedComponentIn_subset _ _
  rw [trace,polygon_trace] at sub
  refine connected_finite conn non ?_ ?_
  · refine isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite fun _ => ?_)
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  let U (i : Fin (n+3)) := segment ℝ (v i) (v (i+1)) ∩ P
  have fin : (⋃ i : Fin (n+3), ⋃ (_ : ¬ (v i ∈ P ∧ v (i+1) ∈ P)), U i).Finite :=
    finite_iUnion fun i => finite_iUnion fun off => (hp.edge_section off).finite
  apply fin.subset
  rintro x ⟨hx,miss⟩
  obtain ⟨mem,onP⟩ := sub hx
  obtain ⟨i,edge_mem⟩ := mem_iUnion.mp mem
  have s : x ∈ segment ℝ (v i) (v (i+1)) := by rw [segment_eq_image]; exact edge_mem
  have off : ¬ (v i ∈ P ∧ v (i+1) ∈ P) := fun vIn =>
    miss (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨vIn,s⟩⟩)
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨off,s,onP⟩⟩

end Tame.Ray.Box
