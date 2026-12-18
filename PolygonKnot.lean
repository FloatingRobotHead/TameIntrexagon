module

public import TubeGlue
public import CycleParameter

@[expose] public section

/-!
# The knot with a prescribed cyclic list of polygon vertices

The half-open station labels determine the map on the parameter circle.
The quotient of closed edges proves continuity, including at the seam.
Lifting to the real line preserves the given edge order and affine speed.
-/
namespace Tame
open Set Function Topology WeakSakuma Tubular
noncomputable section

private theorem polygon_circle {n : ℕ} [NeZero n] (v : Fin n → Space)
    (inj : Injective (polygonMap v)) :
    ∃ g : T → Space, Continuous g ∧ Injective g ∧ range g = range (polygonMap v) ∧
      ∀ (i : Fin n) (s : ℝ), s ∈ Icc (0:ℝ) 1 → g (station i s) = edge (v i) (v (i+1)) s := by
  let g := polygonMap v ∘ label n
  have read (i : Fin n) (s : EdgeTime) : g (station i s) = polygonMap v (i,s) := by
    simp only [g,comp_apply,label_eq]
  have closed (i : Fin n) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      g (station i s) = edge (v i) (v (i+1)) s := by
    rcases hs.2.eq_or_lt with e|lt
    · subst s
      rw [station_end,edge_one]
      exact (read (i+1) ⟨0,by simp⟩).trans (polygonMap_vertices _ _)
    exact read i ⟨s,hs.1,lt⟩
  refine ⟨g,?_,?_,?_,closed⟩
  · have eq : g ∘ SegmentCycle.angle = SegmentCycle.point v := by
      funext p
      change g (station p.1 p.2.val) = _
      rw [closed _ _ p.2.property]
      simp only [edge,SegmentCycle.point,sub_smul,one_smul,smul_sub]
      abel
    have q := IsQuotientMap.of_surjective_continuous
      (SegmentCycle.angle_surj (n := n)) SegmentCycle.angle_cont
    exact q.continuous_iff.mpr (by rw [eq]; exact SegmentCycle.point_cont v)
  · intro x y h
    obtain ⟨i,s,rfl⟩ := station_surj (n := n) x
    obtain ⟨j,t,rfl⟩ := station_surj (n := n) y
    rw [read,read] at h
    exact congrArg (fun p : Fin n × EdgeTime => station p.1 p.2.val) (inj h)
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨label n t,rfl⟩
  rintro _ ⟨⟨i,s⟩,rfl⟩
  exact ⟨station i s,read i s⟩

theorem polygon_knot {n : ℕ} (v : Fin (n+3) → Space) (inj : Injective (polygonMap v)) :
    ∃ K : Knot, range K.curve = range (polygonMap v) ∧
      ∀ (i : Fin (n+3)) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
        K.curve (((i.val:ℝ)+s)/(n+3:ℝ)) = edge (v i) (v (i+1)) s := by
  obtain ⟨g,cg,ig,rg,read⟩ := polygon_circle v inj
  have per : Periodic (g ∘ modOne) 1 := by
    intro x
    simp [modOne]
  have embedded : InjOn (g ∘ modOne) (Ico 0 1) := by
    intro x hx y hy h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := x) (y := y) (by simpa using hx) (by simpa using hy)).mp (ig h)
  have sur : Surjective modOne := by
    intro t
    obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico t
    exact ⟨x,rfl⟩
  refine ⟨⟨g ∘ modOne,per,cg.comp modOne_cont,embedded⟩,(sur.range_comp g).trans rg,?_⟩
  intro i s hs
  change g (modOne (((i.val:ℝ)+s)/(n+3:ℝ))) = _
  simpa only [station,Nat.cast_add,Nat.cast_ofNat] using read i s hs

end
end Tame
