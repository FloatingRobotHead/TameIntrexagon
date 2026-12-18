module

public import HitCover

@[expose] public section

/-! In the collinear case the four frame points have planar
neighborhoods, so only the two hits can be active. In the remaining
case we use the hit exclusions for the selected support plane. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def SparsePlane (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧
    (∀ i, H (K.curve (t i)) = d) ∧ SparseSix K t {y | H y = d}

theorem Selected.sparsePlane {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} {a b : Time} {p u v : ℝ} {X Y : Point} (sel : Selected K hw hs x)
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y) (ahead : AheadHits K x a b)
    (no : ¬ HasTrefoilHexagon K) (sp : ¬ CollinearFrame K hw hs x →
      ∀ P ∈ Support.planes K, SparseSix K (orderedTimes hw hs x a b) P) :
    SparsePlane K (orderedTimes hw hs x a b) := by
  let t := orderedTimes hw hs x a b
  by_cases cf : CollinearFrame K hw hs x
  · obtain ⟨H,d,hn,inside⟩ := sel.2.1
      ⟨a,b,fit.order,fit.width,fit.separated,all_on_frame_line fit cf,ahead⟩
    have e (j : Fin 4) : H (vertices K w x j) = d := by
      rw [← clock_vertices]
      exact (show clock w x j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset (inside j))
    refine ⟨H,d,hn,?_,?_⟩
    · intro i
      fin_cases i
      · exact e 0
      · exact e 1
      · change H (K.curve (orderedTimes hw hs x a b 2)) = _
        rw [← fit.red]
        exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) X
      · exact e 2
      · exact e 3
      · change H (K.curve (orderedTimes hw hs x a b 5)) = _
        rw [← fit.blue]
        exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) Y
    have closed : IsClosed {y | H y = d} :=
      isClosed_eq H.continuous_of_finiteDimensional continuous_const
    have inactive (i) : vertices K w x i ∉ K.activeImage {y | H y = d} := by
      rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
      exact fun e => e.2 (inside i)
    have low : SparseHits K w x {y | H y = d} True True :=
      ⟨fun i _ _ _ _ _ hi => (inactive i hi).elim,fun i _ _ hi => (inactive i hi).elim,
        fun i hi => (inactive i hi).elim⟩
    exact low.on_six hw hs a b (fun _ => trivial) (fun _ => trivial)
  have nl : ¬ OnLine K t := by
    intro line
    apply cf
    intro j
    rw [ordered_rearLine K hw hs x a b, common_line fit.order fit.width line,
      ← six_frame K hw hs x a b j]
    exact line _
  obtain ⟨P,hp,on⟩ := (fit.alternative.resolve_left no).resolve_left nl
  have sparse := sp cf P hp
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,on,sparse⟩
  intro h
  have hn' : H.toLinearMap n = 1 := hn
  simp [h] at hn'

end
end Tame.Ray.Box
