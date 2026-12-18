module

public import PentagonLimit

@[expose] public section

/-! In a collinear limit two different frame contacts straddle the line.
Every position other than the two selected labels is approachable by
points off the line that have planar neighborhoods. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem off_line {P : Set Space} {l : LineParam}
    (good : through K l ∉ rationalLines K) {t : ℝ} (inside : t ∈ interior (K.curve ⁻¹' P)) :
    t ∈ closure (interior (K.curve ⁻¹' P) \ K.curve ⁻¹' through K l) := by
  apply mem_closure_iff.mpr
  intro s hs h
  obtain ⟨ε,he,small⟩ := Metric.isOpen_iff.mp (hs.inter isOpen_interior) t ⟨h,inside⟩
  by_contra no
  apply good
  apply rational_of_arc K l (show t < t + ε/2 by linarith)
  intro u hu
  have near : u ∈ s ∩ interior (K.curve ⁻¹' P) := by
    apply small
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  exact by_contra fun out => no ⟨u,near.1,near.2,out⟩

def across (y : Space) : Prop :=
  y ∈ through K c.l ∧ y ∉ K.activeImage A.P ∧
    ∃ (t : ℝ) (X : Space), K.curve t = y ∧ X ∈ through K c.l ∧ X ≠ y ∧
      Rear.Straddles K A.P X t

def freeLine : Prop :=
  c.exception ∧
  (∃ i j : Fin 4, vertices K 0 c.x i ≠ vertices K 0 c.x j ∧
    c.across (vertices K 0 c.x i) ∧ c.across (vertices K 0 c.x j)) ∧
  (∀ u : Fin 6, u ≠ modelToCyclic c.i → u ≠ modelToCyclic c.j →
    c.t u ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l))

theorem movable (exc : c.exception) (u : Fin 6) (hi : u ≠ modelToCyclic c.i)
    (hj : u ≠ modelToCyclic c.j) :
    c.t u ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l) := by
  apply isClosed_closure.mem_of_tendsto (c.time_limit u)
  apply Eventually.of_forall
  intro k
  obtain ⟨inside,ij,si,sj⟩ := c.signed k
  obtain ⟨on,sparse⟩ := (A.pin.universal _ E).1 (c.z (c.φ k)) inside
  have cp := listed_closed A.pin.listed
  have inactive := sparse _ _ u (modelToCyclic_injective.ne ij.ne) hi.symm hj.symm
    (side_active cp E (on _) si) (side_active cp E (on _) sj)
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp] at inactive
  apply off_line exc.2.good
  exact by_contra (fun no => inactive ⟨on u,no⟩)

theorem free_of_exception (exc : c.exception) : c.freeLine := by
  have mem (i) : vertices K 0 c.x i ∈ through K c.l := by
    fin_cases i
    · rw [c.frame_points]
      exact exc.1
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact exc.1
    · exact c.W
    · exact c.Z
  have ac (i j) (ne : vertices K 0 c.x i ≠ vertices K 0 c.x j)
      (h : Rear.Straddles K A.P (vertices K 0 c.x j) (clock 0 c.x i)) :
      c.across (vertices K 0 c.x i) :=
    ⟨mem i,by rw [← clock_vertices]; exact h.inactive,_,_,clock_vertices K 0 c.x i,mem j,ne.symm,h⟩
  have cross (i j) (ne : vertices K 0 c.x i ≠ vertices K 0 c.x j) :
      c.across (vertices K 0 c.x i) ∨ c.across (vertices K 0 c.x j) := by
    have on (v) : vertices K 0 c.x v ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
    exact (exc.2.crosses A.P A.pin.listed i j ne (on i) (on j)).imp (ac i j ne) (ac j i ne.symm)
  refine ⟨exc,?_,c.movable exc⟩
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have lt := h02.trans h23
  have last := h45.trans_lt h50
  have pq : vertices K 0 c.x 0 ≠ vertices K 0 c.x 2 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K lt (h34.trans last)
  have pr : vertices K 0 c.x 0 ≠ vertices K 0 c.x 3 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K (lt.trans h34) last
  have qr : vertices K 0 c.x 2 ≠ vertices K 0 c.x 3 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K h34 (last.trans (add_lt_add_left lt _))
  rcases cross _ _ pq with hp|hq
  · rcases cross _ _ qr with hq|hr
    · exact ⟨0,2,pq,hp,hq⟩
    · exact ⟨0,3,pr,hp,hr⟩
  · rcases cross _ _ pr with hp|hr
    · exact ⟨0,2,pq,hp,hq⟩
    · exact ⟨2,3,qr,hq,hr⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
