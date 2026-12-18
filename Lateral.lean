module

public import LineFreedom

@[expose] public section

/-! A single defining coordinate on the plane for the limiting line. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

structure Lateral where
  F : Space →ₗ[ℝ] ℝ
  d : ℝ
  zero : ∀ y ∈ through K c.l, F y = d
  exact_on : ∀ y ∈ A.P, F y = d → y ∈ through K c.l
  nontrivial : ∃ y ∈ A.P, F y ≠ d
  vanishes : ∀ j, F (K.curve (c.t j)) = d

theorem lateral (exc : c.freeLine) : Nonempty c.Lateral := by
  obtain ⟨M⟩ := Rear.OrientedPlane.listed A.pin.listed
  obtain ⟨i,j,ne,_,_⟩ := exc.2.1
  have line (i) : vertices K 0 c.x i ∈ through K c.l := by
    fin_cases i
    · rw [c.frame_points]
      exact exc.1.1
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact exc.1.1
    · exact c.W
    · exact c.Z
  have on (v) : vertices K 0 c.x v ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
  let X := vertices K 0 c.x i
  let Y := vertices K 0 c.x j
  have axis : axisLine X (Y-X) = through K c.l :=
    chord_line (A := K.curve c.l.1) (V := c.l.2) (line i) (line j) ne
  let F := M.area (Y-X)
  have zero (y) (hy : y ∈ through K c.l) : F y = F X := by
    rw [← axis] at hy
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show y-X ∈ Submodule.span ℝ {Y-X} from hy)
    have h : F (Y-X) = 0 := by unfold F; linarith [M.swap (Y-X) (Y-X)]
    rw [← sub_eq_zero,← map_sub,← hr,map_smul,h,smul_zero]
  have exact_on (y) (hy : y ∈ A.P) (h : F y = F X) : y ∈ through K c.l := by
    rw [← axis]
    apply M.area_zero (M.diff (on i) (on j)) (M.diff (on i) hy) (sub_ne_zero.mpr ne.symm)
    change F (y-X) = 0
    rw [map_sub,h,sub_self]
  have nontrivial : ∃ y ∈ A.P, F y ≠ F X := by
    have extra : ∃ v : Fin 6, v ≠ modelToCyclic c.i ∧ v ≠ modelToCyclic c.j := by
      by_cases ei : modelToCyclic c.i = 0
      · by_cases ej : modelToCyclic c.j = 1
        · exact ⟨2,by rw [ei]; decide,by rw [ej]; decide⟩
        exact ⟨1,by rw [ei]; decide, Ne.symm ej⟩
      by_cases ej : modelToCyclic c.j = 0
      · by_cases ei' : modelToCyclic c.i = 1
        · exact ⟨2,by rw [ei']; decide,by rw [ej]; decide⟩
        exact ⟨1,Ne.symm ei',by rw [ej]; decide⟩
      exact ⟨0,Ne.symm ei,Ne.symm ej⟩
    obtain ⟨v,hi,hj⟩ := extra
    obtain ⟨u,_,hu,off⟩ := mem_closure_iff.mp (exc.2.2 v hi hj) _ isOpen_univ (mem_univ _)
    exact ⟨K.curve u,interior_subset (s := K.curve ⁻¹' A.P) hu,fun h => off (exact_on _ (interior_subset (s := K.curve ⁻¹' A.P) hu) h)⟩
  have h0 := zero _ exc.1.1
  have h3 : F (K.curve (c.t 3)) = F X := zero _ ((c.frame_points 2) ▸ c.W)
  have h4 : F (K.curve (c.t 4)) = F X := zero _ ((c.frame_points 3) ▸ c.Z)
  refine ⟨⟨F,F X,zero,exact_on,nontrivial,?_⟩⟩
  intro j
  fin_cases j
  · exact h0
  · change F (K.curve (c.t 1)) = _
    rw [c.collapse,h0]
  · change F (K.curve (c.t 2)) = _
    rw [c.red]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring
  · exact h3
  · exact h4
  · change F (K.curve (c.t 5)) = _
    rw [c.blue]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring

end
end Tame.Ray.Box.ScaleArray.Cluster
