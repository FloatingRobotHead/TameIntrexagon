module

public import CommonFar
public import ArrayEnds

@[expose] public section

/-! If the limiting front point is active on a collinear line,
the two rear frame points lie in the interior of their section.
Thus a small perturbation of either time stays in the section. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle Rear
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem active_front (label : c.i = 4 ∨ c.j = 1) :
    K.curve (c.t 0) ∈ K.activeImage A.P := by
  rcases label with hi|hj
  · have h := side_active (listed_closed A.pin.listed) E (c.on_plane _) c.limiting_signs.2.1
    rw [hi] at h
    exact h
  have h := side_active (listed_closed A.pin.listed) E (c.on_plane _) c.limiting_signs.2.2
  rw [hj] at h
  rw [← c.collapse]
  exact h

theorem exceptional_rear (label : c.i = 4 ∨ c.j = 1) (exc : c.exception) :
    (∀ᶠ s in 𝓝 (c.t 3), K.curve s ∈ A.J) ∧
    (∀ᶠ s in 𝓝 (c.t 4), K.curve s ∈ A.J) := by
  have act : vertices K 0 c.x 0 ∈ K.activeImage A.P := by
    rw [c.frame_points]
    exact active_front c label
  have safe (j : Fin 4) (diff : vertices K 0 c.x 0 ≠ vertices K 0 c.x j) :
      vertices K 0 c.x j ∉ K.activeImage A.P := by
    have on (i) : vertices K 0 c.x i ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
    rcases exc.2.crosses _ A.pin.listed 0 j diff (on _) (on _) with left|right
    · exact False.elim (left.inactive (by rw [clock_vertices]; exact act))
    rw [←clock_vertices]
    exact right.inactive
  have near {t : ℝ} (hit : K.curve t ∈ A.J) (off : K.curve t ∉ K.activeImage A.P) :
      ∀ᶠ s in 𝓝 t, K.curve s ∈ A.J := by
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed A.pin.listed)] at off
    have pl : t ∈ interior (K.curve ⁻¹' A.P) :=
      by_contra fun no => off ⟨A.pin.right.on_plane hit,no⟩
    obtain ⟨l,r,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp pl)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact A.pin.right.inside hit (s := s)
      (fun _ h => sub (ordConnected_Ioo.uIcc_subset ht hs h)) _ right_mem_uIcc
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have w := safe 2 (by rw [c.frame_points,c.frame_points]
                       exact knot_distinct K (h02.trans h23) (h34.trans (h45.trans_lt h50)))
  have z := safe 3 (by rw [c.frame_points,c.frame_points]
                       exact knot_distinct K ((h02.trans h23).trans h34) (h45.trans_lt h50))
  rw [c.frame_points] at w z
  exact ⟨near c.right_end w,near c.right_tip z⟩

end
end Tame.Ray.Box.Common
