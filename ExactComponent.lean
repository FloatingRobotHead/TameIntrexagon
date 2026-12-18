module

public import ForcedArc

@[expose] public section

/-! The forced interval is a full connected component of the plane
section. It is also a full component of each qualifying set of hits. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

theorem Forced.component (h : Forced A E rev x y s t m n k) :
    connectedComponentIn (range K.curve ∩ A.P) (point K rev s) =
      point K rev '' Icc s t := by
  have st := h.conflict.interior.2.1
  have sub : point K rev '' Icc s t ⊆ range K.curve ∩ A.P := by
    rintro _ ⟨u,hu,rfl⟩
    exact A.hits_on rev (h.full u hu) E
  have start := mem_image_of_mem (point K rev) (left_mem_Icc.mpr st)
  refine Subset.antisymm ?_
    ((isPreconnected_Icc.image _ (point_cont K rev).continuousOn).subset_connectedComponentIn start sub)
  intro w hw
  obtain ⟨z,ez,on⟩ := K.section_interval (listed_closed A.pin.listed) (sub start).2 hw
  let v := orientTime rev z
  have ev : point K rev v = w := by unfold point v; rwa [orientTime_twice]
  have flat (u) (hu : u ∈ uIcc s v) : height K E rev u = 0 := by
    have mem : orientTime rev u ∈ uIcc (orientTime rev s) (orientTime rev v) := by
      cases rev
      · exact hu
      simp only [orientTime,if_true,mem_uIcc]
      rw [mem_uIcc] at hu
      exact hu.elim (fun a => Or.inr ⟨neg_le_neg a.2,neg_le_neg a.1⟩)
        (fun a => Or.inl ⟨neg_le_neg a.2,neg_le_neg a.1⟩)
    unfold v at mem
    rw [orientTime_twice] at mem
    have pl := on _ mem
    rw [E.plane] at pl
    exact sub_eq_zero.mpr pl
  refine ⟨v,⟨?_,?_⟩,ev⟩
  · by_contra! vs
    obtain ⟨u,⟨hu,neg⟩,vu⟩ := (h.conflict.left.and_eventually (lt_mem_nhds vs)).exists
    rw [uIcc_of_ge vs.le] at flat
    exact neg.ne (flat _ ⟨vu.le,hu.2.le⟩)
  by_contra! tv
  obtain ⟨u,⟨hu,pos⟩,uv⟩ := (h.conflict.right.and_eventually (gt_mem_nhds tv)).exists
  rw [uIcc_of_le (st.trans tv.le)] at flat
  exact pos.ne' (flat _ ⟨st.trans hu.1.le,uv.le⟩)

theorem Forced.hit_component (h : Forced A E rev x y s t m n k) :
    connectedComponentIn (A.allHits rev m n k) (point K rev s) = point K rev '' Icc s t := by
  have sub : point K rev '' Icc s t ⊆ A.allHits rev m n k := image_subset_iff.mpr h.full
  have start := mem_image_of_mem (point K rev) (left_mem_Icc.mpr h.conflict.interior.2.1)
  refine Subset.antisymm ?_
    ((isPreconnected_Icc.image _ (point_cont K rev).continuousOn).subset_connectedComponentIn start sub)
  rw [← h.component]
  exact connectedComponentIn_mono _ fun _ hu => A.hits_on rev hu E

end
end Tame.Ray.Box.Mixed
