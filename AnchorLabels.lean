module

public import IntervalSquares
public import LargeSections

@[expose] public section

/-! Every common choice of plane and two intervals occurs at the reference
level. That level has a positive lower bound on both chord lengths. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {d : PinData K L}

abbrev SectionLabel := Set Space × Set Space × Set Space

def anchorLabels (d : PinData K L) : Set SectionLabel :=
  {q | q.1 ∈ Support.planes K ∧ SectionInterval K q.1 q.2.1 ∧ SectionInterval K q.1 q.2.2 ∧
    ∃ z ∈ d.S 0 (d.T 0), Carries K (d.W 0) z.1 q.1 ∧
      let v := vertices K (d.W 0) z.1
      v 0 ∈ q.2.1 ∧ v 1 ∈ q.2.1 ∧ v 2 ∈ q.2.2 ∧ v 3 ∈ q.2.2}

theorem FixedSections.in_list {I J : Set Space} (fixed : FixedSections d I J) :
    (d.P,I,J) ∈ anchorLabels d := by
  obtain ⟨z,hz,b⟩ := d.hits 0 _ (d.corner 0)
  exact ⟨d.listed,fixed.1,fixed.2.1,z,hz,fun j => (d.sub b j).2,fixed.2.2.1 _ b⟩

private theorem anchor_size (d : PinData K L) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : FrameBase d.τ,
      ε ≤ dist (K.curve (start x i)) (K.curve (start x i + gap (d.W 0) x i)) := by
  obtain ⟨z,_,_⟩ := d.hits 0 _ (d.corner 0)
  let F (x : FrameBase d.τ) :=
    dist (K.curve (start x i)) (K.curve (start x i + gap (d.W 0) x i))
  have cf : Continuous F := (K.continuous.comp (start_continuous i)).dist
    (K.continuous.comp ((start_continuous i).add (gap_continuous (d.W 0) i)))
  obtain ⟨x,_,low⟩ := isCompact_univ.exists_isMinOn ⟨z.1,mem_univ _⟩ cf.continuousOn
  have g := gap_mem (d.hs 0) x i
  refine ⟨F x,dist_pos.mpr ?_,fun y => low (mem_univ y)⟩
  exact knot_distinct K (lt_add_of_pos_right _ ((d.hw 0).trans_le g.1))
    (add_lt_add_right (g.2.trans_lt (sub_lt_self _ (d.hw 0))) _)

theorem FromRays.finite_labels (r : FromRays d) : (anchorLabels d).Finite := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,labels,ctrl⟩ := r
  obtain ⟨f,_,fin,att,_⟩ := labels 0 (d.corner 0)
  obtain ⟨a,ha,lowA⟩ := anchor_size d false
  obtain ⟨b,hb,lowB⟩ := anchor_size d true
  let big (P : Set Space) (ε : ℝ) :=
    {I : Set Space | SectionInterval K P I ∧ ∃ x ∈ I, ∃ y ∈ I, ε ≤ dist x y}
  let D (P : Set Space) := ({P} : Set (Set Space)) ×ˢ big P a ×ˢ big P b
  have size (P) : (D P).Finite :=
    (finite_singleton _).prod ((large_sections_finite K P ha).prod (large_sections_finite K P hb))
  apply (fin.biUnion (fun P _ => size P)).subset
  rintro ⟨P,I,J⟩ ⟨hp,si,sj,z,hz,on,e⟩
  obtain ⟨g,one⟩ := at_grid_test (ctrl 0) (d.eqs 0) 0 (d.corner 0) hz
  let x : ↥(Prod.fst '' d.S 0 (d.T 0)) := ⟨z.1,mem_image_of_mem _ hz⟩
  have fe : f x = P := attached_eq_of_grid g one (att x) hp on
  apply mem_iUnion₂.mpr
  refine ⟨P,⟨x,fe⟩,rfl,⟨si,_,e.1,_,e.2.1,?_⟩,⟨sj,_,e.2.2.1,_,e.2.2.2,?_⟩⟩
  · exact lowA z.1
  exact lowB z.1

end
end Tame.Ray.Box
