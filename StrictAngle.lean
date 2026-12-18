module

public import AngleChain

@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real
lemma strict_angle {r i j : Space} (F G : Form)
    (fr : F r=0) (fj : F j=0) (fi : F i≠0) (gr : G r=0) (gj : G j≠0) :
    angle r j < angle r i + angle i j := by
  have iz : i≠0 := by intro e; exact fi (by rw [e,map_zero])
  refine (angle_le_angle_add_angle _ _ _).lt_of_ne ?_
  intro eq
  rcases (angle_eq_angle_add_angle_iff iz).mp eq with pi|mem
  · obtain ⟨_,c,_,e⟩ := angle_eq_pi_iff.mp pi
    exact gj (by rw [e,map_smul,gr,smul_zero])
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp mem
  have f := congrArg F e
  exact fi (by simpa only [map_add,NNReal.smul_def,map_smul,fr,fj,smul_zero,zero_add] using f.symm)
end Tame.Curvature
