module

public import MixedBracket
public import ArcSample

@[expose] public section

/-!
# The marker is supplied by the rear component

Access is defined in space, so this proof also permits a different lift
of the curve parameter and either orientation of the pentagon.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle Mixed
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {p : Fin 5 → ℝ}
  (mix : MixedEnds A E rev)
include mix

private theorem marker_between {x y : ℝ} (xy : x < y ∧ y < x+1 ∨ y < x ∧ x < y+1)
    (out : K.curve x ∉ A.J) (fin : K.curve y ∈ A.J) :
    ∃ m ∈ uIoo x y, E.d < E.H (K.curve m) := by
  rcases xy with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact (mix.final false x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1
  exact (mix.final true x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1

theorem signed_five (ord : FiveOrder p) (fin : K.curve (p 2) ∈ A.J)
    (plane : ∀ i, E.H (K.curve (p i)) = E.d)
    (pos : Access K E 1 (K.curve (p 4)))
    (signs : Access K E (-1) (K.curve (p 1)) ∨
      (Access K E 1 (K.curve (p 3)) ∧ (K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J))) :
    SignedFive K E.H E.d p := by
  have high : ∃ᶠ s in 𝓝 (p 4), E.d < E.H (K.curve s) := by
    simpa [access_curve,sub_pos] using pos
  refine ⟨plane,high,?_⟩
  have tail (out : K.curve (p 1) ∉ A.J) :
      ∃ m ∈ uIoo (p 1) (p 2), E.d < E.H (K.curve m) := by
    refine mix.marker_between ?_ out fin
    rcases ord with ⟨inc,h⟩|⟨dec,h⟩
    · exact Or.inl ⟨inc (by decide),by linarith only [inc (by decide : (0:Fin 5)<1), inc (by decide : (2:Fin 5)<4),h]⟩
    exact Or.inr ⟨dec (by decide),by linarith only [dec (by decide : (0:Fin 5)<1), dec (by decide : (2:Fin 5)<4),h]⟩
  rcases signs with neg | ⟨other,out⟩
  · have low : ∃ᶠ s in 𝓝 (p 1), E.H (K.curve s) < E.d := by
      simpa [access_curve,neg_sub,sub_pos] using neg
    have o : K.curve (p 1) ∉ A.J := by
      intro on
      obtain ⟨_,lt,le⟩ := (low.and_eventually (mix.near_J _ on)).exists
      exact lt.not_ge le
    obtain ⟨m,hm,h⟩ := tail o
    exact ⟨m,false,ord.marked hm,h,Or.inl ⟨rfl,low⟩⟩
  have hg : ∃ᶠ s in 𝓝 (p 3), E.d < E.H (K.curve s) := by
    simpa [access_curve,sub_pos] using other
  rcases out with o | o
  · have ef : p 0 < p 2 ∧ p 2 < p 0+1 ∨ p 2 < p 0 ∧ p 0 < p 2+1 := by
      rcases ord with ⟨inc,h⟩|⟨dec,h⟩
      · exact Or.inl ⟨inc (by decide),(inc (by decide : (2:Fin 5)<4)).trans h⟩
      exact Or.inr ⟨dec (by decide),by linarith only [h,dec (by decide : (2:Fin 5)<4)]⟩
    obtain ⟨m,hm,h⟩ := mix.marker_between ef o fin
    have ne : m ≠ p 1 := by rintro rfl; exact h.ne' (plane 1)
    have loc : m ∈ uIoo (p 0) (p 1) ∨ m ∈ uIoo (p 1) (p 2) := by
      simp only [uIoo_eq_union,mem_union,mem_Ioo] at hm ⊢
      grind
    rcases loc with left|right
    · exact ⟨m,true,ord.before left,h,Or.inr hg⟩
    exact ⟨m,false,ord.marked right,h,Or.inr hg⟩
  obtain ⟨m,hm,h⟩ := tail o
  exact ⟨m,false,ord.marked hm,h,Or.inr hg⟩

end Tame.Ray.Box.MixedEnds
