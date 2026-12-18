module

public import CanonicalSection
public import CommonData

@[expose] public section

/-!
# One choice of the two endpoints for all the records

The positive endpoint U is the actual end of the lifted planar interval.
The first frame point R is strictly interior since the other two signed
points have used up the active positions. Lift V into the complementary gap.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {P I : Set Space} {E : PlaneEquation P} {a b u r s t v : ℝ}
    {rev : Bool}

private theorem FullArc.terminal (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hu : K.curve u ∈ I) (inc : Incoming K E.H E.d u (!rev)) :
    K.curve (if rev then a else b) = K.curve u := by
  obtain ⟨y,⟨ay,yb⟩,eq⟩ := h.cover u hu
  have pos := (inc.shift eq.symm).1
  rw [show u+(y-u) = y by ring] at pos
  have on (x) (hx : x ∈ Icc a b) : E.H (K.curve x) = E.d := by
    have p := sec.on_plane (h.arc _ hx)
    rw [E.plane] at p
    exact p
  cases rev
  · rcases yb.eq_or_lt with e|lt
    · subst y; exact eq
    obtain ⟨x,⟨xy,up⟩,xb⟩ := (pos.and_eventually (gt_mem_nhds lt)).exists
    exact (up.ne' (on x ⟨ay.trans (show y < x from xy).le,xb.le⟩)).elim
  rcases ay.eq_or_lt with e|lt
  · subst y; exact eq
  obtain ⟨x,⟨xy,up⟩,ax⟩ := (pos.and_eventually (lt_mem_nhds lt)).exists
  exact (up.ne' (on x ⟨ax.le,(show x < y from xy).le.trans yb⟩)).elim

private theorem FullArc.interior (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hr : K.curve r ∈ I) (inactive : K.curve r ∉ K.activeImage P)
    (win : (b-1 < r ∧ r < b) ∨ (a < r ∧ r < a+1)) : r ∈ Ioo a b := by
  obtain ⟨y,⟨ay,yb⟩,eq⟩ := h.cover r hr
  have short := h.short
  have e : y = r := by
    rcases lt_trichotomy y r with lt|e|gt
    · exact (knot_distinct K lt (by rcases win with h|h <;> linarith) eq).elim
    · exact e
    exact (knot_distinct K gt (by rcases win with h|h <;> linarith) eq.symm).elim
  subst y
  have bad (pos : ∃ᶠ x in 𝓝 r, E.d < E.H (K.curve x)) : False :=
    inactive ((active_iff_access (E := E) (sec.on_plane hr) (mem_range_self _)).mpr
      (.inl (access_curve.mpr (by simpa using pos))))
  refine ⟨ay.lt_of_ne ?_,yb.lt_of_ne ?_⟩
  · rintro rfl
    exact bad h.start
  rintro rfl
  exact bad h.stop

def initialTime (rev : Bool) (a b : ℝ) := if rev then b else a
def finalTime (rev : Bool) (a b : ℝ) := if rev then a else b

theorem FullArc.across (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hr : K.curve r ∈ I) (inactive : K.curve r ∉ K.activeImage P)
    (hu : K.curve u ∈ I) (inc : Incoming K E.H E.d u (!rev))
    (out : K.curve v ∉ I) (plane : K.curve v ∈ P) (neg : Access K E (-1) (K.curve v))
    (ord : if rev then v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < v+1
           else r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < r+1) :
    ∃ R S T V, Arc.Ends K E.H E.d (initialTime rev a b) (finalTime rev a b) V ∧
      Arc.Across (initialTime rev a b) R S T (finalTime rev a b) V ∧
      K.curve R = K.curve r ∧ K.curve S = K.curve s ∧ K.curve T = K.curve t ∧
      K.curve (finalTime rev a b) = K.curve u ∧ K.curve V = K.curve v := by
  let d := finalTime rev a b - u
  have endEq : K.curve (finalTime rev a b) = K.curve u := h.terminal sec hu inc
  have per (x) : K.curve (x+d) = K.curve x := (inc.shift endEq.symm).2 x
  have on (z) (hz : z ∈ Icc a b) : E.H (K.curve z) = E.d := by
    have p := sec.on_plane (h.arc _ hz)
    rw [E.plane] at p
    exact p
  have iv : K.curve (v+d) ∉ I := by rwa [per]
  have ir : K.curve (r+d) ∈ I := by rwa [per]
  have ia : K.curve (r+d) ∉ K.activeImage P := by rwa [per]
  have vOn : E.H (K.curve (v+d)) = E.d := by rw [per]; rw [E.plane] at plane; exact plane
  have vNeg : ∃ᶠ z in 𝓝 (v+d), E.H (K.curve z) < E.d := by
    rw [← per v] at neg
    simpa [access_curve] using neg
  refine ⟨r+d,s+d,t+d,v+d,?_,?_,per _,per _,per _,endEq,per _⟩
  · cases rev
    · exact ⟨by rw [show uIcc (initialTime false a b) (finalTime false a b) = Icc a b from
          uIcc_of_le h.lt.le]; exact on,vOn,h.start,h.stop,vNeg⟩
    exact ⟨by rw [show uIcc (initialTime true a b) (finalTime true a b) = Icc a b from
          uIcc_of_ge h.lt.le]; exact on,vOn,h.stop,h.start,vNeg⟩
  have eq : u+d = finalTime rev a b := add_sub_cancel _ _
  cases rev
  · change u+d = b at eq
    change r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < r+1 at ord
    have inside := h.interior sec ir ia (Or.inl ⟨by linarith,by linarith⟩)
    have lt : v+d < a+1 := by
      by_contra! bad
      apply iv
      rw [← K.periodic.sub_eq (v+d)]
      exact h.arc _ ⟨by linarith,by linarith [inside.2]⟩
    exact Or.inl ⟨inside.1,by linarith,by linarith,show t+d < b by linarith,
      show b < v+d by linarith,lt⟩
  change u+d = a at eq
  change v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < v+1 at ord
  have inside := h.interior sec ir ia (Or.inr ⟨by linarith,by linarith⟩)
  have lt : b < v+d+1 := by
    by_contra! bad
    apply iv
    rw [← K.periodic (v+d)]
    exact h.arc _ ⟨by linarith [inside.1],bad⟩
  exact Or.inr ⟨show v+d < a by linarith,show a < t+d by linarith,by linarith,
    by linarith,inside.2,lt⟩

end
end Tame.Ray.Box.Common
