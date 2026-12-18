module

public import CommonArc

@[expose] public section

/-!
# A normal with positive markers at both ends of the common section

The request (1,-1) forces either a positive terminal departure or
a negative initial departure. Applying the same result to the opposite
normal and using existence of incoming signs gives a common normal.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {P I : Set Space} {t : Fin 6 → ℝ} {L : Set (Set Space)}
    {A : ScaleArray K L} {m n k : ℕ} {a b : ℝ}

theorem terminal (hi : SectionInterval K P I) (E : PlaneEquation P) (lt : a < b)
    (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) (pos : Access K E 1 (K.curve b)) :
    Incoming K E.H E.d b true := by
  have f := access_curve.mp pos
  refine (f.and_eventually (lt_mem_nhds lt)).mono fun s h => ?_
  have up : E.d < E.H (K.curve s) := by simpa using h.1
  refine ⟨lt_of_not_ge fun bad => ?_,up⟩
  have on := hi.on_plane (arc s ⟨h.2.le,bad⟩)
  rw [E.plane] at on
  exact up.ne' on

theorem initial (hi : SectionInterval K P I) (E : PlaneEquation P) (lt : a < b)
    (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) (neg : Access K E (-1) (K.curve a)) :
    Incoming K (-E.H) (-E.d) a false := by
  have f := access_curve.mp neg
  refine (f.and_eventually (gt_mem_nhds lt)).mono fun s h => ?_
  have down : E.H (K.curve s) < E.d := by simpa using h.1
  refine ⟨lt_of_not_ge fun bad => ?_,neg_lt_neg down⟩
  have on := hi.on_plane (arc s ⟨bad,h.2.le⟩)
  rw [E.plane] at on
  exact down.ne on

theorem signed_labels {E : PlaneEquation A.P} {i j : Fin 6} {z : (A.test m n k).S}
    (sg : A.Signed E 1 (-1) i j z) {rev : Bool} (band : Band K A.I (A.clock6 z) rev) :
    (if rev then i = 2 ∨ i = 4 ∨ i = 5 else i = 0 ∨ i = 1 ∨ i = 3) ∧
    (if rev then j = 2 ∨ j = 4 ∨ j = 5 else j = 0 ∨ j = 1 ∨ j = 3) := by
  have hp := listed_closed A.pin.listed
  have on := ((A.pin.universal _ E).1 z sg.1).1
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have lab (i : Fin 6) := labels hp A.pin.left fit.order fit.width band (i := i)
  exact ⟨lab (i := i) (side_active hp E (on (modelToCyclic i)) sg.2.2.1),
    lab (i := j) (side_active hp E (on (modelToCyclic j)) sg.2.2.2)⟩

theorem sign_choice (same : A.I = A.J) (E : PlaneEquation A.P)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ArmEnd K E.H E.d A.I true ∨ ArmEnd K (-E.H) (-E.d) A.I false := by
  obtain ⟨z,hz,i,j,lt,si,sj,_⟩ := A.both (cell m n k) E 1 one_ne_zero
  have sg : A.Signed E 1 (-1) i j z := ⟨hz,lt,si,sj⟩
  have hp := listed_closed A.pin.listed
  have hi := A.pin.left
  let t := A.clock6 z
  have ord : StrictMono t := ((A.control.marked _).reg.real z.val z.property).fit.order
  have au := ord (by decide : (0 : Fin 6) < 1)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ A.I := (trim _ hz).1 false
  have rear : ∀ s ∈ Icc (t 3) (t 4), K.curve s ∈ A.I := by
    rw [same]
    exact (trim _ hz).1 true
  rw [side_iff_access] at si sj
  rcases record_bands same trim hz with band|band
  · obtain ⟨li,lj⟩ := signed_labels sg band
    have h : j = 1 ∨ j = 3 := by simp only [Bool.false_eq_true,↓reduceIte] at lj; omega
    rcases h with rfl|rfl
    · left
      have u : Access K E 1 (K.curve (t 1)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sj
      exact (terminal hi E au front u).on_arm hi hp E.plane (front _ ⟨au.le,le_rfl⟩)
    right
    have w : Access K E (-1) (K.curve (t 3)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sj
    exact (initial hi E wz rear w).on_arm hi hp E.flip.plane (rear _ ⟨le_rfl,wz.le⟩)
  obtain ⟨li,lj⟩ := signed_labels sg band
  have h : i = 2 ∨ i = 4 := by simp only [↓reduceIte] at li; omega
  rcases h with rfl|rfl
  · left
    have p : Access K E 1 (K.curve (t 4)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using si
    exact (terminal hi E wz rear p).on_arm hi hp E.plane (rear _ ⟨wz.le,le_rfl⟩)
  right
  have q : Access K E (-1) (K.curve (t 0)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using si
  exact (initial hi E au front q).on_arm hi hp E.flip.plane (front _ ⟨le_rfl,au.le⟩)

theorem same_normal (same : A.I = A.J) :
    ∃ E : PlaneEquation A.P, ∀ rev, ArmEnd K E.H E.d A.I rev := by
  obtain ⟨E⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  obtain ⟨m,hm⟩ := A.separate.exists
  obtain ⟨k,hk⟩ := (hm 0).exists
  have h := sign_choice same E hk
  have g : ArmEnd K (-E.H) (-E.d) A.I true ∨ ArmEnd K E.H E.d A.I false := by
    simpa [PlaneEquation.flip] using sign_choice same E.flip hk
  have f := arm_end_choice (listed_closed A.pin.listed) E A.pin.left false
  have b := arm_end_choice (listed_closed A.pin.listed) E A.pin.left true
  by_cases u : ArmEnd K E.H E.d A.I true ∧ ArmEnd K E.H E.d A.I false
  · exact ⟨E,fun rev => by cases rev; exact u.2; exact u.1⟩
  refine ⟨E.flip,?_⟩
  rintro (_|_)
  · exact f.elim (fun p => h.resolve_left (fun q => u ⟨q,p⟩)) id
  · exact b.elim (fun p => g.resolve_right (fun q => u ⟨p,q⟩)) id

end
end Tame.Ray.Box.Common
