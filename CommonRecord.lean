module

public import CommonOrder

@[expose] public section

/-!
# The two actual signed records in the one-sided case

With the normal positive at both ends, absence of a negative departure
at either end forces the ordered pair 01 or 45, according to the order
on the component. The corresponding hit lies outside the section. A
positive marker lies strictly between that hit and the far frame arc.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
  {E : PlaneEquation A.P}

/-- A test carries actual signed contacts and a positive marker.
Times are those of the record, including the uncollapsed front arc. -/
def Marked (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (z : (A.test m n k).S) : Prop :=
  let t := A.clock6 z
  if rev then
    A.Signed E (-1) 1 4 5 z ∧
    Incoming K E.H E.d (t 0) false ∧ K.curve (t 5) ∉ A.I ∧
    ∃ s ∈ Ioo (t 4) (t 5), E.d < E.H (K.curve s)
  else
    A.Signed E 1 (-1) 0 1 z ∧
    Incoming K E.H E.d (t 1) true ∧ K.curve (t 2) ∉ A.I ∧
    ∃ s ∈ Ioo (t 2) (t 3), E.d < E.H (K.curve s)

theorem no_negative (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    {s : ℝ} (neg : Access K E (-1) (K.curve s)) : K.curve s ∉ A.I := by
  intro inI
  have pos := arm_end_nonneg (listed_closed A.pin.listed) E A.pin.left
    (only false) (only true) s inI
  obtain ⟨u,hu,le⟩ := ((access_curve.mp neg).and_eventually pos).exists
  exact le.not_gt (by simpa using hu)

theorem forward (same : A.I = A.J)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k)))
    (bands : ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) false) :
    ∃ z : (A.test m n k).S, Marked A E false z := by
  obtain ⟨z,hz,i,j,lt,si,sj,_⟩ := A.both (cell m n k) E 1 one_ne_zero
  have sg : A.Signed E 1 (-1) i j z := ⟨hz,lt,si,sj⟩
  obtain ⟨li,lj⟩ := signed_labels sg (bands z hz)
  simp only [Bool.false_eq_true,↓reduceIte] at li lj
  let t := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono t := fit.order
  have len : t 5 < t 0 + 1 := fit.width
  have au := ord (by decide : (0 : Fin 6) < 1)
  have vw := ord (by decide : (2 : Fin 6) < 3)
  have front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ A.I := (trim _ hz).1 false
  have w : K.curve (t 3) ∈ A.I := by rw [same]; exact (A.pin.ends _ _ hz).2.2.1
  rw [side_iff_access] at si sj
  have nj : j ≠ 3 := by
    rintro rfl
    exact no_negative only (s := t 3) (by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sj) w
  obtain rfl : j = 1 := by omega
  obtain rfl : i = 0 := by omega
  have u : Access K E 1 (K.curve (t 1)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sj
  have v : Access K E (-1) (K.curve (t 2)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using si
  have off := no_negative only v
  obtain ⟨q,vq,qw⟩ := exists_between vw
  have wv : t 3 < t 2 + 1 := by
    linarith [ord (by decide : (0 : Fin 6) < 2),ord (by decide : (3 : Fin 6) < 5)]
  have mark := (both false _ q _ ⟨vq,qw,wv⟩ off w).1
  rw [uIoo_of_lt vw] at mark
  exact ⟨z,sg,terminal A.pin.left E au front u,off,mark⟩

theorem backward (same : A.I = A.J)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k)))
    (bands : ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) true) :
    ∃ z : (A.test m n k).S, Marked A E true z := by
  obtain ⟨z,hz,i,j,lt,si,sj,ai,aj⟩ := A.both (cell m n k) E (-1) (by norm_num)
  rw [neg_neg] at sj
  have sg : A.Signed E (-1) 1 i j z := ⟨hz,lt,si,sj⟩
  let t := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono t := fit.order
  have len : t 5 < t 0 + 1 := fit.width
  have lab (i : Fin 6) := labels (listed_closed A.pin.listed) A.pin.left ord len
    (bands z hz) (i := i)
  have li : i = 2 ∨ i = 4 ∨ i = 5 := lab i ai
  have lj : j = 2 ∨ j = 4 ∨ j = 5 := lab j aj
  have au := ord (by decide : (0 : Fin 6) < 1)
  have zd := ord (by decide : (4 : Fin 6) < 5)
  have front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ A.I := (trim _ hz).1 false
  have p : K.curve (t 4) ∈ A.I := by rw [same]; exact (A.pin.ends _ _ hz).2.2.2
  rw [side_iff_access] at si sj
  have ni : i ≠ 2 := by
    rintro rfl
    exact no_negative only (s := t 4) (by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using si) p
  obtain rfl : i = 4 := by omega
  obtain rfl : j = 5 := by omega
  have a : Access K E 1 (K.curve (t 0)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using si
  have d : Access K E (-1) (K.curve (t 5)) := by simpa [Model.orient, t, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sj
  have off := no_negative only d
  obtain ⟨q,zq,qd⟩ := exists_between zd
  have dz : t 5 < t 4 + 1 := by linarith [ord (by decide : (0 : Fin 6) < 4)]
  have mark := (both true _ q _ ⟨zq,qd,dz⟩ off p).1
  rw [uIoo_of_gt zd] at mark
  have inc : Incoming K E.H E.d (t 0) false := by
    have f := access_curve.mp a
    refine (f.and_eventually (gt_mem_nhds au)).mono fun s h => ?_
    have up : E.d < E.H (K.curve s) := by simpa using h.1
    refine ⟨lt_of_not_ge fun bad => ?_,up⟩
    have on := A.pin.left.on_plane (front s ⟨bad,h.2.le⟩)
    rw [E.plane] at on
    exact up.ne' on
  exact ⟨z,sg,inc,off,mark⟩

def Test (A : ScaleArray K L) (E : PlaneEquation A.P) (m n k : ℕ) : Prop :=
  ∃ rev : Bool, (∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) rev) ∧ ∃ z : (A.test m n k).S, Marked A E rev z

theorem marked_tests (same : A.I = A.J)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Test A E m n k := by
  filter_upwards [A.separate] with m hm
  intro n
  filter_upwards [hm n] with k trim
  obtain ⟨rev,bands⟩ := fixed_order same trim
  refine ⟨rev,bands,?_⟩
  cases rev
  · exact forward same both only trim bands
  exact backward same both only trim bands

theorem reduction (same : A.I = A.J) :
    ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.I r) ∧
      ((∃ r, ArmEnd K (-E.H) (-E.d) A.I r) ∨
        ((∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) ∧
          ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Test A E m n k)) := by
  obtain ⟨E,both⟩ := same_normal same
  refine ⟨E,both,?_⟩
  by_cases h : ∃ r, ArmEnd K (-E.H) (-E.d) A.I r
  · exact Or.inl h
  push Not at h
  exact Or.inr ⟨h,marked_tests same both h⟩

end
end Tame.Ray.Box.Common
