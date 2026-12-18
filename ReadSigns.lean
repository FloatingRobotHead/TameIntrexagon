module

public import PicEqOrder
public import SignSlot
public import ConeReduction

@[expose] public section

/-! Read angular labels in the order corresponding to the nearer hit.
Reversing traversal swaps the signed requests as well as the label order. -/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

def mirrorLabel : Fin 6 → Fin 6 := ![5,4,3,2,1,0]
def firstLabel (rev : Bool) (i j : Fin 6) := if rev then mirrorLabel j else i
def lastLabel (rev : Bool) (i j : Fin 6) := if rev then mirrorLabel i else j
def readLabel (rev : Bool) (i : Fin 6) := if rev then mirrorLabel i else i

theorem mirror_orient (i) : Model.orient (mirrorLabel i) = Model.orient i := by
  fin_cases i <;> simp [Model.orient,mirrorLabel]

theorem read_order (rev : Bool) {i j : Fin 6} (lt : i < j) (ab : ¬(i=1 ∧ j=4))
    (wz : ¬(i=2 ∧ j=3)) :
    let u := firstLabel rev i j
    let v := lastLabel rev i j
    u < v ∧ ¬(u=1 ∧ v=4) ∧ ¬(u=2 ∧ v=3) := by
  revert wz ab lt j i rev
  decide

theorem read_clock (t : Fin 6 → ℝ) (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) :
    fiveTimes t rev (slot (readLabel rev i)) = t (modelToCyclic i) ∨
      fiveTimes t rev (slot (readLabel rev i)) = t (modelToCyclic i) + 1 := by
  cases rev <;> fin_cases i <;>
    simp [fiveTimes, fiveIdx, slot, readLabel, mirrorLabel, modelToCyclic, eq]

theorem read_curve (K : Knot) (t : Fin 6 → ℝ) (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) :
    K.curve (fiveTimes t rev (slot (readLabel rev i))) = K.curve (t (modelToCyclic i)) := by
  rcases read_clock t eq rev i with e|e
  · rw [e]
  · rw [e,K.periodic]

theorem read_side {K : Knot} {P : Set Space} (E : PlaneEquation P)
    {t : Fin 6 → ℝ} (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) {s : ℝ}
    (h : Displacement.upAt (fun x => s * (E.H (K.curve x) - E.d)) (t (modelToCyclic i))) :
    ∃ᶠ x in 𝓝 (fiveTimes t rev (slot (readLabel rev i))), 0 < s * (E.H (K.curve x) - E.d) := by
  have freq : ∃ᶠ x in 𝓝 (t (modelToCyclic i)), 0 < s * (E.H (K.curve x) - E.d) :=
    mem_closure_iff_frequently.mp h
  rcases read_clock t eq rev i with e|e
  · rwa [e]
  rw [e]
  intro no
  have conv := (show Continuous (fun y : ℝ => y+1) by fun_prop).tendsto (t (modelToCyclic i))
  obtain ⟨y,hy,contra⟩ := (freq.and_eventually (conv.eventually no)).exists
  change ¬ 0 < s * (E.H (K.curve (y+1)) - E.d) at contra
  rw [K.periodic y] at contra
  exact contra hy

def PlaneEquation.flip {P : Set Space} (E : PlaneEquation P) : PlaneEquation P where
  H := -E.H
  d := -E.d
  n := -E.n
  normalized := by simp [E.normalized]
  plane := by simp [E.plane]

def PlaneEquation.read {P : Set Space} (E : PlaneEquation P) (rev : Bool) :=
  if rev then E.flip else E

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def lateTrim : Prop :=
  ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))

theorem not_rear_pair (ht : c.lateTrim) : ¬ (c.i = 2 ∧ c.j = 3) := by
  rintro ⟨ei,ej⟩
  obtain ⟨k,hk⟩ := ht.exists
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  rw [ei] at si
  rw [ej] at sj
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact (hk _ inside).2.2
    ⟨side_active (listed_closed A.pin.listed) E (on 3) sj,
     side_active (listed_closed A.pin.listed) E (on 4) si⟩

theorem labels (ht : c.lateTrim) (rev : Bool) :
    let u := firstLabel rev c.i c.j
    let v := lastLabel rev c.i c.j
    u < v ∧ ¬(u=1 ∧ v=4) ∧ ¬(u=2 ∧ v=3) :=
  read_order rev c.limiting_signs.1 (c.not_front_pair ht) (c.not_rear_pair ht)

theorem read_signs (c : A.Cluster m n E a (-a)) (rev : Bool) :
    let p := fiveTimes c.t rev
    let F := E.read rev
    (∃ᶠ x in 𝓝 (p (slot (firstLabel rev c.i c.j))),
      0 < (a * Model.orient (firstLabel rev c.i c.j)) * (F.H (K.curve x) - F.d)) ∧
    (∃ᶠ x in 𝓝 (p (slot (lastLabel rev c.i c.j))),
      0 < (-a * Model.orient (lastLabel rev c.i c.j)) * (F.H (K.curve x) - F.d)) := by
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have hi := read_side E c.collapse rev c.i si
  have hj := read_side E c.collapse rev c.j sj
  cases rev
  · exact ⟨hi,hj⟩
  change (∃ᶠ x in 𝓝 (fiveTimes c.t true (slot (mirrorLabel c.j))),
    0 < (a * Model.orient (mirrorLabel c.j)) * (-E.H (K.curve x) - -E.d)) ∧
    (∃ᶠ x in 𝓝 (fiveTimes c.t true (slot (mirrorLabel c.i))),
    0 < (-a * Model.orient (mirrorLabel c.i)) * (-E.H (K.curve x) - -E.d))
  rw [mirror_orient,mirror_orient]
  exact ⟨hj.mono fun x hx => by linarith only [hx],hi.mono fun x hx => by linarith only [hx]⟩

end ScaleArray.Cluster
end
end Tame.Ray.Box
