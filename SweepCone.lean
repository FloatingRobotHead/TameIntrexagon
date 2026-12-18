module

public import SweepConeSigns
public import LateRecords

@[expose] public section

/-!
# Cone tests at one common index of the mixed arm

The late-record conclusions apply to every pair of multipliers on the
same test. The zero-coordinate cases retain the actual signed contact
and avoid any choice of a limiting sequence.
-/

namespace Tame.Ray.Box
open Set Filter Topology ConeTest
noncomputable section

variable {K : Knot} {L : Set (Set Space)}

structure ScaleArray.SweepRecords (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop where
  pos : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    A.mark z b < A.mark z (!b) → (A.test m n k).sweepHit E z rev x y r d →
    0 < r → 0 < d → (if b = rev then r ≤ d else d ≤ r) →
    b = rev ∧ ∃ i j, A.LateRecord E rev 1 i j z
  neg : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    A.mark z b < A.mark z (!b) → (A.test m n k).sweepHit E z rev x y r d →
    0 < r → d < 0 →
    b = rev ∧ ∃ i j, A.LateRecord E rev (-1) i j z
  horiz : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    A.mark z b < A.mark z (!b) → (A.test m n k).sweepHit E z rev x y r d →
    0 < r → d = 0 → b ≠ rev →
    (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1)
  vert : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    (A.test m n k).sweepHit E z rev x y r d →
    r = 0 → ∀ {s : ℝ}, (s = 1 ∨ s = -1) → 0 < s * d →
    (A.test m n k).sweepNonneg E z (!rev) →
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-s)
  red : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    (A.test m n k).sweepHit E z rev x y r d →
    (A.test m n k).sweepNonneg E z (!rev) → 0 ≤ r
  blue : ∀ (z : (A.test m n k).S),
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    (A.test m n k).sweepHit E z rev x y r d →
    (A.test m n k).sweepNonneg E z rev → 0 ≤ d

variable {A : ScaleArray K L} {E : PlaneEquation A.P} {m : ℕ} {rev : Bool}

theorem MixedEnds.sweep_records (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRecords E rev m n k := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n] with k axis op
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  have order (z : D.S) {b : Bool} (lt : A.mark z b < A.mark z (!b)) {i j : Fin 6}
      (rec' : A.LateRecord E rev (-1) i j z) : b = rev := by
    have near := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le rec'.2.1
    cases b <;> cases rev <;> first | rfl | exact (lt_asymm lt near).elim
  constructor
  · intro z inside b x y r d ax lt hit hr hd ratio
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_pos h z inside reg ax hit hr hd ratio
    obtain ⟨eq,rec'⟩ := axis b i j z ⟨inside,ij,si,sj⟩ lt
    exact ⟨eq,i,j,rec'⟩
  · intro z inside b x y r d ax lt hit hr hd
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_neg h z inside reg ax hit hr hd
    have rec' := op i j z ⟨inside,ij,si,sj⟩
    exact ⟨order z lt rec',i,j,rec'⟩
  · intro z inside b x y r d ax lt hit hr hd other
    rcases D.sweep_horiz h z inside reg ax hit hr hd with ok | ⟨i,j,ij,si,sj⟩
    · exact ok
    exact (other (order z lt (op i j z ⟨inside,ij,si,sj⟩))).elim
  · intro z inside b x y r d ax hit hz s sign hsd nn
    exact D.sweep_vert h z inside reg ax hit hz sign hsd nn
  · intro z inside b x y r d ax hit nn
    exact D.sweep_red h z inside reg ax hit nn
  · intro z inside b x y r d ax hit nn
    exact D.sweep_blue h z inside reg ax hit nn

end
end Tame.Ray.Box
