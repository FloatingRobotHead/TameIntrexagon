module

public import LateArm
public import MixedContacts

@[expose] public section

/-!
# Mixed contacts in actual records

The before and after bounds are triggered by any departure of the
corresponding sign at the actual nearer contact. Thus a two-sided
contact gives both inequalities in the same record. The other
selected contact carries only its prescribed angular sign.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} {rev : Bool}

structure LateMixed (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (u : ℝ) (q : Fin 5 → ℝ) (j : Fin 6) : Prop where
  lt : 0 < j
  first : K.curve (q 0) ∈ A.I
  last : K.curve (q 2) ∈ A.J
  turn : ArmTurn rev q
  order : ScaleArray.Cluster.InOrder rev q
  plane : ∀ i, E.H (K.curve (q i)) = E.d
  inside : ∀ i, i ≠ 1 → i ≠ slot j → q i ∈ interior (K.curve ⁻¹' A.P)
  leaves : ∃ᶠ x in 𝓝 (q 1), 0 < -u * (E.H (K.curve x) - E.d)
  partner : ∃ᶠ x in 𝓝 (q (slot j)), 0 < Model.orient j * (E.H (K.curve x) - E.d)
  only : ∀ᶠ x in 𝓝 (q (slot j)), 0 ≤ Model.orient j * (E.H (K.curve x) - E.d)
  before : (∃ᶠ x in 𝓝 (q 1), E.H (K.curve x) < E.d) →
    ∀ x ∈ uIoo (q 0) (q 1), E.H (K.curve x) ≤ E.d
  after : (∃ᶠ x in 𝓝 (q 1), E.d < E.H (K.curve x)) →
    ∀ x ∈ uIoo (q 1) (q 2), E.d ≤ E.H (K.curve x)
  gap : ArmBoundary K A.I A.J E.flip E (q 0) (q 2)

namespace LateMixed
variable {q : Fin 5 → ℝ} {j : Fin 6} {u : ℝ} (r : LateMixed A E rev u q j)
include r

theorem before_of_pos (h : 0 < u) : ∀ x ∈ uIoo (q 0) (q 1), E.H (K.curve x) ≤ E.d :=
  r.before (r.leaves.mono fun _ hx => sub_neg.mp (neg_of_mul_pos_right hx (neg_nonpos.mpr h.le)))

theorem after_of_neg (h : u < 0) : ∀ x ∈ uIoo (q 1) (q 2), E.d ≤ E.H (K.curve x) :=
  r.after (r.leaves.mono fun _ hx => sub_pos.mp (pos_of_mul_pos_right hx (neg_nonneg.mpr h.le)))

end LateMixed

namespace ScaleArray.Cluster
variable (c : A.Cluster m n E a other)

theorem actual_ends (rev : Bool) (k : ℕ) :
    K.curve (c.actualFive rev k 0) ∈ A.I ∧ K.curve (c.actualFive rev k 2) ∈ A.J := by
  obtain ⟨ha,hu,hf,hg⟩ := A.pin.ends _ _ (c.signed k).1
  unfold actualFive
  rw [curve_fiveTimes,curve_fiveTimes]
  have e : fiveIdx rev 0 = 0 := by cases rev <;> rfl
  rw [e, Function.comp_apply, fiveProjection]
  constructor
  · split
    · exact hu
    · exact ha
  · cases rev
    · exact hf
    · exact hg

private theorem actual_turn {q : Fin 5 → ℝ} (ord : InOrder rev q) :
    ArmTurn rev q := by
  obtain ⟨ord,dir⟩ := ord
  cases rev
  · rcases ord with ⟨inc,len⟩ | ⟨dec,_⟩
    · exact ⟨inc (by decide),inc (by decide), (inc (by decide : (2 : Fin 5) < 4)).trans len⟩
    exact (lt_asymm (dir (by decide : (0 : Fin 5) < 1)) (dec (by decide))).elim
  rcases ord with ⟨inc,_⟩ | ⟨dec,len⟩
  · exact (lt_asymm (dir (by decide : (0 : Fin 5) < 1)) (inc (by decide))).elim
  exact ⟨dec (by decide),dec (by decide), len.trans (add_lt_add_left (dec (by decide)) _)⟩

private theorem actual_reads (rev : Bool) (k : ℕ) (sg : c.ActualSigns rev k) :
    let q := c.actualFive rev k
    let i := firstLabel rev c.i c.j
    let j := lastLabel rev c.i c.j
    (∃ᶠ x in 𝓝 (q (slot i)),
      0 < ((if rev then other else a) * Model.orient i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (q (slot j)),
      0 < ((if rev then a else other) * Model.orient j) * (E.H (K.curve x) - E.d)) := by
  cases rev
  · exact sg
  simpa only [ActualSigns,firstLabel,lastLabel,readLabel,if_true,mirror_orient]
    using And.symm sg

theorem late_mixed (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ht : c.lateTrim) (o : c.ordered) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (zero : firstLabel rev c.i c.j = 0) (one : (if rev then a else other) = 1)
    (ne : (if rev then other else a) ≠ 0) :
    ∀ᶠ k in atTop, LateMixed A E rev (if rev then other else a)
      (c.actualFive rev k) (lastLabel rev c.i c.j) := by
  have recov := c.recovered ht o rev pen
  have s := c.sample rev ht o pen
  rw [zero,one] at s
  have endonly := (mix.contact ne (i := 0) s no).only
  have loc := (tendsto_pi_nhds.mp recov.conv _).eventually
    (eventually_eventually_nhds.mpr endonly)
  filter_upwards [recov.order,loc,c.actual_interiors ht o rev,
    c.late_arm ht o rev recov no E,c.late_arm ht o rev recov no E.flip]
    with k ord only inside bound flip
  have reads := c.actual_reads rev k (recov.signs k)
  simp only [zero,one,one_mul] at reads
  obtain ⟨l,r⟩ := c.actual_ends rev k
  have turn := actual_turn ord
  have short : if rev then c.actualFive rev k 2 < c.actualFive rev k 0 ∧
      c.actualFive rev k 0 < c.actualFive rev k 2 + 1
    else c.actualFive rev k 0 < c.actualFive rev k 2 ∧
      c.actualFive rev k 2 < c.actualFive rev k 0 + 1 := by
    cases rev <;> exact ⟨turn.1.trans turn.2.1,turn.2.2⟩
  refine ⟨s.lt,l,r,turn,ord,recov.plane k,?_,?_,reads.2,only,?_,?_,mix.boundary l r short⟩
  · intro i hi hj
    have hi' : i ≠ slot (firstLabel rev c.i c.j) := by rw [zero]; exact hi
    cases rev
    · exact inside i hi' hj
    · exact inside i hj hi'
  · simpa [slot,Model.orient] using reads.1
  · intro neg
    exact bound true (Or.inl ⟨neg,axis_partner (p := c.actualFive rev k)
      (K := K) (H := E.H) (d := E.d) s.lt reads.2 _ rfl⟩)
  · intro pos x hx
    apply neg_le_neg_iff.mp
    refine flip false (Or.inl ⟨pos.mono (fun y hy => neg_lt_neg hy),?_⟩) x hx
    simpa [Partner,PlaneEquation.flip] using axis_partner (p := c.actualFive rev k)
      (K := K) (H := E.H) (d := E.d) s.lt reads.2 _ rfl

end ScaleArray.Cluster
end
end Tame.Ray.Box
