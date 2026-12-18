module

public import LineJoin
public import ReadSigns
public import StartMarker
public import PicEqStation

@[expose] public section

/-! Five original positions recovered from one convergent family. The
selected labels are kept at their true times, with either station order. -/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section

def ArmTurn (rev : Bool) (p : Fin 5 → ℝ) : Prop :=
  if rev then p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1
  else p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1

structure FiveSample (K : Knot) {P : Set Space} (I J : Set Space)
    (E : PlaneEquation P) (rev : Bool) (p : Fin 5 → ℝ) (i j : Fin 6) (u v : ℝ) : Prop where
  lt : i < j
  front : ¬ (i = 1 ∧ j = 4)
  rear : ¬ (i = 2 ∧ j = 3)
  first : K.curve (p 0) ∈ I
  last : K.curve (p 2) ∈ J
  turn : ArmTurn rev p
  order : FiveOrder p
  plane : ∀ k, E.H (K.curve (p k)) = E.d
  pen : Pentagon (K.curve ∘ p)
  approx : ∀ M, E.H M ≠ E.d → Approximable K E.H E.d M p (slot i) (slot j)
  si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < (u * Model.orient i) * (E.H (K.curve x) - E.d)
  sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < (v * Model.orient j) * (E.H (K.curve x) - E.d)
  start : i = 1 → ∃ x ∈ uIoo (p 0) (p 2), 0 < -u * (E.H (K.curve x) - E.d)

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ}

namespace ScaleArray.Cluster
variable (c : A.Cluster m n E a b)

def ordered : Prop :=
  c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧ c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1

theorem turn (o : c.ordered) (rev : Bool) : ArmTurn rev (fiveTimes c.t rev) := by
  obtain ⟨h0,h2,h3,h4,h5⟩ := o
  cases rev <;> simp [ArmTurn,fiveTimes,fiveIdx,h0,h2,h4,h5] <;> linarith

theorem keep (rev : Bool) (ht : c.lateTrim) (o : c.ordered)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space} (eq : A.P = {x | H x = d}) (off : H M ≠ d) :
    Approximable K H d M (fiveTimes c.t rev) (slot (firstLabel rev c.i c.j))
      (slot (lastLabel rev c.i c.j)) := by
  have ord := fiveOrder o rev
  have ne := slot_ne (c.labels ht rev).1 (c.labels ht rev).2.1
  have l := read_curve K c.t c.collapse rev c.i
  have r := read_curve K c.t c.collapse rev c.j
  cases rev
  · exact c.approximable eq off pen ord ne l r
  intro U hu
  obtain ⟨v,hv,vi,vj,pl,good⟩ := c.approximable eq off pen ord ne.symm l r U hu
  exact ⟨v,hv,vj,vi,pl,good⟩

theorem sample (rev : Bool) (ht : c.lateTrim) (o : c.ordered)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) :
    FiveSample K A.I A.J E rev (fiveTimes c.t rev)
      (firstLabel rev c.i c.j) (lastLabel rev c.i c.j)
      (if rev then b else a) (if rev then a else b) := by
  obtain ⟨ij,na,nw⟩ := c.labels ht rev
  obtain ⟨first,last,last'⟩ := c.limit_intervals
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have hi := read_side E c.collapse rev c.i si
  have hj := read_side E c.collapse rev c.j sj
  refine ⟨ij,na,nw,?_,?_,c.turn o rev,fiveOrder o rev,c.five_on E.plane rev,pen,
    fun _ off => c.keep rev ht o pen E.plane off,?_,?_,?_⟩
  · rw [curve_fiveTimes]; cases rev <;> exact first
  · rw [curve_fiveTimes]; cases rev
    · exact last
    · exact last'
  · cases rev
    · exact hi
    · simpa only [firstLabel,readLabel,if_true,mirror_orient] using hj
  · cases rev
    · exact hj
    · simpa only [lastLabel,readLabel,if_true,mirror_orient] using hi
  intro label
  cases rev
  · obtain ⟨x,hx,sg⟩ := c.start_forward ht label
    exact ⟨x,by simpa [fiveTimes,fiveIdx,uIoo_of_lt (o.1.trans o.2.1)] using hx,sg⟩
  · have j : c.j = 4 := (show ∀ k, mirrorLabel k = 1 → k = 4 by decide) c.j label
    obtain ⟨x,hx,sg⟩ := c.start_reverse ht j
    have l := o.2.2.2.1.trans o.2.2.2.2
    exact ⟨x,by simpa [fiveTimes,fiveIdx,uIoo_of_gt l] using hx,sg⟩

end ScaleArray.Cluster

def ScaleArray.Ready (A : ScaleArray K L) (m : ℕ) : Prop :=
  ∀ n, ∀ {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b),
    c.lateTrim ∧ c.ordered ∧ c.picture

theorem ScaleArray.ready (A : ScaleArray K L) : ∀ᶠ m in atTop, A.Ready m := by
  filter_upwards [A.models_strict,A.separate,A.full_order] with m strict trim full
  intro n E a b c
  exact ⟨c.mono.tendsto_atTop.eventually (trim n),full n c,c.present (strict n c)⟩

end
end Tame.Ray.Box
