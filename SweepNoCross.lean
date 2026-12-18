module

public import SweepMixedCross
public import SweepPentagon
public import SweepThresholdRear

@[expose] public section

/-!
# No admissible transverse slice of an alternating bracket

The available sign at the fixed endpoint and the disjunction supplied
by the sweep already suffice for the two marker tests. The two rear
positions can be replaced by a single point of J between them.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Triangle ScaleArray.Sweep
noncomputable section

def Crossing (A Q F G P : Space) : Prop :=
  ∃ l x : Space →ₗ[ℝ] ℝ, ∃ c ∈ Ioo (0:ℝ) 1,
    let Y := c • A + (1-c) • P
    x (F-Y) * l (G-Y) = l (F-Y) * x (G-Y) ∧
    l (F-P) < l (Y-P) ∧ l (Y-P) < l (Q-P) ∧
    0 < l (Q-P) ∧ l (Q-P) < l (G-P) ∧
    (slope l x P Q - slope l x P G) * l (Q-P) ∈
      uIoo 0 ((x (Y-P) - slope l x P G * l (Y-P)) *
        (l (G-P)-l (Q-P))/(l (G-P)-l (Y-P)))

private theorem crossing_strict {A Q F G P : Space} (cross : Crossing A Q F G P)
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space} (off : H M ≠ d)
    (a : H A = d) (q : H Q = d) (f : H F = d) (g : H G = d) (p : H P = d) :
    Nonempty (Marker A Q F G P) ∧ Submodule.span ℝ {M-A,F-A,G-A} = ⊤ := by
  obtain ⟨l,x,c,hc,line,lf,hy,hv,ht,slice⟩ := cross
  exact sweep_cross off a q f g p hc rfl line lf hy hv ht slice

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}
    {p z : (A.test m n k).S}

theorem MixedEnds_exclude (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    {v : Fin 5 → ℝ} (ord : FiveOrder v) (first : K.curve (v 0) ∈ A.I)
    (f : K.curve (v 2) ∈ A.J) (plane : ∀ i, K.curve (v i) ∈ A.P)
    (pos : Access K E 1 (K.curve (v 4)))
    (danger : Access K E (-1) (K.curve (v 1)) ∨ Access K E 1 (K.curve (v 3))) :
    ¬ Crossing (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2))
      (K.curve (v 3)) (K.curve (v 4)) := by
  intro cross
  have out := A.pin.left.outside A.pin.right mix.distinct first
  have on (i : Fin 5) : E.H (K.curve (v i)) = E.d := by
    have hi := plane i
    rw [E.plane] at hi
    exact hi
  have off : E.H (K.curve (v 0) + E.n) ≠ E.d := by
    rw [map_add,on,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  exact no (mix.sweep_pentagon ord f pos (danger.imp_right fun g => ⟨g,Or.inl out⟩)
    on (crossing_strict cross off (on 0) (on 1) (on 2) (on 3) (on 4)))

private theorem between_order {u : Fin 6 → ℝ}
    (ord : if rev then StrictMono u ∧ u 5 < u 0+1 else StrictAnti u ∧ u 0 < u 5+1)
    {f : ℝ} (hf : f ∈ uIcc (u 2) (u 3)) :
    FiveOrder ![u 0,u 1,f,u 4,u 5] := by
  split at ord
  · obtain ⟨inc,span⟩ := ord
    rw [uIcc_of_le (inc (show (2 : Fin 6) < 3 by decide)).le] at hf
    refine Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,span⟩
    intro i
    fin_cases i
    · exact inc (show (0 : Fin 6) < 1 by decide)
    · exact (inc (show (1 : Fin 6) < 2 by decide)).trans_le hf.1
    · exact hf.2.trans_lt (inc (show (3 : Fin 6) < 4 by decide))
    · exact inc (show (4 : Fin 6) < 5 by decide)
  · obtain ⟨dec,span⟩ := ord
    rw [uIcc_of_ge (dec (show (2 : Fin 6) < 3 by decide)).le] at hf
    refine Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,span⟩
    intro i
    fin_cases i
    · exact dec (show (0 : Fin 6) < 1 by decide)
    · exact hf.2.trans_lt (dec (show (1 : Fin 6) < 2 by decide))
    · exact (dec (show (3 : Fin 6) < 4 by decide)).trans_le hf.1
    · exact dec (show (4 : Fin 6) < 5 by decide)

theorem Alternating.no_cross (a : Alternating A E rev t y p z)
    (h : Persistent A E rev x y s t) (no : ¬ HasTrefoilHexagon K) :
    ∃ u : Fin 6 → ℝ,
      (if rev then StrictMono u ∧ u 5 < u 0+1 else StrictAnti u ∧ u 0 < u 5+1) ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = ((A.test m n k).base z).val (if rev then 2 else 3) ∧
      K.curve (u 3) = ((A.test m n k).base z).val (if rev then 3 else 2) ∧
      K.curve (u 4) = A.hitPoint rev z ∧
      K.curve (u 5) = point K rev t ∧
      ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J ∧
        ¬ Crossing (K.curve (u 0)) (K.curve (u 1)) (K.curve f)
          (K.curve (u 4)) (K.curve (u 5)) := by
  obtain ⟨u,ord,e,q,l,r,g,b⟩ := a.ordered h
  refine ⟨u,ord,e,q,l,r,g,b,?_⟩
  intro f hf
  let v : Fin 5 → ℝ := ![u 0,u 1,f,u 4,u 5]
  have first : K.curve (u 0) ∈ A.I := e.symm ▸ (A.pin.ends _ _ a.last).1
  obtain ⟨_,_,lw,rw'⟩ := A.pin.ends _ _ a.last
  have left : K.curve (u 2) ∈ A.J := by rw [l]; split <;> assumption
  have right : K.curve (u 3) ∈ A.J := by rw [r]; split <;> assumption
  have fj := h.arm.rear ord first left right f hf
  refine ⟨fj,?_⟩
  have eq := b.trans a.fixed.symm
  have plane : ∀ i, K.curve (v i) ∈ A.P := by
    intro i
    fin_cases i
    · exact A.pin.left.on_plane first
    · exact q.symm ▸ (A.hits_on (!rev) ⟨z,a.last,rfl⟩ E).2
    · exact A.pin.right.on_plane fj
    · exact g.symm ▸ (A.hits_on rev ⟨z,a.last,rfl⟩ E).2
    · exact eq.symm ▸ (A.hits_on rev ⟨p,a.first,rfl⟩ E).2
  have pos : Access K E 1 (K.curve (u 5)) := by
    rw [eq,access_hit]
    exact a.positive
  have danger : Access K E (-1) (K.curve (u 1)) ∨ Access K E 1 (K.curve (u 4)) := by
    rw [q,g,access_hit,access_hit]
    exact a.danger
  exact MixedEnds_exclude h.mixed no (v := v) (between_order (rev := rev) (u := u) ord hf) first fj plane pos danger

end
end Tame.Ray.Box.Mixed.Sweep
