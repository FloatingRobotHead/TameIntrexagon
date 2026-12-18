module

public import FullArcSequence

@[expose] public section

/-!
# Translating the projected and rebuilt pentagons to one turn

The retained front parameter determines the translation. All three
projected parameters then coincide exactly with the chosen record lifts.
For a rebuilt pentagon the inactive rear endpoint stays strictly in the
interior of the section, and the same translation yields the arc order.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ} {z : (A.test m 0 k).S} {x : Fin 4 → ℝ}

private theorem Stage.projected_eq (h : Stage A E a b rev z x) :
    let p := projected A rev z
    K.curve (finalTime rev a b) = K.curve (p 0) ∧
    K.curve (x 0) = K.curve (p 3) ∧ K.curve (x 1) = K.curve (p 2) ∧
    K.curve (x 2) = K.curve (p 1) ∧ K.curve (x 3) = K.curve (p 4) := by
  obtain ⟨_,_,r,s,t,u,v⟩ := h.lifts
  cases rev <;>
    simp only [projected,ScaleArray.projectFive,Bool.false_eq_true,↓reduceIte,
      curve_fiveTimes] <;> exact ⟨u,r,s,t,v⟩

private theorem Stage.period (h : Stage A E a b rev z x) :
    ∀ l : ℝ, K.curve (l+(finalTime rev a b - projected A rev z 0)) = K.curve l := by
  have e := h.projected_eq.1
  have fr := K.embedded ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ((knot_fract K _).trans (e.trans (knot_fract K _).symm))
  intro l
  let j : ℤ := ⌊projected A rev z 0⌋ - ⌊finalTime rev a b⌋
  have eq : l+(finalTime rev a b - projected A rev z 0) = l-(j:ℝ) := by
    unfold j
    rw [Int.cast_sub]
    unfold Int.fract at fr
    linarith only [fr]
  rw [eq]
  simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := l) j

private theorem same_lift {p q : ℝ} (e : K.curve p = K.curve q)
    (l : p < q+1) (r : q < p+1) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · exact (knot_distinct K h r e).elim
  · exact h
  exact (knot_distinct K h l e.symm).elim

theorem Stage.projected_lifts (h : Stage A E a b rev z x) (ab : a < b) :
    let p := projected A rev z
    let d := finalTime rev a b - p 0
    p 3+d = x 0 ∧ p 2+d = x 1 ∧ p 1+d = x 2 := by
  intro p d
  have ord : ScaleArray.Cluster.InOrder (!rev) p := by
    cases rev <;> exact h.far.2.2.1.order
  obtain ⟨_,r,s,t,_⟩ := h.projected_eq
  have per (l : ℝ) : K.curve (l+d) = K.curve l := h.period l
  have dr : p 0 + d = finalTime rev a b := add_sub_cancel _ _
  have old := h.lifts.2.1
  have place (i : Fin 5) (ii : 0 < i) (iq : i < 4) (j : Fin 4) (jb : j < 3)
      (e : K.curve (x j) = K.curve (p i)) : p i+d = x j := by
    apply same_lift ((per _).trans e.symm)
    all_goals
      cases rev
      · have anti : StrictAnti p := ord.2
        have down := anti ii
        have lo := anti iq
        have span : p 0 < p 4+1 := ord.1.elim
          (fun h => (lt_asymm (h.1 ii) down).elim) And.right
        change p 0 + d = b at dr
        change Arc.Across a _ _ _ b _ at old
        fin_cases j <;> first
        | exact ((by decide : ¬ (3:Fin 4) < 3) jb).elim
        | simp only [Fin.zero_eta,Fin.reduceFinMk]
          rcases old with g|g <;> linarith only [g,ab,dr,down,lo,span]
      · have mono : StrictMono p := ord.2
        have up := mono ii
        have hi := mono iq
        have span : p 4 < p 0+1 := ord.1.elim And.right
          (fun h => (lt_asymm (h.1 ii) up).elim)
        change p 0 + d = a at dr
        change Arc.Across b _ _ _ a _ at old
        fin_cases j <;> first
        | exact ((by decide : ¬ (3:Fin 4) < 3) jb).elim
        | simp only [Fin.zero_eta,Fin.reduceFinMk]
          rcases old with g|g <;> linarith only [g,ab,dr,up,hi,span]
  exact ⟨place 3 (by decide) (by decide) 0 (by decide) r,place 2 (by decide) (by decide) 1 (by decide) s,
    place 1 (by decide) (by decide) 2 (by decide) t⟩

private theorem inside_turn (full : FullArc K A.P A.I E a b) {r : ℝ}
    (hr : K.curve r ∈ A.I) (inactive : K.curve r ∉ K.activeImage A.P)
    (win : b-1 < r ∧ r < a+1) : r ∈ Ioo a b := by
  obtain ⟨y,⟨ay,yb⟩,eq⟩ := full.cover r hr
  have e : y = r := same_lift eq (by linarith [win.1]) (by linarith [win.2])
  subst y
  have bad (pos : ∃ᶠ s in 𝓝 r, E.d < E.H (K.curve s)) : False :=
    inactive ((active_iff_access (E := E) (A.pin.left.on_plane hr) (mem_range_self _)).mpr
      (.inl (access_curve.mpr (by simpa using pos))))
  refine ⟨ay.lt_of_ne ?_,yb.lt_of_ne ?_⟩
  · rintro rfl
    exact bad full.start
  rintro rfl
  exact bad full.stop

theorem Stage.relift (h : Stage A E a b rev z x) (ab : a < b) (v : Fin 5 → ℝ)
    (ord : ScaleArray.Cluster.InOrder (!rev) v)
    (eq : v 0 = projected A rev z 0) (te : v 4 = projected A rev z 4)
    (inside : ∀ s ∈ uIcc (v 0) (v 3), K.curve s ∈ A.I)
    (full : FullArc K A.P A.I E a b) (inactive : K.curve (v 3) ∉ K.activeImage A.P) :
    let w := initialTime rev a b
    let u := finalTime rev a b
    let d := u - v 0
    (∀ l : ℝ, K.curve (l+d) = K.curve l) ∧ K.curve u = K.curve (v 0) ∧
      K.curve (x 3) = K.curve (v 4) ∧ Arc.Across w (v 3+d) (v 2+d) (v 1+d) u (x 3) := by
  intro w u d
  have per (l : ℝ) : K.curve (l+d) = K.curve l := by
    unfold d u
    rw [eq]
    exact h.period l
  refine ⟨per,by rw [eq]; exact h.projected_eq.1,by rw [te]; exact h.projected_eq.2.2.2.2,?_⟩
  have on : K.curve (v 3 + d) ∈ A.I := by rw [per]; exact inside _ right_mem_uIcc
  have ia : K.curve (v 3 + d) ∉ K.activeImage A.P := by rwa [per]
  have old := h.lifts.2.1
  have vd : v 0 + d = u := add_sub_cancel _ _
  have sh := full.short
  cases rev
  · change Arc.Across a _ _ _ b _ at old
    change v 0 + d = b at vd
    change Arc.Across a _ _ _ b _
    have anti : StrictAnti v := ord.2
    have vu := anti (by decide : (0 : Fin 5) < 1)
    have tv := anti (by decide : (1 : Fin 5) < 2)
    have st := anti (by decide : (2 : Fin 5) < 3)
    have rs := anti (by decide : (3 : Fin 5) < 4)
    have span : v 0 < v 4+1 := ord.1.elim
      (fun h => (lt_asymm (h.1 (by decide : (0 : Fin 5) < 1)) vu).elim) And.right
    have area := inside_turn full on ia ⟨by linarith,by linarith⟩
    rcases old with g|g
    · exact Or.inl ⟨area.1,by linarith,by linarith,by linarith,g.2.2.2.2⟩
    · exfalso; linarith only [ab,g]
  change Arc.Across b _ _ _ a _ at old
  change v 0 + d = a at vd
  change Arc.Across b _ _ _ a _
  have mono : StrictMono v := ord.2
  have uv := mono (by decide : (0 : Fin 5) < 1)
  have vt := mono (by decide : (1 : Fin 5) < 2)
  have ts := mono (by decide : (2 : Fin 5) < 3)
  have sr := mono (by decide : (3 : Fin 5) < 4)
  have span : v 4 < v 0+1 := ord.1.elim And.right
    (fun h => (lt_asymm (h.1 (by decide : (0 : Fin 5) < 1)) uv).elim)
  have area := inside_turn full on ia ⟨by linarith,by linarith⟩
  rcases old with g|g
  · exfalso; linarith only [ab,g]
  exact Or.inr ⟨g.1,by linarith,by linarith,by linarith,area.2,g.2.2.2.2.2⟩

end
end Tame.Ray.Box.Common
