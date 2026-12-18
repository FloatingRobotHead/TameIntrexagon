module

public import SixPoints
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct
private theorem cross {g : ℝ → ℝ} (cg : Continuous g) {a b s : ℝ} (ab : a<b)
    (sign : (g a<s ∧ s<g b) ∨ (g b<s ∧ s<g a)) :
    ∃ x ∈ Ioo a b, g x = s := by
  rcases sign with ⟨l,r⟩|⟨r,l⟩
  · obtain ⟨x,h,e⟩ := intermediate_value_Icc ab.le cg.continuousOn ⟨l.le,r.le⟩
    exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩
  obtain ⟨x,h,e⟩ := intermediate_value_Icc' ab.le cg.continuousOn ⟨r.le,l.le⟩
  exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩


theorem points_from_alternation (K : Knot) (H : Form) (s : ℝ)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (mem : ∀ i, t i ∈ Ico 0 1)
    (h0 : H (K.curve (t 0)) < s) (h1 : s < H (K.curve (t 1)))
    (h2 : H (K.curve (t 2)) < s) (h3 : s < H (K.curve (t 3)))
    (h4 : H (K.curve (t 4)) < s) (h5 : s < H (K.curve (t 5))) :
    ∃ p : Fin 6 → Space, Function.Injective p ∧ ∀ i, p i ∈ range K.curve ∧ H (p i)=s := by
  let g := fun r => H (K.curve r)
  have cg : Continuous g := H.continuous_of_finiteDimensional.comp K.continuous
  have width : t 5 < t 0+1 := by linarith [(mem 0).1,(mem 5).2]
  have cr (i : Fin 6) : ∃ y ∈ Ioo (t i) (if i=5 then t 0+1 else t (i+1)), g y=s := by
    apply cross cg
    · fin_cases i <;> first | exact width | exact ord (by decide)
    fin_cases i <;> simp [g, K.periodic (t 0)] <;> first | exact Or.inl ⟨by assumption,by assumption⟩ | exact Or.inr ⟨by assumption,by assumption⟩
  choose x hx eq using cr

  have order : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := (hx i.castSucc).2
    have l := (hx i.succ).1
    fin_cases i <;> exact lt_trans (by simpa using h) l
  have widthx : x 5 < x 0 + 1 := by
    have w : x 5 < t 0 + 1 := by simpa using (hx 5).2
    linarith [(hx 0).1]
  have pair {i j : Fin 6} (h : i < j) : K.curve (x i) ≠ K.curve (x j) := by
    apply Ray.knot_distinct K (order h)
    have l := order.monotone (Fin.zero_le i)
    have r := order.monotone (Fin.le_last j)
    change x j ≤ x 5 at r
    linarith
  refine ⟨K.curve ∘ x,?_,fun i => ⟨⟨x i,rfl⟩,eq i⟩⟩
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (pair h e).elim
  · exact h
  · exact (pair h e.symm).elim

/-- The six-crossing plane can avoid any prescribed finite set of points. -/
theorem six_intersections_avoiding (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (range K.curve)) (S : Set Space) (fin : S.Finite) :
    ∃ (H : Form) (s : ℝ) (p : Fin 6 → Space), H ≠ 0 ∧ Function.Injective p ∧
      (∀ i, p i ∈ range K.curve ∧ H (p i)=s) ∧ ∀ v ∈ S, H v ≠ s := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K ta kn
  obtain ⟨H,s,nz,h0,h1,h2,h3,h4,h5⟩ := alternating_plane tr
  let lo := max (H (K.curve (t 0))) (max (H (K.curve (t 2))) (H (K.curve (t 4))))
  let hi := min (H (K.curve (t 1))) (min (H (K.curve (t 3))) (H (K.curve (t 5))))
  have low : lo < s := max_lt h0 (max_lt h2 h4)
  have high : s < hi := lt_min h1 (lt_min h3 h5)
  obtain ⟨z,hz,out⟩ := (Ioo_infinite (low.trans high)).exists_notMem_finite (fin.image H)
  have l0 := (le_max_left _ _ : H (K.curve (t 0)) ≤ lo)
  have l2 : H (K.curve (t 2)) ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : H (K.curve (t 4)) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
  have r1 := (min_le_left _ _ : hi ≤ H (K.curve (t 1)))
  have r3 : hi ≤ H (K.curve (t 3)) := (min_le_right _ _).trans (min_le_left _ _)
  have r5 : hi ≤ H (K.curve (t 5)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p,inj,hit⟩ := points_from_alternation K H z t ord mem
    (l0.trans_lt hz.1) (hz.2.trans_le r1) (l2.trans_lt hz.1) (hz.2.trans_le r3)
    (l4.trans_lt hz.1) (hz.2.trans_le r5)
  exact ⟨H,z,p,nz,inj,hit,fun v hv e => out ⟨v,hv,e⟩⟩
end Tame.ClassicalKnots
