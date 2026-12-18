module

public import Tame.BoxGaps
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-!
# The gap coordinate as a function of the four spatial vertices

The growth of a directed gap is independent of the chosen lift of its
starting parameter. The quotient by equality of the four vertices thus
retains a continuous scalar even at the seam of the annulus.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def vertices (w : ℝ) (x : FrameBase τ) : Fin 4 → Space :=
  ![first K x.1, K.curve (x.1.1.val + gap w x false), second K x.1,
    K.curve (x.1.1.val + x.1.2.val + gap w x true)]

theorem vertices_continuous (w : ℝ) : Continuous (vertices K (τ := τ) w) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact K.continuous.comp (start_continuous false)
  · exact K.continuous.comp ((start_continuous false).add (gap_continuous w false))
  · exact K.continuous.comp (start_continuous true)
  · exact K.continuous.comp ((start_continuous true).add (gap_continuous w true))

theorem vertices_seam (w : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    vertices K w (topEdge d,u) = vertices K w (bottom d,u) := by
  have base (i : Bool) :
      K.curve (start (topEdge d,u) i) = K.curve (start (bottom d,u) i) := by
    rw [start_seam,K.periodic]
  have tip (i : Bool) :
      K.curve (start (topEdge d,u) i + gap w (topEdge d,u) i) =
      K.curve (start (bottom d,u) i + gap w (bottom d,u) i) := by
    rw [start_seam,add_right_comm _ (1 : ℝ),K.periodic]
    rfl
  funext i
  fin_cases i
  · exact base false
  · exact tip false
  · exact base true
  · exact tip true

private theorem increase_congr {a b h j : ℝ} (l : LineParam)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hj : j ∈ Ioo (0 : ℝ) 1)
    (base : K.curve a = K.curve b) (tip : K.curve (a+h) = K.curve (b+j)) :
    increase K l a h = increase K l b j := by
  have e : Int.fract a = Int.fract b :=
    K.embedded ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩
      ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩
      ((knot_fract K a).trans (base.trans (knot_fract K b).symm))
  have shift (u : ℝ) : K.curve (Int.fract u + h) = K.curve (u+h) := by
    rw [Int.fract, sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u+h) ⌊u⌋
  have same : K.curve (b+h) = K.curve (b+j) :=
    (shift b).symm.trans (by rw [← e,shift a,tip])
  have hjh : h = j := by
    rcases lt_trichotomy h j with lt|eq|gt
    · exact (knot_distinct K (add_lt_add_right lt b)
        (by linarith [hh.1,hj.2]) same).elim
    · exact eq
    exact (knot_distinct K (add_lt_add_right gt b)
      (by linarith [hj.1,hh.2]) same.symm).elim
  subst j
  have per : Function.Periodic (fun t => increase K l t h) 1 := by
    intro t
    dsimp only [increase]
    rw [add_right_comm t (1 : ℝ),line_add_one,line_add_one,add_sub_add_right_eq_sub]
  have norm (t : ℝ) : increase K l (Int.fract t) h = increase K l t h := by
    simpa only [Int.fract,mul_one] using per.sub_int_mul_eq (x := t) ⌊t⌋
  rw [← norm a,← norm b,e]

theorem growth_eq_of_vertices (hw : 0 < w) (hs : w < 1/2) {x y : FrameBase τ}
    (eq : vertices K w x = vertices K w y) (i : Bool) :
    growth K hw hs x i = growth K hw hs y i := by
  have base (j : Bool) : K.curve (start x j) = K.curve (start y j) := by
    cases j
    · exact congrFun eq 0
    · exact congrFun eq 2
  have tip (j : Bool) :
      K.curve (start x j + gap w x j) = K.curve (start y j + gap w y j) := by
    cases j
    · exact congrFun eq 1
    · exact congrFun eq 3
  have line : through K (wz K hw hs x) = through K (wz K hw hs y) := by
    rw [wz_line,wz_line,chord,chord,tip true,base true]
  have mem (u : FrameBase τ) : gap w u i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hw.trans_le (gap_mem hs u i).1,
      lt_of_le_of_lt (gap_mem hs u i).2 (by linarith)⟩
  have same := increase_congr K (wz K hw hs x) (mem x) (mem y) (base i) (tip i)
  unfold increase at same
  unfold growth increase
  rw [same,line]

theorem growth_on_vertices (_ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) :
    ∃ g : C(range (vertices K (τ := τ) w), ℝ), ∀ x : FrameBase τ,
      g ⟨vertices K w x, x, rfl⟩ = growth K hw hs x false := by
  let π : C(FrameBase τ,range (vertices K (τ := τ) w)) :=
    ⟨Set.rangeFactorization (vertices K w),(vertices_continuous K w).subtype_mk _⟩
  let f : C(FrameBase τ,ℝ) := ⟨fun x => growth K hw hs x false,
    growth_continuous K hw hs false⟩
  have fact : Function.FactorsThrough f π := by
    intro x y h
    exact growth_eq_of_vertices K hw hs (x := x) (y := y) (congrArg Subtype.val h) false
  have quot : IsQuotientMap π := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) π.continuous
  exact ⟨quot.lift f fact,fun x => DFunLike.congr_fun (quot.lift_comp f fact) x⟩

end
end Tame.Ray.Box
