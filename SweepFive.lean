module

public import Tame.KnotRay
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Keeping the order of five separated points under a limit

All parameters are normalized by the same integer for a given record.
Only distinctness of the five limiting images is needed to make every
limiting inequality strict, including the one across the seam.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

namespace FiveTurns

def cycle (K : Knot) (v : Fin 5 → Space) : Prop :=
  ∃ t : Fin 5 → ℝ, StrictMono t ∧ t 4 < t 0 + 1 ∧ ∀ i, K.curve (t i) = v i

def listing (b : Bool) (A W P V G : Space) : Fin 5 → Space :=
  if b then ![A,V,W,G,P] else ![P,G,W,V,A]

def pick (b : Bool) : Fin 5 → Fin 6 :=
  if b then ![0,1,2,4,5] else ![5,4,3,1,0]

variable {K : Knot}

theorem from_six {b : Bool} {u : Fin 6 → ℝ} {A W P V G : Space}
    (order : if b then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1)
    (ha : K.curve (u 0) = A) (hv : K.curve (u 1) = V)
    (hw : K.curve (u (if b then 2 else 3)) = W)
    (hg : K.curve (u 4) = G) (hp : K.curve (u 5) = P) :
    cycle K (listing b A W P V G) := by
  refine ⟨u ∘ pick b,?_,?_,?_⟩
  · cases b
    · have h : StrictAnti (pick false) := by
        apply Fin.strictAnti_iff_succ_lt.mpr
        intro i
        fin_cases i <;> decide
      exact (show StrictAnti u ∧ _ from order).1.comp h
    have h : StrictMono (pick true) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> decide
    exact (show StrictMono u ∧ _ from order).1.comp h
  · cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at order <;> exact order.2
  intro i
  cases b <;> fin_cases i <;> first | exact ha | exact hv | exact hw | exact hg | exact hp

private theorem normalize {v : Fin 5 → Space} (h : cycle K v) :
    ∃ t ∈ Icc (0 : Fin 5 → ℝ) (fun _ => 2), StrictMono t ∧ t 4 < t 0 + 1 ∧
      ∀ i, K.curve (t i) = v i := by
  obtain ⟨t,o,w,e⟩ := h
  let u := fun i => t i - (⌊t 0⌋ : ℝ)
  have m : StrictMono u := fun _ _ ij => by unfold u; linarith only [o ij]
  have low : 0 ≤ u 0 := Int.fract_nonneg _
  have high : u 0 < 1 := Int.fract_lt_one _
  have len : u 4 < u 0 + 1 := by unfold u; linarith only [w]
  have top : u 4 ≤ 2 := by linarith only [high,len]
  refine ⟨u,⟨fun i => low.trans (m.monotone (Fin.zero_le i)),
    fun i => (m.monotone (show i ≤ 4 by omega)).trans top⟩,m,len,?_⟩
  intro i
  simpa only [u,mul_one] using (K.periodic.sub_int_mul_eq (x := t i) ⌊t 0⌋).trans (e i)

theorem closed_on_distinct {v : ℕ → Fin 5 → Space} {w : Fin 5 → Space}
    (a : ∀ n, cycle K (v n)) (cv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (inj : Function.Injective w) : cycle K w := by
  choose t ht ord len eq using fun n => normalize (a n)
  obtain ⟨u,_,φ,mono,conv⟩ := isCompact_Icc.tendsto_subseq (x := t) ht
  have c (i) : Tendsto (fun n => t (φ n) i) atTop (𝓝 (u i)) := tendsto_pi_nhds.mp conv i
  have hit (i) : K.curve (u i) = w i := by
    apply tendsto_nhds_unique ((K.continuous.tendsto _).comp (c i))
    exact ((cv i).comp mono.tendsto_atTop).congr' (Eventually.of_forall fun n => (eq (φ n) i).symm)
  refine ⟨u,?_,?_,hit⟩
  · intro i j lt
    have le := le_of_tendsto_of_tendsto' (c i) (c j) (fun n => (ord (φ n) lt).le)
    exact le.lt_of_ne (fun e => lt.ne (inj ((hit i).symm.trans ((congrArg K.curve e).trans (hit j)))))
  have le := le_of_tendsto_of_tendsto' (c 4) ((c 0).add_const 1) (fun n => (len (φ n)).le)
  apply le.lt_of_ne
  intro e
  have bad := inj ((hit 4).symm.trans ((congrArg K.curve e).trans ((K.periodic _).trans (hit 0))))
  exact (by decide : (4:Fin 5) ≠ 0) bad

theorem axis_injective (b : Bool) (A W : Space) (nz : W-A ≠ 0)
    {a v g : ℝ} (h : 1 < a ∧ a < v ∧ v < g) :
    Function.Injective (listing b A W (A+a • (W-A)) (A+v • (W-A)) (A+g • (W-A))) := by
  let f (s : ℝ) := A + s • (W-A)
  have fi : Function.Injective f := fun _ _ e => smul_left_injective ℝ nz (add_left_cancel e)
  let vals : Fin 5 → ℝ := ![0,1,a,v,g]
  have strict : StrictMono vals := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [vals,h.1,h.2.1,h.2.2]
  let idx : Fin 5 → Fin 5 := if b then ![0,3,1,4,2] else ![2,4,1,3,0]
  have inj : Function.Injective idx := by
    unfold Function.Injective
    cases b <;> simp only [idx,Bool.false_eq_true,↓reduceIte] <;> decide
  have e : listing b A W (A+a • (W-A)) (A+v • (W-A)) (A+g • (W-A)) = f ∘ vals ∘ idx := by
    funext i
    cases b <;> fin_cases i <;> simp [listing,idx,vals,f]
  rw [e]
  exact fi.comp (strict.injective.comp inj)

end FiveTurns
end
end Tame.Ray.Box
