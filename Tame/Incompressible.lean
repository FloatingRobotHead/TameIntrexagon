module

public import Tame.Annulus

@[expose] public section

/-!
# The local knot-topological input

A small enough metric neighborhood of any embedded circle detects nonzero
winding. This needs no tubular coordinates. On a grid approximating a
putative contraction, choose a nearby parameter at every vertex. Short
increments modulo one sum to zero around each face, an impossibility.
-/
namespace Tame.Ray
open Set Metric Annulus
open scoped OnePoint
noncomputable section
variable (K : Knot)

/-- Loops sufficiently near the knot that bound in the complement can
be contracted inside any prescribed neighborhood of the knot. -/
def LocalIncompressible : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (B : Sq → OnePoint Space) (u : Time → Space), Continuous B → Continuous u →
      (∀ s, B (0,s) = B (1,s)) → (∀ p, B p ∉ OnePoint.some '' range K.curve) →
      (∀ t, B (t,0) = ↑(u t)) → (∀ t, u t ∈ Tube K δ) → (∀ t, B (t,1) = ∞) →
      ∃ C : Sq → Space, Continuous C ∧ (∀ s, C (0,s) = C (1,s)) ∧
        (∀ p, C p ∈ Tube K ε) ∧ (∀ t, C (t,0) = u t) ∧ (∀ t, C (t,1) = C (0,1))

private def inc (x : ℝ) := x - ↑⌊x + 1/2⌋

private theorem inc_small {x : ℝ} (hx : |x| < 1/2) : inc x = x := by
  rw [inc,show ⌊x + 1/2⌋ = 0 from Int.floor_eq_zero_iff.mpr
    (by constructor <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2])]
  simp

private theorem inc_add (x : ℝ) (n : ℤ) : inc (x + n) = inc x := by
  unfold inc
  rw [add_right_comm x,Int.floor_add_intCast,Int.cast_add]
  ring

private theorem local_bound :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist (K.curve x) (K.curve y) < 6*ε →
      |inc (y-x)| < 1/4 := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (1/4 : ℝ) (3/4)
  let f (p : ℝ × ℝ) := dist (K.curve p.1) (K.curve (p.1+p.2))
  have hf : Continuous f := (K.continuous.comp continuous_fst).dist
    (K.continuous.comp (continuous_fst.add continuous_snd))
  have cp : IsCompact P := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,minimal⟩ := cp.exists_isMinOn
    ⟨(0,1/2),by norm_num [P]⟩ hf.continuousOn
  have pos : 0 < f p := dist_pos.mpr (knot_distinct K
    (by linarith [show 1/4 ≤ p.2 from hp.2.1] : p.1 < p.1+p.2)
    (by linarith [show p.2 ≤ 3/4 from hp.2.2]))
  refine ⟨f p/6,by linarith,?_⟩
  intro x y close
  let r := Int.fract (y-x)
  have h0 : 0 ≤ r := Int.fract_nonneg _
  have h1 : r < 1 := Int.fract_lt_one _
  have e : inc (y-x) = inc r := by
    exact (congrArg inc (Int.fract_add_floor (y-x))).symm.trans (inc_add _ _)
  rw [e]
  by_contra! big
  have a : 1/4 ≤ r := by
    by_contra! bad
    rw [inc_small (x := r) (by rw [abs_of_nonneg h0]; linarith),abs_of_nonneg h0] at big
    linarith
  have b : r ≤ 3/4 := by
    by_contra! bad
    have eq := inc_add (r-1) 1
    rw [Int.cast_one,sub_add_cancel,inc_small (x := r-1) (abs_lt.mpr ⟨by linarith,by linarith⟩)] at eq
    rw [eq, abs_of_neg (by linarith : r-1 < 0)] at big
    linarith
  have low : f p ≤ f (Int.fract x,r) := minimal
    (show (Int.fract x,r) ∈ P from ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,a,b⟩)
  have eq : K.curve (Int.fract x + r) = K.curve y := by
    rw [show Int.fract x + r = y - ↑(⌊x⌋ + ⌊y-x⌋) by
      rw [Int.cast_add]; unfold r; linarith [Int.fract_add_floor x,Int.fract_add_floor (y-x)]]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := y) (⌊x⌋ + ⌊y-x⌋)
  change f p ≤ dist (K.curve (Int.fract x)) (K.curve (Int.fract x+r)) at low
  rw [eq,knot_fract] at low
  linarith

private theorem curl {a b c d : ℝ}
    (h₁ : |inc (b-a)| < 1/4) (h₂ : |inc (d-b)| < 1/4)
    (h₃ : |inc (c-a)| < 1/4) (h₄ : |inc (d-c)| < 1/4) :
    inc (d-c) - inc (b-a) = inc (d-b) - inc (c-a) := by
  let n := ⌊d-c + 1/2⌋ - ⌊b-a + 1/2⌋ - ⌊d-b + 1/2⌋ + ⌊c-a + 1/2⌋
  have e : inc (d-c) - inc (b-a) - (inc (d-b) - inc (c-a)) = -(n : ℝ) := by
    simp only [inc,n,Int.cast_add,Int.cast_sub]
    ring
  rw [abs_lt] at h₁ h₂ h₃ h₄
  have l : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have r : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  rw [show n = 0 by omega,Int.cast_zero,neg_zero] at e
  exact sub_eq_zero.mp e

set_option maxHeartbeats 500000 in
private theorem detector {ε : ℝ} (pos : 0 < ε)
    (bound : ∀ x y, dist (K.curve x) (K.curve y) < 6*ε → |inc (y-x)| < 1/4)
    {a : Time → ℝ} {D : Sq → Space} {n : ℤ} (ca : Continuous a)
    (ea : a 1 = a 0 + n) (cD : Continuous D) (seam : ∀ s, D (0,s) = D (1,s))
    (near : ∀ p, D p ∈ Tube K ε) (bot : ∀ x, D (x,0) = K.curve (a x))
    (top : ∀ x, D (x,1) = D (0,1)) : n = 0 := by
  have approx (z : Space) : ∃ r, z ∈ Tube K ε → dist z (K.curve r) < 2*ε := by
    by_cases h : z ∈ Tube K ε
    · obtain ⟨_,⟨x,rfl⟩,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun u => False.elim (h u)⟩
  choose f hf using approx
  let u (p : Sq) := if p.2 = 0 then a p.1 else f (D p)
  have close (p : Sq) : dist (D p) (K.curve (u p)) < 2*ε := by
    rcases p with ⟨x,y⟩
    by_cases e : y = 0
    · subst y
      simp [u,bot,pos]
    · simpa only [u,if_neg e] using hf _ (near (x,y))
  let O (p : Sq) := {q : Sq | dist (D q) (D p) < ε} ∩
    {q : Sq | dist (a q.1) (a p.1) < 1/4}
  have opened (p) : IsOpen (O p) :=
    (isOpen_lt (cD.dist continuous_const) continuous_const).inter
      (isOpen_lt ((ca.comp continuous_fst).dist continuous_const) continuous_const)
  have full : univ ⊆ ⋃ p, O p := fun p _ => mem_iUnion.mpr
    ⟨p,by simp [O,pos]⟩
  obtain ⟨t,h0,mono,⟨N,endN⟩,fine⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self opened full
  have h1 := endN N le_rfl
  let v (i j : ℕ) := (t i,t j)
  let H (i j : ℕ) := inc (u (v (i+1) j) - u (v i j))
  let V (i j : ℕ) := inc (u (v i (j+1)) - u (v i j))
  have cell (i j) :
      H i (j+1) - H i j = V (i+1) j - V i j ∧ |a (t (i+1)) - a (t i)| < 1/2 := by
    have hi := mono (Nat.le_succ i)
    have hj := mono (Nat.le_succ j)
    obtain ⟨p,hp⟩ := fine i j
    have ll : v i j ∈ O p := hp ⟨left_mem_Icc.mpr hi,left_mem_Icc.mpr hj⟩
    have lr : v (i+1) j ∈ O p := hp ⟨right_mem_Icc.mpr hi,left_mem_Icc.mpr hj⟩
    have ul : v i (j+1) ∈ O p := hp ⟨left_mem_Icc.mpr hi,right_mem_Icc.mpr hj⟩
    have ur : v (i+1) (j+1) ∈ O p := hp ⟨right_mem_Icc.mpr hi,right_mem_Icc.mpr hj⟩
    have small {x y} (hx : x ∈ O p) (hy : y ∈ O p) : |inc (u y - u x)| < 1/4 := by
      apply bound
      have ax := dist_triangle_left (K.curve (u x)) (D p) (D x)
      have ay := dist_triangle_left (K.curve (u y)) (D p) (D y)
      have xy := dist_triangle_right (K.curve (u x)) (K.curve (u y)) (D p)
      linarith [close x,close y,show dist (D x) (D p) < ε from hx.1,
        show dist (D y) (D p) < ε from hy.1]
    refine ⟨curl (small ll lr) (small lr ur) (small ll ul) (small ul ur),?_⟩
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (a (t (i+1))) (a (t i)) (a p.1),
      show dist (a (t i)) (a p.1) < 1/4 from ll.2,show dist (a (t (i+1))) (a p.1) < 1/4 from lr.2]
  have shift (y : Time) : u (1,y) = u (0,y) + ↑(if y = 0 then n else 0) := by
    by_cases e : y = 0 <;> simp [u,e,ea,seam]
  have side (j) : V N j = V 0 j := by
    simp only [V,v,h0,h1,shift]
    rw [add_sub_add_comm,← Int.cast_sub,inc_add]
  have botH (i) : H i 0 = a (t (i+1)) - a (t i) := by
    simpa [H,v,h0,u] using inc_small (cell i 0).2
  have topH (i) : H i N = 0 := by simp [H,v,h1,u,top,inc_small (x := 0) (by norm_num)]
  have line (j) : (∑ i ∈ Finset.range N, H i (j+1)) = ∑ i ∈ Finset.range N, H i j := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    simp_rw [fun i => (cell i j).1]
    rw [Finset.sum_range_sub (fun i => V i j),side,sub_self]
  have eq (j) : (∑ i ∈ Finset.range N, H i j) = ∑ i ∈ Finset.range N, H i 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (line j).trans ih
  have fin := eq N
  simp_rw [topH,botH] at fin
  rw [Finset.sum_const_zero,Finset.sum_range_sub (fun i => a (t i)),h1,h0,ea] at fin
  exact_mod_cast (show (n : ℝ) = 0 by linarith)

/-- Geometric reduction. No choice of a continuous nearest point map or
of a framing is needed once the local incompressibility statement holds. -/
theorem essential_of_incompressible (h : LocalIncompressible K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ TubularEssential K ρ := by
  obtain ⟨ε,pe,bound⟩ := local_bound K
  obtain ⟨δ,pd,contract⟩ := h ε pe
  let ρ := min (min ε δ) (1/20)
  have pos : 0 < ρ := lt_min (lt_min pe pd) (by norm_num)
  have sub (p : Space) (hp : p ∈ Tube K ρ) : p ∈ Tube K ε ∧ p ∈ Tube K δ := by
    obtain ⟨x,hx,hxp⟩ := hp
    have a : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have b : ρ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨⟨x,hx,by linarith⟩,⟨x,hx,by linarith⟩⟩
  refine ⟨ρ,pos,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro a n A B ca ea cA cB sA sB near away start link stop
  obtain ⟨C,cC,sC,inC,join,last⟩ := contract B (fun x => A (x,1)) cB
    (cA.comp (continuous_id.prodMk continuous_const)) sB away link
    (fun x => (sub _ (near (x,1))).2) stop
  let q := projIcc (0 : ℝ) 1 zero_le_one
  have q0 : q 0 = 0 := projIcc_of_mem _ (0 : Time).property
  have q1 : q 1 = 1 := projIcc_of_mem _ (1 : Time).property
  let D (p : Sq) := if 2*p.2.val ≤ 1 then A (p.1,q (2*p.2.val)) else C (p.1,q (2*p.2.val-1))
  have cD : Continuous D := by
    have c : Continuous (fun p : Sq => 2*p.2.val) := continuous_const.mul continuous_snd.subtype_val
    apply Continuous.if_le
      (cA.comp (continuous_fst.prodMk (continuous_projIcc.comp c)))
      (cC.comp (continuous_fst.prodMk (continuous_projIcc.comp (c.sub continuous_const))))
      c continuous_const
    intro p e
    change 2*p.2.val = 1 at e
    simp [e,join]
  apply detector K pe bound ca ea cD
  · intro s
    simp only [D,sA,sC]
  · intro p
    unfold D
    split
    · exact (sub _ (near _)).1
    · exact inC _
  · intro x
    simp [D,q0,start]
  · intro x
    norm_num [D,q1,last]

/-- Uniform opposite counted hits, conditional only on local incompressibility. -/
theorem opposite_hits_of_incompressible (h : LocalIncompressible K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧
    ∃ τ σ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧
      ∀ R : Base τ → ℝ → Space, Continuous R.uncurry →
      (∀ d, R (topEdge d) = R (bottom d)) →
      (∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ) →
      ∃ (z : Base τ) (a b : Time) (r s : ℝ), Gaps z a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R z r = travel K (z,a) ∧ R z s = travel K (z,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s := by
  obtain ⟨ρ,hp,hs,he⟩ := essential_of_incompressible K h
  exact ⟨ρ,hp,hs,opposite_hits K hp hs he⟩

end
end Tame.Ray
