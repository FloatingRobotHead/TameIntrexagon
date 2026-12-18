module

public import ConeRetrim
public import FiniteErrors
public import JointData

@[expose] public section

/-! Realize a finite set of specified level tests in one box. The common
field agrees with the prescribed field on each selected level fibre, so
both the raw and physically displaced solutions transfer. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

set_option maxHeartbeats 1200000 in
theorem patch_charts {K : Knot} {τ σ c p μ ρ δ ν H : ℝ} {κ : Time}
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ) (hν : 0 < ν)
    (T : ℕ → PairLevel) (inj : Function.Injective T) (lo W : ℕ → ℝ)
    (hw : ∀ n, 0 < W n) (hs : ∀ n, W n < 1/2)
    (cap : ∀ n, Captures K τ (lo n) H (W n))
    (hl : ∀ n, T n ∈ levelsIn (lo n) H)
    (C : ℕ → Bool → FrameBase τ → ℝ) (cc : ∀ n i, Continuous (C n i))
    (sc : ∀ n i d u, C n i (topEdge d,u) = C n i (bottom d,u))
    (bc : ∀ n i x, C n i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    (E : ℕ → Errors τ) (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n i x, ∀ t ∈ Icc 0 (lastStation K), ‖E n i x t‖ < ν) :
    let R := fun n => (⟨τ,W n,ρ,σ,c,δ,p,μ,κ,hw n,hs n,ht,hc,he,E n,ce n,C n,cc n,T n⟩ : ConeTest K)
    ∀ s : Finset ℕ, ∃ (k : ℕ) (r : ℕ → ℕ) (F : Errors τ) (cf : ∀ i, Continuous (F i).uncurry),
      (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) ∧
      (∀ i x, ∀ t ∈ Icc 0 (lastStation K), ‖F i x t‖ < ν) ∧
      let D : ConeTest K := ⟨τ,W k,ρ,σ,c,δ,p,μ,κ,hw k,hs k,ht,hc,he,F,cf,C k,cc k,fun _ => H⟩
      r 0 = 0 ∧ (∀ n ∈ s, r n = n) ∧ (∀ n, T (r n) ∈ levelsIn (lo k) H) ∧
      (∀ n, Nonempty (ConeTest.Chart (D.atLevel (T (r n))) (R (r n)))) ∧
      (∀ n, (R (r n)).B ⊆ (D.atLevel (T (r n))).B) := by
  intro R s
  let t := insert 0 s
  have zero : 0 ∈ t := Finset.mem_insert_self _ _
  obtain ⟨k,_,least⟩ := t.exists_min_image lo ⟨0,zero⟩
  let r (n : ℕ) := if n ∈ s then n else 0
  have mem (n) : r n ∈ t := by
    unfold r
    split
    · exact Finset.mem_insert_of_mem ‹n ∈ s›
    · exact zero
  have bounds (n) : T (r n) ∈ levelsIn (lo k) H :=
    fun i => ⟨(least _ (mem n)).trans (hl (r n) i).1,(hl (r n) i).2⟩
  let A : ℕ → Errors τ := fun n i x => E n i (retrim (hs n) (W k) x)
  obtain ⟨ca,sa,ba⟩ := pull_errors hs (W k) E ce se be
  obtain ⟨F,cf,sf,bf,patch⟩ :=
    patch_errors (hw k) (hs k) (cc k) (sc k) hν T inj t A ca sa ba
  have matchE (n) (x y : FrameBase τ) (base : x.1 = y.1)
      (g : ∀ i, gap (W k) x i = gap (W (r n)) y i)
      (h : ∀ i, growth K (hw k) (hs k) x i * C k i x = T (r n) i) (i a) :
      F i x a = E (r n) i y a := by
    have eq : retrim (hs (r n)) (W k) x = y :=
      (retrim_congr (hs (r n)) base g).trans (retrim_self (hs (r n)) y)
    rw [patch (r n) (mem n) x h]
    unfold A
    rw [eq]
  refine ⟨k,r,F,cf,sf,bf,?_⟩
  intro D
  refine ⟨by simp [r],fun n hn => if_pos hn,bounds,?_,?_⟩
  · intro n
    exact ConeTest.chart_retrim (cap (r n)) (hl (r n)) (bc k) (compat k (r n)) (matchE n)
  intro n
  rintro v ⟨x,⟨z,hz,rfl⟩,rfl⟩
  have fits (i) : gap (W (r n)) z.1 i ∈ Icc (W k) (1-W k) := by
    apply cap k (hw (r n)) (hs (r n)) z.1 i _ (bc (r n) i z.1)
    exact (hz.1 i).symm ▸ bounds n i
  let y := retrim (hs k) (W (r n)) z.1
  have gy : ∀ i, gap (W k) y i = gap (W (r n)) z.1 i := retrim_gap (hs k) fits
  have cy := compat k (r n) y z.1 rfl gy
  have level (i) : growth K (hw k) (hs k) y i * C k i y = T (r n) i :=
    (congrArg₂ (· * ·) (retrim_growth K (hw k) (hs k) (hw (r n)) (hs (r n)) fits i)
      (cy i)).trans (hz.1 i)
  have e := matchE n y z.1 rfl gy level
  obtain ⟨hit,eq⟩ := raw_retrim (hw k) (hs k) hz fits cy e
  exact ⟨y,⟨(y,z.2),hit,rfl⟩,eq⟩

end
end Tame.Ray.Box
