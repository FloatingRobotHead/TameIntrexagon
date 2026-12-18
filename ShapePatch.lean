module

public import PatchCharts
public import ShapeBounds
public import ShapeBlend

@[expose] public section

/-! A common box for finitely many tests with different model shapes.
At each interpolated level the error is either zero or a contraction of a
single prescribed error with exactly the same shape. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

set_option maxHeartbeats 1200000 in
theorem shape_patch {K : Knot} {τ σ c ρ δ a H : ℝ}
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ)
    (tol : Shape → ℝ) (pos : ∀ q : Shape, q.Safe a → 0 < tol q)
    (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a)
    (T : ℕ → PairLevel) (inj : Function.Injective T) (lo W : ℕ → ℝ)
    (hw : ∀ n, 0 < W n) (hs : ∀ n, W n < 1/2)
    (cap : ∀ n, Captures K τ (lo n) H (W n))
    (hl : ∀ n, T n ∈ levelsIn (lo n) H)
    (C : ℕ → Bool → FrameBase τ → ℝ) (cc : ∀ n i, Continuous (C n i))
    (_sc : ∀ n i d u, C n i (topEdge d,u) = C n i (bottom d,u))
    (bc : ∀ n i x, C n i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    (E : ℕ → Errors τ) (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n, Budget K (E n) (tol (q n))) :
    let R := fun n => (⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,
      E n,ce n,C n,cc n,T n⟩ : ConeTest K)
    ∀ s : Finset ℕ, ∃ (k : ℕ) (r : ℕ → ℕ) (f : Schedule τ),
      (∀ l, (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l))) ∧
      let D : ConeTest K := ⟨τ,W k,ρ,σ,c,δ,0,0,0,hw k,hs k,ht,hc,he,
        0,fun _ => continuous_const,C k,cc k,fun _ => H⟩
      r 0 = 0 ∧ (∀ n ∈ s, r n = n) ∧ (∀ n, T (r n) ∈ levelsIn (lo k) H) ∧
      (∀ n, Nonempty (ConeTest.Chart (D.vary f (T (r n))) (R (r n)))) ∧
      (∀ n, (R (r n)).B ⊆ (D.vary f (T (r n))).B) := by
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
  have ca (n i) : Continuous (A n i).uncurry :=
    (ce n i).comp (((retrim_continuous (hs n) (W k)).comp continuous_fst).prodMk continuous_snd)
  have sa (n i d u) : A n i (topEdge d,u) = A n i (bottom d,u) := by
    obtain ⟨u',a,b⟩ := retrim_seam (hs n) (W k) d u
    unfold A
    rw [a,b,se]
  obtain ⟨f,patch,allowed⟩ := blend_shapes T inj t q safe A ca sa
  have budget (l) : (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l)) := by
    obtain ⟨good,alt⟩ := allowed l
    refine ⟨good,?_⟩
    intro i x u hu
    rcases alt with zeroE | ⟨n,qn,b,hb,scale⟩
    · rw [zeroE]
      simpa using pos _ good
    · rw [qn, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb.2) (be n i _ u hu)
  have matchE (n) (x y : FrameBase τ) (base : x.1 = y.1)
      (g : ∀ i, gap (W k) x i = gap (W (r n)) y i)
      (_h : ∀ i, growth K (hw k) (hs k) x i * C k i x = T (r n) i) (i a) :
      f.E (T (r n)) i x a = E (r n) i y a := by
    have eq : retrim (hs (r n)) (W k) x = y :=
      (retrim_congr (hs (r n)) base g).trans (retrim_self (hs (r n)) y)
    rw [(patch (r n) (mem n)).2]
    unfold A
    rw [eq]
  refine ⟨k,r,f,budget,?_⟩
  intro D
  let J (n : ℕ) : ConeTest K :=
    ⟨τ,W k,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw k,hs k,ht,hc,he,
      f.E (T n),f.ce (T n),C k,cc k,T n⟩
  have at_mark (n) : D.vary f (T (r n)) = J (r n) := by
    unfold ConeTest.vary D J
    rw [(patch (r n) (mem n)).1]
  refine ⟨by simp [r],fun n hn => if_pos hn,bounds,?_,?_⟩
  · intro n
    rw [at_mark]
    exact ConeTest.chart_retrim (cap (r n)) (hl (r n)) (bc k) (compat k (r n)) (matchE n)
  intro n
  rw [at_mark]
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
