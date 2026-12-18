module

public import ConeTest

@[expose] public section

/-! Interpolate prescribed errors on finitely many distinct level fibers.
Weights depend only on the observed pair of levels, so the seam identities
survive interpolation. The open norm ball preserves the strict error bound. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section

theorem pull_errors {K : Knot} {τ ν : ℝ} {W : ℕ → ℝ} (hs : ∀ n, W n < 1/2)
    (w : ℝ) (E : ℕ → Errors τ)
    (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n i x, ∀ r ∈ Icc 0 (lastStation K), ‖E n i x r‖ < ν) :
    let F : ℕ → Errors τ := fun n i x => E n i (retrim (hs n) w x)
    (∀ n i, Continuous (F n i).uncurry) ∧
    (∀ n i d u, F n i (topEdge d,u) = F n i (bottom d,u)) ∧
    (∀ n i x, ∀ r ∈ Icc 0 (lastStation K), ‖F n i x r‖ < ν) := by
  intro F
  refine ⟨fun n i => (ce n i).comp
    (((retrim_continuous (hs n) w).comp continuous_fst).prodMk continuous_snd),?_,
    fun n i x => be n i _⟩
  intro n i d u
  obtain ⟨u',a,b⟩ := retrim_seam (hs n) w d u
  unfold F
  rw [a,b,se]

theorem patch_errors {K : Knot} {τ w ν : ℝ} (hw : 0 < w) (hs : w < 1/2)
    {C : Bool → FrameBase τ → ℝ}
    (cc : ∀ i, Continuous (C i)) (sc : ∀ i d u, C i (topEdge d,u) = C i (bottom d,u))
    (hν : 0 < ν) (T : ℕ → PairLevel) (inj : Function.Injective T) (s : Finset ℕ)
    (E : ℕ → Errors τ)
    (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n i x, ∀ r ∈ Icc 0 (lastStation K), ‖E n i x r‖ < ν) :
    ∃ F : Errors τ, (∀ i, Continuous (F i).uncurry) ∧
      (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖F i x r‖ < ν) ∧
      ∀ n ∈ s, ∀ x, (∀ i, growth K hw hs x i * C i x = T n i) →
        ∀ i r, F i x r = E n i x r := by
  let L (x : FrameBase τ) : PairLevel := fun i => growth K hw hs x i * C i x
  have cl : Continuous L := continuous_pi fun i => (growth_continuous K hw hs i).mul (cc i)
  have sl (d u) : L (topEdge d,u) = L (bottom d,u) := by
    funext i
    unfold L
    rw [growth_seam,sc]
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ _ => 0,fun _ => continuous_const,fun _ _ _ => rfl,
      fun _ _ _ _ => by simpa using hν,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨F,cf,sf,bf,ef⟩ := ih
    have dis : Disjoint (T '' (s : Set ℕ)) {T a} := by
      apply disjoint_left.mpr
      rintro _ ⟨n,hn,rfl⟩ he
      exact ha (inj (mem_singleton_iff.mp he) ▸ hn)
    obtain ⟨g,g₀,g₁,lim⟩ := exists_continuous_zero_one_of_isClosed
      ((s.finite_toSet.image T).isClosed) isClosed_singleton dis
    let G : Errors τ := fun i x r => (1-g (L x)) • F i x r + g (L x) • E a i x r
    refine ⟨G,?_,?_,?_,?_⟩
    · intro i
      have c := (g.continuous.comp cl).comp (continuous_fst (Y := ℝ))
      exact ((continuous_const.sub c).smul (cf i)).add (c.smul (ce a i))
    · intro i d u
      funext r
      unfold G
      rw [sl,sf,se]
    · intro i x r hr
      apply mem_ball_zero_iff.mp
      exact convex_ball (0:Point) ν (mem_ball_zero_iff.mpr (bf i x r hr))
        (mem_ball_zero_iff.mpr (be a i x r hr))
        (sub_nonneg.mpr (lim (L x)).2) (lim (L x)).1 (sub_add_cancel _ _)
    · intro n hn x hx i r
      have lx : L x = T n := funext hx
      rcases Finset.mem_insert.mp hn with rfl | hn
      · have one : g (L x) = 1 := g₁ (mem_singleton_iff.mpr lx)
        simp [G,one]
      have zero : g (L x) = 0 := g₀ ⟨n,hn,lx.symm⟩
      simp [G,zero,ef n hn x hx i r]

end
end Tame.Ray.Box
