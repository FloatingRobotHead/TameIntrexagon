module

public import ConeChart

@[expose] public section

/-! Transfer the original and the perturbed equations to a box that
captures the chosen level. Equality of perturbations is needed only on
the level set. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section

theorem chart_retrim {K : Knot} {τ w v σ c p μ ρ δ lo H : ℝ}
    {κ : Time} {E E' : Errors τ} {C C' : Bool → FrameBase τ → ℝ} {l : PairLevel}
    {hw : 0 < w} {hs : w < 1/2} {hv : 0 < v} {ht' : v < 1/2} {ht : 0 < τ}
    {hc : 0 < c} {he : 0 < δ} {ce : ∀ i, Continuous (E i).uncurry}
    {ce' : ∀ i, Continuous (E' i).uncurry} {cc : ∀ i, Continuous (C i)}
    {cc' : ∀ i, Continuous (C' i)}
    (cap : Captures K τ lo H w) (hl : l ∈ levelsIn lo H)
    (bc : ∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap v x i = gap w y i) → ∀ i, C i x = C' i y)
    (ee : ∀ (x y : FrameBase τ), x.1 = y.1 → (∀ i, gap v x i = gap w y i) →
      (∀ i, growth K hv ht' x i * C i x = l i) → ∀ i r, E i x r = E' i y r) :
    Nonempty (Chart (K := K)
      ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
      ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩) := by
  let D : ConeTest K := ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
  let R : ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩
  let f (z : TestPoint τ) := (retrim hs v z.1,z.2)
  have cf : Continuous f :=
    ((retrim_continuous hs v).comp continuous_fst).prodMk continuous_snd
  have preserve (x : FrameBase τ) (h : ∀ i, growth K hv ht' x i * C i x = l i) :
      (∀ i, gap v x i ∈ Icc w (1-w)) ∧
      (∀ i, C' i (retrim hs v x) = C i x) ∧
      (∀ i r, E' i (retrim hs v x) r = E i x r) := by
    have mem (i) : gap v x i ∈ Icc w (1-w) := by
      apply cap hv ht' x i _ (bc i x)
      rw [h i]
      exact hl i
    have g (i) := (retrim_gap hs mem i).symm
    exact ⟨mem,fun i => (compat x (retrim hs v x) rfl g i).symm,fun i r => (ee x (retrim hs v x) rfl g h i r).symm⟩
  have orig (z : TestPoint τ) (hz : z ∈ D.S) :
      f z ∈ R.S ∧ vertices K w (f z).1 = vertices K v z.1 := by
    obtain ⟨mem,sc,se⟩ := preserve z.1 hz.1
    exact raw_retrim hw hs hz mem sc se
  change Nonempty (Chart D R)
  refine ⟨f,cf,fun z hz => (orig z hz).1,fun z hz => (orig z hz).2,?_⟩
  intro F ε z hz
  obtain ⟨levels,gaps,apart,hr,hS,red,blue,pr,ps⟩ := hz
  obtain ⟨mem,sc,se⟩ := preserve z.1 levels
  have off (i) : offset hw hs (retrim hs v z.1) i = offset hv ht' z.1 i :=
    Subtype.ext (retrim_gap hs mem i)
  have same (i r) : R.moved F ε i (f z).1 r = D.moved F ε i z.1 r := by
    simp only [moved,R,D,f,pair]
    rw [off,off,se,retrim_vertices K hs mem]
    rfl
  refine ⟨?_,gaps,apart,hr,hS,(same false _).trans red,(same true _).trans blue,pr,ps⟩
  intro i
  exact (congrArg₂ (· * ·) (retrim_growth K hw hs hv ht' mem i) (sc i)).trans (levels i)

end
end Tame.Ray.Box.ConeTest
