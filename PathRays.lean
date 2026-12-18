module

public import Tame.Glue
public import ManyHits

@[expose] public section

/-! A third scalar is imposed on the path parameter. The rays
are chosen independently before imposing any of the three constraints. -/
namespace Tame.Ray.Box
open Set
noncomputable section

abbrev PathCube (τ : ℝ) := Base τ × (Option Bool → Time)
def dropTime {τ : ℝ} (z : PathCube τ) : FrameBase τ :=
  (z.1,fun i => z.2 (some i))
def pathTime {τ : ℝ} (z : PathCube τ) : Time := z.2 none

theorem path_rays (K : Knot) (h : ManyHits K (Option Bool)) :
    ∃ ρ τ σ η : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < η ∧
      ∀ lo hi : ℝ, 0 < lo → hi < 3/4 →
      ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      ∀ R : Bool → FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ η) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo hi) →
      ∀ F : Time × FrameBase τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ (u : Time) (p : FrameBase τ) (a b : Time) (r s : ℝ),
        F (u,p) = 0 ∧ (∀ i, growth K hd hs p i * C i p = L u i) ∧
        (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  obtain ⟨ρ,hp,hρ,τ,σ,ht,hτ,hσ,all⟩ := h
  obtain ⟨η,hη,combine⟩ := glue K ht hσ
  refine ⟨ρ,τ,σ,η,hp,hρ,ht,hτ,hσ,hη,?_⟩
  intro lo hi pos small
  obtain ⟨δ,hd,hs,signs⟩ := growth_faces K pos small
  refine ⟨δ,hd,hs,?_⟩
  intro R cR eR near C cC eC bounds L cL hl F cF eF negF posF
  have cp : Continuous (dropTime (τ := τ)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (some i)).comp continuous_snd)
  have ct : Continuous (pathTime (τ := τ)) := (continuous_apply none).comp continuous_snd
  let G : Option Bool → PathCube τ → ℝ
    | none => fun z => F (pathTime z,dropTime z)
    | some i => fun z => growth K hd hs (dropTime z) i * C i (dropTime z) - L (pathTime z) i
  have cg (i) : Continuous (G i) := by
    cases i with
    | none => exact cF.comp (ct.prodMk cp)
    | some i =>
      exact (((growth_continuous K hd hs i).mul (cC i)).comp cp).sub
        ((continuous_apply i).comp (cL.comp ct))
  have eg (i d u) : G i (topEdge d,u) = G i (bottom d,u) := by
    cases i with
    | none => exact eF (u none) d (fun j => u (some j))
    | some i => simp only [G,dropTime,pathTime,growth_seam,eC]
  have neg (i : Option Bool) (z : PathCube τ) (e : z.2 i = 0) : G i z < 0 := by
    cases i with
    | none =>
      change F (z.2 none,dropTime z) < 0
      rw [e]
      exact negF _
    | some i =>
      exact sub_neg.mpr (((signs ht (dropTime z) i _ (bounds i _)).1 e).trans_le (hl _ i).1)
  have upper (i : Option Bool) (z : PathCube τ) (e : z.2 i = 1) : 0 < G i z := by
    cases i with
    | none =>
      change 0 < F (z.2 none,dropTime z)
      rw [e]
      exact posF _
    | some i =>
      exact sub_pos.mpr ((hl (pathTime z) i).2.trans_lt
        ((signs ht (dropTime z) i _ (bounds i _)).2 e))
  obtain ⟨S,cS,eS,nS,pick⟩ := combine R cR eR near
  let T (z : PathCube τ) := S (dropTime z)
  have cT : Continuous T.uncurry := cS.comp ((cp.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨z,a,b,r,s,zeros,hg,rs,hr,hs',ha,hb,rest⟩ := all T cT
    (fun d u => eS d (fun i => u (some i))) (fun z => nS (dropTime z)) G cg eg neg upper
  obtain ⟨fa,fb⟩ := pick (dropTime z) a b r s hg hr hs' ha hb
  refine ⟨pathTime z,dropTime z,a,b,r,s,zeros none,fun i => sub_eq_zero.mp (zeros (some i)),
    ?_,hg,rs,hr,hs',fa,fb,rest⟩
  intro i
  have a0 : 0 < (z.2 (some i)).val := (z.2 (some i)).property.1.lt_of_ne (fun e =>
    (neg (some i) z (Subtype.ext e.symm)).ne (zeros (some i)))
  have a1 : (z.2 (some i)).val < 1 := (z.2 (some i)).property.2.lt_of_ne (fun e =>
    (upper (some i) z (Subtype.ext e)).ne (zeros (some i)).symm)
  have w : 0 < 1-2*δ := by linarith
  exact ⟨lt_add_of_pos_right _ (mul_pos w a0),
    by unfold gap dropTime; dsimp; linarith [mul_lt_mul_of_pos_left a1 w]⟩

end
end Tame.Ray.Box
