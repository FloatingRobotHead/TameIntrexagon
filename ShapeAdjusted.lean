module

public import ShapeCross

@[expose] public section

/-!
# Path responses for arbitrary uniformly small fields

The displacement may depend on the full frame, provided the two
representatives at the seam agree. No fixed direction or rate of
decay is required. This permits independent amplitude choices for
the reflection and the final station displacement.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev FrameField (τ : ℝ) := Bool → (Time × FrameBase τ) × ℝ → Space

def observed {τ : ℝ} (G : FrameField τ) (u : Time) (x : FrameBase τ) : Field :=
  fun i y => G i ((u,x),y.2)

def AdjustedMoves (f : Schedule D.τ) (L : Time → PairLevel) : Prop :=
  ∀ G : FrameField D.τ, (∀ i, Continuous (G i)) →
    (∀ i u d a r, G i ((u,topEdge d,a),r) = G i ((u,bottom d,a),r)) →
    (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖G i (x,r)‖ ≤ D.η) →
    ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ (u : Time) (z : TestPoint D.τ),
      z ∈ (D.vary f (L u)).shifted (observed G u z.1) 1 ∧ Q (u,vertices K D.w z.1) = 0

theorem adjusted_moves_of_test {η₀ : ℝ} (spare : D.η + 2*D.η ≤ η₀)
    (f : Schedule D.τ) (L : Time → PairLevel) (cl : Continuous L)
    (choose : ∀ R : Bool → Time × FrameBase D.τ → ℝ → Space,
      (∀ i, Continuous (R i).uncurry) →
      (∀ i s d u, R i (s,topEdge d,u) = R i (s,bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.2.1 t) ≤ η₀) →
      ∀ F : Time × FrameBase D.τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ (u : Time) (p : FrameBase D.τ) (a b : Time) (r s : ℝ),
        F (u,p) = 0 ∧ (∀ i, growth K D.hw D.hs p i * D.C i p = L u i) ∧
        (∀ i, gap D.w p i ∈ Ioo D.w (1-D.w)) ∧
        Gaps p.1 a b D.σ ∧ D.σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false (u,p) r = travel K (p.1,a) ∧ R true (u,p) s = travel K (p.1,b) ∧
        D.ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        D.ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s) : D.AdjustedMoves f L := by
  intro G cg agree small Q cq neg posQ
  let T (u : Time) := D.vary f (L u)
  let R (i : Bool) (x : Time × FrameBase D.τ) (r : ℝ) :=
    (T x.1).moved (observed G x.1 x.2) 1 i x.2 r
  have cr (i : Bool) : Continuous (R i).uncurry := by
    have hh := (D.vary_cont f cl i).sub ((cg i).const_smul (1:ℝ))
    convert hh using 1
    funext z
    rfl
  have seam (i : Bool) (u : Time) (d : Icc D.τ (1-D.τ)) (b : Bool → Time) :
      R i (u,topEdge d,b) = R i (u,bottom d,b) := by
    funext r
    simp only [R,T,moved,vary,observed,agree]
    rw [pair_periodic K D.hw D.hs _ _ _ _ D.c D.η (f.seam (L u))]
  have bound (i : Bool) (x : Time × FrameBase D.τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (R i x r) (secant K x.2.1 r) ≤ η₀ := by
    let q := f.q (L x.1)
    let y := pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L x.1)) i x.2 r
    have baseClose : dist y (secant K x.2.1 r) ≤ 2*D.η := by
      unfold y pair secant
      exact close D.he _ _ _ _ _ _ _ _ _ _ _
    apply (dist_triangle _ y _).trans
    refine (add_le_add ?_ baseClose).trans spare
    change dist (y - (1:ℝ) • G i (x,r)) y ≤ D.η
    rw [dist_comm, dist_eq_norm, sub_sub_cancel,one_smul]
    exact small i x r hr
  obtain ⟨u,x,a,b,r,s,zero,eq,_,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
    choose R cr seam bound (fun x => Q (x.1,vertices K D.w x.2))
      (cq.comp (continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd)))
      (fun _ _ _ => by simp only [vertices_seam]) (fun _ => neg _) (fun _ => posQ _)
  exact ⟨u,(x,a,b,r,s),⟨eq,gaps,apart,hr,hs',red,blue,pr,ps⟩,zero⟩

end
end Tame.Ray.Box.ConeTest
