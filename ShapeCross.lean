module

public import ShapePair
public import PathFamily

@[expose] public section

/-!
# Crossing for a continuous path of model choices

The displacement field is bounded on all times, physical frames and
stations. A single displacement cutoff therefore works along the path,
including where the shape and the model errors both change.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem path_displacements (F : PathField) (cf : ∀ i, Continuous (F i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∀ i (x : Time × FrameBase D.τ), ∀ r ∈ Icc 0 (lastStation K),
      ‖ε • F i ((x.1,vertices K D.w x.2),r)‖ ≤ D.η := by
  let A := ((univ : Set Time) ×ˢ range (vertices K (τ := D.τ) D.w)) ×ˢ Icc 0 (lastStation K)
  have ca : IsCompact A := (isCompact_univ.prod (isCompact_range (vertices_continuous K D.w))).prod isCompact_Icc
  choose R pos bound using fun i => (ca.image (cf i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  have br (i : Bool) : R i ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨D.η / M, div_pos D.he hm, ?_⟩
  intro ε hε i x r hr
  have h : ‖F i ((x.1,vertices K D.w x.2),r)‖ ≤ M :=
    (bound i _ (mem_image_of_mem _ (show ((x.1,vertices K D.w x.2),r) ∈ A from
      ⟨⟨mem_univ _,mem_range_self _⟩,hr⟩))).trans (br i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  exact (mul_le_mul_of_nonneg_left h hε.1.le).trans ((lt_div_iff₀ hm).mp hε.2).le

theorem moves_of_test {η₀ : ℝ} (spare : D.η + 2*D.η ≤ η₀)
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
        D.ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s) : D.Moves f L := by
  intro G cg Q cq neg posQ
  obtain ⟨δ,hd,small⟩ := D.path_displacements G cg
  refine ⟨δ,hd,?_⟩
  intro e he
  let T (u : Time) := D.vary f (L u)
  let R (i : Bool) (x : Time × FrameBase D.τ) := (T x.1).moved (slice G x.1) e i x.2
  have cr (i : Bool) : Continuous (R i).uncurry := by
    have cv : Continuous (fun z : (Time × FrameBase D.τ) × ℝ => ((z.1.1,vertices K D.w z.1.2),z.2)) :=
      (continuous_fst.fst.prodMk ((vertices_continuous K D.w).comp continuous_fst.snd)).prodMk continuous_snd
    have hh := (D.vary_cont f cl i).sub (((cg i).comp cv).const_smul e)
    convert hh using 1
    funext z
    rfl
  have seam (i : Bool) (u : Time) (d : Icc D.τ (1-D.τ)) (b : Bool → Time) :
      R i (u,topEdge d,b) = R i (u,bottom d,b) :=
    (T u).moved_periodic (slice G u) e (f.seam (L u)) i d b
  have bound (i : Bool) (x : Time × FrameBase D.τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (R i x r) (secant K x.2.1 r) ≤ η₀ := by
    let q := f.q (L x.1)
    let y := pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L x.1)) i x.2 r
    have baseClose : dist y (secant K x.2.1 r) ≤ 2*D.η := by
      unfold y pair secant
      exact close D.he _ _ _ _ _ _ _ _ _ _ _
    apply (dist_triangle _ y _).trans
    refine (add_le_add ?_ baseClose).trans spare
    change dist (y - e • G i ((x.1,vertices K D.w x.2),r)) y ≤ D.η
    rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    exact small e he i x r hr
  obtain ⟨u,x,a,b,r,s,zero,eq,_,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
    choose R cr seam bound (fun x => Q (x.1,vertices K D.w x.2))
      (cq.comp (continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd)))
      (fun _ _ _ => by simp only [vertices_seam]) (fun _ => neg _) (fun _ => posQ _)
  exact ⟨u,(x,a,b,r,s),⟨eq,gaps,apart,hr,hs',red,blue,pr,ps⟩,zero⟩

end
end Tame.Ray.Box.ConeTest
