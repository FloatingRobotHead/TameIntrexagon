module

public import StrongBarrierCore

@[expose] public section
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}
set_option maxHeartbeats 800000 in
theorem AdjustedMoves.barrier_response {D : ConeTest K} {f : Schedule D.τ}
    {L : Time → PairLevel} {t : Time} {Z : Set FourPoints}
    (resp : D.AdjustedMoves f L) (bar : Barrier D f L t Z) (cl : Continuous L)
    {G : ℕ → FrameField D.τ} {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (cg : ∀ j i, Continuous (G j i))
    (agree : ∀ j i u d a r, G j i ((u,topEdge d,a),r) = G j i ((u,bottom d,a),r))
    (bound : ∀ j i y, ∀ r ∈ Icc 0 (lastStation K), ‖G j i (y,r)‖ ≤ δ j)
    (Q : StageFrame → ℝ) (cq : Continuous Q)
    (neg : ∀ v, Q (0,v) < 0) (pos : ∀ v, 0 < Q (1,v))
    (lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t,v) : StageFrame), Q y = y.1.val - t.val ∧
        ∀ j i x r, vertices K D.w x = y.2 → G j i ((y.1,x),r) = 0) :
    ∃ (b : Time) (x : (D.vary f (L b)).S) (φ : ℕ → ℕ) (u : ℕ → Time)
        (z : ℕ → TestPoint D.τ), StrictMono φ ∧ Tendsto u atTop (𝓝 b) ∧
        Tendsto z atTop (𝓝 x.val) ∧ (b,vertices K D.w x.val.1) ∉ ({t} ×ˢ Z : Set StageFrame) ∧ ∀ j,
          z j ∈ (D.vary f (L (u j))).shifted (observed (G (φ j)) (u j) (z j).1) 1 ∧
          Q (u j,vertices K D.w (z j).1) = 0 := by
  obtain ⟨g,bd,on,frozen⟩ := bar.cutoff Q G lock
  obtain ⟨F,cf,nb,out,miss⟩ := bar.remove
  let π (y : Time × FrameBase D.τ) : StageFrame := (y.1,vertices K D.w y.2)
  have cp : Continuous π := continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd)
  let H (j : ℕ) : FrameField D.τ := fun i y =>
    G j i y + g (π y.1) • F i ((π y.1).2,y.2)
  have ch (j i) : Continuous (H j i) :=
    (cg j i).add ((g.continuous.comp (cp.comp continuous_fst)).smul
      ((cf i).comp ((cp.snd.comp continuous_fst).prodMk continuous_snd)))
  have seam (j i u d a r) : H j i ((u,topEdge d,a),r) = H j i ((u,bottom d,a),r) := by
    simp only [H,π,vertices_seam,agree]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small.eventually_lt_const (half_pos D.he))
  let k (j : ℕ) := j + N
  have mk : StrictMono k := fun _ _ lt => Nat.add_lt_add_right lt N
  have size (j i y r) (hr : r ∈ Icc 0 (lastStation K)) : ‖H (k j) i (y,r)‖ ≤ D.η := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bd _).1]
    exact (add_le_add ((bound (k j) _ _ _ hr).trans (hN _ (Nat.le_add_left _ _)).le)
      ((mul_le_of_le_one_left (norm_nonneg _) (bd _).2).trans (nb _ _ _ hr))).trans_eq (add_halves _)
  choose u z hit using fun j => resp (H (k j)) (ch _) (seam _) (size j) Q cq neg pos
  have van (j i r) : g (π (u j,(z j).1)) • F i (vertices K D.w (z j).1,r) = 0 := by
    by_cases zero : g (π (u j,(z j).1)) = 0
    · rw [zero,zero_smul]
    by_cases outside : vertices K D.w (z j).1 ∉ Z
    · rw [out _ _ outside,smul_zero]
    have inside := not_not.mp outside
    obtain ⟨e,locked⟩ := frozen (u j) (z j).1 zero (hit j).2
    have full : g (π (u j,(z j).1)) = 1 := by rw [e]; exact on _ inside
    exfalso
    apply miss (z j) _ inside
    rw [← e]
    apply replaceField (hit j).1
    intro l s
    simp only [observed,H,locked,full,zero_add,one_smul,π]
    rfl
  have original (j) : z j ∈ (D.vary f (L (u j))).shifted
      (observed (G (k j)) (u j) (z j).1) 1 := by
    apply replaceField (hit j).1
    intro i r
    exact add_eq_left.mpr (van j i r)
  obtain ⟨b,x,φ,m,cu,cz⟩ := D.adjusted_compactness f cl (G := G ∘ k)
    (small.comp mk.tendsto_atTop) (fun j => bound _) (u := u) (z := z) original
  refine ⟨b,x,k ∘ φ,u ∘ φ,z ∘ φ,mk.comp m,cu,cz,?_,fun j => ⟨original _,(hit _).2⟩⟩
  rintro ⟨(e : b = t),hx⟩
  subst b
  have tx := (cp.tendsto _).comp (cu.prodMk_nhds cz.fst_nhds)
  have hf (i r) : F i (vertices K D.w x.val.1,r) = 0 := by
    have lim := ((g.continuous.tendsto _).comp tx).smul
      (((cf i).tendsto _).comp (tx.snd_nhds.prodMk_nhds (tendsto_const_nhds (x := r))))
    have eq : g (π (t,x.val.1)) • F i (vertices K D.w x.val.1,r) = 0 :=
      tendsto_nhds_unique lim (tendsto_const_nhds.congr (fun j => (van (φ j) i r).symm))
    rwa [show g (π (t,x.val.1)) = 1 from on _ hx,one_smul] at eq
  apply miss x.val _ hx
  have base : x.val ∈ (D.vary f (L t)).shifted (fun _ _ => 0) 1 := by
    simpa only [shifted,moved,smul_zero,sub_zero,S,RawTest] using x.property
  exact replaceField base (fun i r => (hf i r).symm)

end
end Tame.Ray.Box.ConeTest
