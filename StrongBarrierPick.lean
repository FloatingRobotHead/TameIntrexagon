module

public import StrongBarrierDef
public import ConeTags

@[expose] public section

/-!
# A marked slice with no vanishing displacement on its protected set

The cutoffs are fixed before choosing displacement amplitudes. On
a neighborhood of each original record, exactly one field is used.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

/-- Separate one fiber from its complement by a cutoff that is constant
on a neighborhood of each part. -/
private theorem barrier_cutoff {X : Set StageFrame} (cx : IsCompact X) {ι : Type*}
    (tag : X → ι) (lc : IsLocallyConstant tag) (a : ι) :
    ∃ f : C(StageFrame, ℝ), (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x : X, tag x = a → ∀ᶠ y in 𝓝 x.val, f y = 1) ∧
      (∀ x : X, tag x ≠ a → ∀ᶠ y in 𝓝 x.val, f y = 0) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let A := {x : X | tag x = a}
  have c : IsClopen A := lc.isClopen_fiber a
  have ca := (c.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb := (c.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have disj : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U, ou, su, du⟩ := normal_exists_closure_subset ca cb.isOpen_compl
    (fun _ h k => disjoint_left.mp disj h k)
  obtain ⟨V, ov, sv, dv⟩ := normal_exists_closure_subset cb
    (isClosed_closure (s := U)).isOpen_compl (fun _ h k => du k h)
  obtain ⟨f, fv, fu, fr⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := V)) (isClosed_closure (s := U))
    (disjoint_left.mpr fun _ h k => dv h k)
  refine ⟨f, fr, ?_, ?_⟩
  · intro x hx
    filter_upwards [ou.mem_nhds (su (mem_image_of_mem _ (show x ∈ A from hx)))]
      with y hy using fu (subset_closure hy)
  · intro x hx
    filter_upwards [ov.mem_nhds (sv (mem_image_of_mem _ (show x ∈ Aᶜ from hx)))]
      with y hy using fv (subset_closure hy)

variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

def BarrierLimits (L : Time → PairLevel) (t : Time) (Z : Set FourPoints) : Prop :=
  ∀ {G : ℕ → FrameField D.τ} {δ : ℕ → ℝ} (_small : Tendsto δ atTop (𝓝 0))
    (_cg : ∀ j i, Continuous (G j i))
    (_agree : ∀ j i u d a r, G j i ((u,topEdge d,a),r) = G j i ((u,bottom d,a),r))
    (_bound : ∀ j i y, ∀ r ∈ Icc 0 (lastStation K), ‖G j i (y,r)‖ ≤ δ j)
    (Q : StageFrame → ℝ) (_cq : Continuous Q)
    (_neg : ∀ v, Q (0,v) < 0) (_pos : ∀ v, 0 < Q (1,v))
    (_lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t,v) : StageFrame), Q y = y.1.val - t.val ∧
        ∀ j i x r, vertices K D.w x = y.2 → G j i ((y.1,x),r) = 0),
    ∃ (b : Time) (x : (D.vary f (L b)).S) (φ : ℕ → ℕ) (u : ℕ → Time)
        (z : ℕ → TestPoint D.τ), StrictMono φ ∧ Tendsto u atTop (𝓝 b) ∧
        Tendsto z atTop (𝓝 x.val) ∧ (b,vertices K D.w x.val.1) ∉ ({t} ×ˢ Z : Set StageFrame) ∧ ∀ j,
          z j ∈ (D.vary f (L (u j))).shifted (observed (G (φ j)) (u j) (z j).1) 1 ∧
          Q (u j,vertices K D.w (z j).1) = 0

set_option maxHeartbeats 1000000 in
theorem barrier_pick {L : Time → PairLevel} {t₀ : Time} {Z : Set FourPoints}
    (resp : D.BarrierLimits f L t₀ Z) (cz : IsCompact Z) {ι : Type*}
    (tag : ↥(D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)) → ι) (lc : IsLocallyConstant tag) (cl : Continuous L)
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → ℕ → FrameField D.τ) (cf : ∀ a j i, Continuous (F a j i))
    (seam : ∀ a j i u d b r, F a j i ((u,topEdge d,b),r) = F a j i ((u,bottom d,b),r))
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (bound : ∀ a j i y, ∀ r ∈ Icc 0 (lastStation K), ‖F a j i (y,r)‖ ≤ δ j)
    (a₀ : ι) (fixed : ∀ x, x.val ∈ ({t₀} ×ˢ Z : Set StageFrame) → tag x = a₀)
    (time : t a₀ = t₀) (empty : ∀ j, F a₀ j = 0) :
    ∃ (a : ι) (x : (D.vary f (L (t a))).S),
      tag ⟨(t a,vertices K D.w x.val.1), Or.inl ((D.vary f (L (t a))).base x).property⟩ = a ∧
      (t a,vertices K D.w x.val.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) ∧
      ∃ (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ), StrictMono φ ∧ Tendsto z atTop (𝓝 x.val) ∧
        ∀ j, z j ∈ (D.vary f (L (t a))).shifted (observed (F a (φ j)) (t a) (z j).1) 1 := by
  classical
  let X := D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)
  have compact : IsCompact X := (D.sweep_compact f cl).union (isCompact_singleton.prod cz)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp compact
  letI : Fintype (range tag) := lc.range_finite.fintype
  obtain ⟨_,Q,_,cQ,neg,pos,agree⟩ := glue_tags compact tag lc t ht
    (fun _ _ _ => 0) (fun _ _ => continuous_const)
  choose g hg h₁ h₀ using barrier_cutoff compact tag lc
  let project (y : Time × FrameBase D.τ) : StageFrame := (y.1,vertices K D.w y.2)
  have cp : Continuous project := continuous_fst.prodMk
    ((vertices_continuous K D.w).comp continuous_snd)
  let G (j : ℕ) : FrameField D.τ := fun i y =>
    ∑ a : range tag, g a.val (project y.1) • F a.val j i y
  have cG (j i) : Continuous (G j i) :=
    continuous_finsetSum _ fun a _ =>
      ((g a.val).continuous.comp (cp.comp continuous_fst)).smul (cf _ _ _)
  have sy (j i u d b r) : G j i ((u,topEdge d,b),r) = G j i ((u,bottom d,b),r) := by
    simp only [G,project,vertices_seam,seam]
  have size (j i y) (r) (hr : r ∈ Icc 0 (lastStation K)) :
      ‖G j i (y,r)‖ ≤ (Fintype.card (range tag) : ℝ) * δ j := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _a : range tag, δ j := by
        apply Finset.sum_le_sum
        intro a _
        have hg' := hg a.val (project y)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg'.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hg'.2).trans (bound _ _ _ _ _ hr)
      _ = _ := by simp
  have decay : Tendsto (fun j => (Fintype.card (range tag) : ℝ) * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul (Fintype.card (range tag) : ℝ)
  have lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t₀,v) : StageFrame), Q y = y.1.val - t₀.val ∧
        ∀ j i x r, vertices K D.w x = y.2 → G j i ((y.1,x),r) = 0 := by
    intro v hv
    let q : X := ⟨(t₀,v),Or.inr ⟨rfl,hv⟩⟩
    have eq := fixed q ⟨rfl,hv⟩
    have vanish : ∀ᶠ y in 𝓝 q.val, ∀ c : range tag, c.val ≠ a₀ → g c.val y = 0 := by
      rw [eventually_all]
      intro c
      by_cases h : c.val = a₀
      · exact Eventually.of_forall fun _ he => (he h).elim
      exact (h₀ _ q (fun e => h (e.symm.trans eq))).mono fun _ hy _ => hy
    filter_upwards [agree q,vanish] with y hy gy
    refine ⟨by rw [hy.1,eq,time],?_⟩
    intro j i x r hx
    have ey : project (y.1,x) = y := Prod.ext rfl hx
    apply Finset.sum_eq_zero
    intro c _
    by_cases e : c.val = a₀
    · simp only [e,empty,Pi.zero_apply,smul_zero]
    rw [ey,gy c e,zero_smul]
  obtain ⟨b,x,φ,u,z,mono,tu,tz,out,hz⟩ := resp decay cG sy size Q cQ neg pos lock
  let q : X := ⟨project (b,x.val.1),Or.inl ((D.vary f (L b)).base x).property⟩
  let a : range tag := ⟨tag q,mem_range_self q⟩
  have tq : Tendsto (fun j => project (u j,(z j).1)) atTop (𝓝 q.val) :=
    (cp.tendsto _).comp (tu.prodMk_nhds tz.fst_nhds)
  have weights : ∀ᶠ y in 𝓝 q.val, ∀ c : range tag, g c.val y = if c = a then 1 else 0 := by
    rw [eventually_all]
    intro c
    by_cases h : c = a
    · subst c
      simp only [if_true]
      exact h₁ _ q rfl
    simp only [if_neg h]
    exact h₀ _ q (fun e => h (Subtype.ext e.symm))
  have locked : ∀ᶠ j in atTop, u j = t (tag q) ∧
      z j ∈ (D.vary f (L (t (tag q)))).shifted
        (observed (F (tag q) (φ j)) (t (tag q)) (z j).1) 1 := by
    filter_upwards [tq.eventually (agree q),tq.eventually weights] with j hj hw
    have eq : u j = t (tag q) := Subtype.ext (sub_eq_zero.mp (hj.1.symm.trans (hz j).2))
    have obs : observed (G (φ j)) (u j) (z j).1 =
        observed (F (tag q) (φ j)) (u j) (z j).1 := by
      funext i y
      simp only [observed,G,hw,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      rfl
    exact ⟨eq,by rw [← eq,← obs]; exact (hz j).1⟩
  have hb : b = t (tag q) := tendsto_nhds_unique tu
    (tendsto_const_nhds.congr' (locked.mono fun _ h => h.1.symm))
  generalize ha : tag q = label at hb locked
  subst b
  obtain ⟨N,hN⟩ := eventually_atTop.mp locked
  exact ⟨label,x,ha,out,φ ∘ (fun j => j+N),fun j => z (j+N),
    mono.comp (fun _ _ lt => Nat.add_lt_add_right lt N),tz.comp (tendsto_add_atTop_nat N),
    fun j => (hN _ (Nat.le_add_left _ _)).2⟩

end
end Tame.Ray.Box.ConeTest
