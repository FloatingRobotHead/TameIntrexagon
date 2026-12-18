module

public import ConePath
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-! Extend finite choices of a time and a field from locally constant labels.
The prescribed formulas hold on ambient neighborhoods, so they apply to
nearby displaced records as well. -/

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

/-- Separate one fiber from its complement by a cutoff that is constant
on a neighborhood of each part. -/
private theorem tag_cutoff {X : Set StageFrame} (cx : IsCompact X) {ι : Type*}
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

/-- Glue fields by inserting one label at a time. The same cutoff blends
the selected times in the open unit interval. -/
theorem glue_tags {X : Set StageFrame} (cx : IsCompact X) {ι : Type*} (tag : X → ι)
    (lc : IsLocallyConstant tag) (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → Field) (cf : ∀ a i, Continuous (F a i)) :
    ∃ (G : PathField) (Q : StageFrame → ℝ), (∀ i, Continuous (G i)) ∧ Continuous Q ∧
      (∀ v, Q (0,v) < 0) ∧ (∀ v, 0 < Q (1,v)) ∧
      ∀ x : X, ∀ᶠ y in 𝓝 x.val, Q y = y.1.val - (t (tag x)).val ∧
        ∀ i r, G i (y,r) = F (tag x) i (y.2,r) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  have patch (s : Set ι) (hs : s.Finite) :
      ∃ (G : PathField) (R : StageFrame → ℝ), (∀ i, Continuous (G i)) ∧ Continuous R ∧
        (∀ y, R y ∈ Ioo (0:ℝ) 1) ∧ ∀ x : X, tag x ∈ s →
          ∀ᶠ y in 𝓝 x.val, R y = (t (tag x)).val ∧
            ∀ i r, G i (y,r) = F (tag x) i (y.2,r) := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      exact ⟨fun _ _ => 0, fun _ => 1/2, fun _ => continuous_const, continuous_const,
        fun _ => by norm_num, fun _ h => h.elim⟩
    | @insert a s ha _ ih =>
      obtain ⟨G, R, cG, cR, hR, near⟩ := ih
      obtain ⟨f, hf, h1, h0⟩ := tag_cutoff cx tag lc a
      let H : PathField := fun i z =>
        f z.1 • F a i (z.1.2,z.2) + (1 - f z.1) • G i z
      let T (y : StageFrame) := f y * (t a).val + (1 - f y) * R y
      refine ⟨H, T, ?_, ?_, ?_, ?_⟩
      · intro i
        have c := f.continuous.comp (continuous_fst (Y := ℝ))
        exact (c.smul ((cf a i).comp (continuous_fst.snd.prodMk continuous_snd))).add
          ((continuous_const.sub c).smul (cG i))
      · exact (f.continuous.mul continuous_const).add
          ((continuous_const.sub f.continuous).mul cR)
      · intro y
        exact convex_Ioo (𝕜 := ℝ) 0 1 (ht a) (hR y) (hf y).1
          (sub_nonneg.mpr (hf y).2) (by ring)
      · intro x hx
        rcases hx with eq | hx
        · filter_upwards [h1 x eq] with y hy
          simp [T, H, hy, eq]
        · filter_upwards [h0 x (fun e => ha (e ▸ hx)), near x hx] with y hy hw
          simp [T, H, hy, hw.1, hw.2]
  obtain ⟨G, R, cG, cR, hR, near⟩ := patch (range tag) lc.range_finite
  refine ⟨G, fun y => y.1.val - R y, cG,
    (continuous_subtype_val.comp continuous_fst).sub cR, ?_, ?_, ?_⟩
  · intro v
    exact sub_neg.mpr (hR (0,v)).1
  · intro v
    exact sub_pos.mpr (hR (1,v)).2
  · intro x
    filter_upwards [near x (mem_range_self x)] with y hy
    exact ⟨congrArg (fun q => y.1.val - q) hy.1, hy.2⟩

end
end Tame.Ray.Box.ConeTest
