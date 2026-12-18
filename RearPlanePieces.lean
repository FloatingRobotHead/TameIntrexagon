module

public import RearDefs
public import AuxAmbientSlices

@[expose] public section

/-!
# Restricting the active-frame exclusions to noncollinear frames

A positive rational lower bound on one vertex's distance from WZ gives a
closed condition. Intersect every cut with that condition. All the resulting
cuts meet the rear-line requirement, regardless of straight subarcs.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem rear_inter (hw : 0 < w) (hs : w < 1/2) {A B : Set (FrameBase τ)}
    (cut : Cuttable A) (hc : IsClosed B) (good : ∀ x ∈ B, GoodRear K hw hs x) :
    RearCuttable K hw hs (A ∩ B) := by
  obtain ⟨F,small,thin⟩ := cut
  refine ⟨fun i => F i ∩ B,fun i => ⟨(small i).1.inter_right hc,?_,
    fun x hx => good x hx.2⟩,?_⟩
  · exact fun T sub => (small i).2 T (sub.trans inter_subset_left)
  intro T sub avoid
  apply thin T (sub.trans inter_subset_left)
  exact fun i x hx h => avoid i x hx ⟨h,(sub hx).2⟩

theorem rear_noncollinear_cover (hw : 0 < w) (hs : w < 1/2)
    (C : Set (Set (FrameBase τ))) (cc : C.Countable)
    (small : ∀ S ∈ C, IsCompact S ∧ Cuttable S) :
    ∃ D : Set (Set (FrameBase τ)), D.Countable ∧
      (∀ S ∈ D, IsCompact S ∧ RearCuttable K hw hs S) ∧
      ∀ x : FrameBase τ, (¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) →
        x ∈ ⋃₀ C → x ∈ ⋃₀ D := by
  let d (j : Fin 4) (x : FrameBase τ) :=
    lineCode (through K (wz K hw hs x)) (vertices K w x j)
  have cont (j) : Continuous (d j) := by
    unfold d
    simp_rw [wz_line]
    exact lineCode_eval_continuous (K.continuous.comp (start_continuous true))
      (chord_continuous K w) (chord_ne K hw hs) ((continuous_apply j).comp (vertices_continuous K w))
  have inc (x : FrameBase τ) (j) :
      vertices K w x j ∈ through K (wz K hw hs x) ↔ d j x = 0 :=
    (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)
  let R := {r : ℚ // 0 < r}
  let B (j) (r : R) := {x | (r.val : ℝ) ≤ d j x}
  have cl (j r) : IsClosed (B j r) := isClosed_le continuous_const (cont j)
  have good (j r) (x) (hx : x ∈ B j r) : GoodRear K hw hs x := by
    intro on
    have pos : 0 < (r.val : ℝ) := Rat.cast_pos.mpr r.property
    exact ((lt_of_lt_of_le pos hx).ne' ((inc x j).mp (on j))).elim
  letI : Countable C := cc.to_subtype
  let D (p : C × Fin 4 × R) := p.1.val ∩ B p.2.1 p.2.2
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    have sm := small _ p.1.property
    exact ⟨sm.1.inter_right (cl _ _),rear_inter K hw hs sm.2 (cl _ _) (good _ _)⟩
  intro x off h
  obtain ⟨j,hj⟩ := not_forall.mp off
  have pos : 0 < d j x := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm (mt (inc x j).mpr hj))
  obtain ⟨r,hr,rd⟩ := exists_rat_btwn pos
  obtain ⟨S,hS,hx⟩ := mem_sUnion.mp h
  let p : C × Fin 4 × R := (⟨S,hS⟩,j,⟨r,Rat.cast_pos.mp hr⟩)
  exact mem_sUnion.mpr ⟨D p,mem_range_self p,hx,rd.le⟩

theorem rear_plane_pieces (hw : 0 < w) (hs : w < 1/2) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ S ∈ C, IsCompact S ∧ RearCuttable K hw hs S) ∧
      ∀ x : FrameBase τ, (¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) →
        ∀ P ∈ Support.planes K, ∀ j : Fin 4,
          (∀ k, k ≠ j → vertices K w x k ∈ K.activeImage P) → x ∈ ⋃₀ C := by
  obtain ⟨C,cc,sm,cover⟩ := plane_pieces (τ := τ) K hs
  obtain ⟨D,dc,dsm,go⟩ := rear_noncollinear_cover K hw hs C cc sm
  exact ⟨D,dc,dsm,fun x off P hp j a => go x off (cover x P (Or.inl hp) j a)⟩

theorem rear_sparse_pieces (hw : 0 < w) (hs : w < 1/2)
    (L : Set (Set Space)) (count : L.Countable) (closed : ∀ P ∈ L, IsClosed P) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ S ∈ C, IsCompact S ∧ RearCuttable K hw hs S) ∧
      ∀ T : Set (FrameBase τ), (∀ x ∈ T, ¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) →
        (∀ x ∈ T, x ∉ ⋃₀ C) → SparseClocks K w L T := by
  obtain ⟨C,cc,sm,cover⟩ := sparse_pieces (τ := τ) K hs L count closed
  obtain ⟨D,dc,dsm,go⟩ := rear_noncollinear_cover K hw hs C cc sm
  exact ⟨D,dc,dsm,fun T off avoid => cover T fun x hx h => avoid x hx (go x (off x hx) h)⟩

end
end Tame.Ray.Box
