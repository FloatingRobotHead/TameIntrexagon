module

public import Tame.LineList
public import Tame.Continuum
public import Tame.ActiveImage

@[expose] public section

/-!
# Active contacts with a moving line

At any given time a knot can be locally straight on at most one line.
The times of local straightness form an open set. Among those times the
condition that the moving line differs from the local straight line is
also open. Exhausting this latter open set by closed sets gives a
countable closed cover of the active incidence locus, including for a
knot with arbitrarily many straight pieces.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot)

theorem local_line_unique {t : ℝ} {l m : LineParam}
    (hl : t ∈ interior (K.curve ⁻¹' through K l))
    (hm : t ∈ interior (K.curve ⁻¹' through K m)) :
    through K l = through K m := by
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hl) (mem_interior_iff_mem_nhds.mp hm))
  obtain ⟨s,ts,hs⟩ := exists_between (lt_min hb (lt_add_of_pos_right t zero_lt_one))
  have ne := knot_distinct K ts (lt_min_iff.mp hs).2
  have ht := sub (show t ∈ Ioo a b from ⟨ha,hb⟩)
  have hy := sub (show s ∈ Ioo a b from ⟨ha.trans ts,(lt_min_iff.mp hs).1⟩)
  exact (chord_line (A := K.curve l.1) (V := l.2) ht.1 hy.1 ne).symm.trans
    (chord_line (A := K.curve m.1) (V := m.2) ht.2 hy.2 ne)

theorem active_moving_line {X : Type*} [PseudoMetricSpace X] (L : X → LineParam)
    (t : X → ℝ) (ct : Continuous t)
    (cl : Continuous (fun x => lineCode (through K (L x))))
    (inc : IsClosed {x | K.curve (t x) ∈ through K (L x)}) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧
      ∀ x, K.curve (t x) ∈ K.activeImage (through K (L x)) ↔ ∃ n, x ∈ F n := by
  let A (l : LineParam) := t ⁻¹' interior (K.curve ⁻¹' through K l)
  let B (l : LineParam) := {x | lineCode (through K (L x)) ≠ lineCode (through K l)}
  have oa (l) : IsOpen (A l) := isOpen_interior.preimage ct
  have ob (l) : IsOpen (B l) := (isClosed_eq cl continuous_const).isOpen_compl
  have oc := isOpen_iUnion fun l => (oa l).inter (ob l)
  obtain ⟨C,cC,sub,eq,_⟩ := oc.exists_iUnion_isClosed
  refine ⟨fun n => {x | K.curve (t x) ∈ through K (L x)} ∩ ((⋃ l, A l)ᶜ ∪ C n),
    fun n => inc.inter ((isOpen_iUnion oa).isClosed_compl.union (cC n)), ?_⟩
  intro x
  have closed : IsClosed (through K (L x)) := axisLine_closed _ _
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
  constructor
  · rintro ⟨hx,bad⟩
    by_cases h : x ∈ ⋃ l, A l
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      have diff : x ∈ B l := by
        intro e
        have same : through K (L x) = through K l :=
          lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
            (axisLine_closed _ _) (axisLine_nonempty _ _) e
        apply bad
        rw [same]
        exact hl
      have hh : x ∈ ⋃ n, C n := by rw [eq]; exact mem_iUnion.mpr ⟨l,hl,diff⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hh
      exact ⟨n,hx,Or.inr hn⟩
    exact ⟨0,hx,Or.inl h⟩
  · rintro ⟨n,hx,hn⟩
    refine ⟨hx,fun h => ?_⟩
    rcases hn with absent|present
    · exact absent (mem_iUnion.mpr ⟨L x,h⟩)
    obtain ⟨l,hl,ne⟩ := mem_iUnion.mp (sub n present)
    exact ne (congrArg lineCode (local_line_unique K h hl))

theorem active_line_pieces {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (j : Fin 4) :
    ∃ F : ℕ → Set (FrameBase τ), (∀ n, IsClosed (F n)) ∧
      ∀ x, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)) ↔ ∃ n, x ∈ F n := by
  obtain ⟨t,ct,et⟩ : ∃ t : FrameBase τ → ℝ, Continuous t ∧
      ∀ x, K.curve (t x) = vertices K w x j := by
    fin_cases j
    · exact ⟨_,start_continuous false,fun _ => rfl⟩
    · exact ⟨_,(start_continuous false).add (gap_continuous w false),fun _ => rfl⟩
    · exact ⟨_,start_continuous true,fun _ => rfl⟩
    · exact ⟨_,(start_continuous true).add (gap_continuous w true),fun _ => rfl⟩
  simp_rw [← et]
  apply active_moving_line K (wz K hw hs) t ct
  · simp_rw [wz_line]
    exact lineCode_continuous (K.continuous.comp (start_continuous true))
      (chord_continuous K w) (chord_ne K hw hs)
  simp_rw [wz_line, (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous (K.continuous.comp (start_continuous true))
    (chord_continuous K w) (chord_ne K hw hs) (K.continuous.comp ct)) continuous_const

end
end Tame.Ray.Box
