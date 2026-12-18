module

public import StrongAnchor

@[expose] public section

/-!
# Uniform containment for every record in a prescribed section

The short-arc estimate is uniform over all lines and all records.
The unique listed plane of each marked record supplies the two-hit
plane membership and the activity bound.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {D : ConeTest K} {P I : Set Space}

theorem labelFrames_common {v : FourPoints} :
    v ∈ labelFrames (P,I,I) ↔ ∀ j, v j ∈ I := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  exact fun h => ⟨h 0,h 1,h 2,h 3⟩

theorem Marked.all_on (h : Marked D) (hp : P ∈ Support.planes K)
    (z : D.S) (on : (D.base z).val ∈ InPlane P) :
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧ SparseSix K (timesOf D.hw D.hs z.val) P := by
  obtain ⟨f,_,_,att,sp,_⟩ := h.reg.lab
  let x : ↥(Prod.fst '' D.S) := ⟨z.val.1,mem_image_of_mem _ z.property⟩
  have fe : f x = P :=
    attached_eq_of_grid (h.reg.good _ z.property) (h.one _ z.property) (att x) hp on
  rw [← fe]
  exact sp z

theorem Series.strong_arcs {T : ℕ → PairLevel} {R : ℕ → ConeTest K} (series : Series T R)
    (hp : P ∈ Support.planes K) (si : SectionInterval K P I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, (∀ i, T n i < ε) → ∀ z : (R n).S,
      ((R n).base z).val ∈ labelFrames (P,I,I) →
        WithinIntervals K (R n).w z.val.1 I I ∧
        (∀ i, K.curve (timesOf (R n).hw (R n).hs z.val i) ∈ P) ∧
        SparseSix K (timesOf (R n).hw (R n).hs z.val) P := by
  obtain ⟨t,ht,_,eq,_⟩ := (show SectionInterval K P I from si)
  obtain ⟨a,ha,arc⟩ := short_arcs hp (show K.curve t ∈ range K.curve ∩ P from ⟨mem_range_self _,ht⟩)
  rw [← eq] at arc
  refine ⟨a/2,half_pos ha,?_⟩
  intro n low z frame
  have mem := labelFrames_common.mp frame
  refine ⟨?_,(series.marked n).all_on hp z (fun i => si.on_plane (mem i))⟩
  intro i
  let D := R n
  let x := z.val.1
  have tiny : growth K D.hw D.hs x i < a := by
    have e := z.property.1 i
    rw [series.levels n] at e
    change growth K D.hw D.hs x i * D.C i x = T n i at e
    have bc : 3/4 ≤ D.C i x := ((series.marked n).bc i x).1
    by_contra! ge
    nlinarith only [ha,ge,e,low i,bc]
  have bound : gap D.w x i ∈ Icc (0:ℝ) 1 := by
    have g := gap_mem D.hs x i
    exact ⟨D.hw.le.trans g.1,g.2.trans (sub_le_self _ D.hw.le)⟩
  have left : K.curve (start x i) ∈ I := by cases i; exact mem 0; exact mem 2
  have right : K.curve (start x i + gap D.w x i) ∈ I := by cases i; exact mem 1; exact mem 3
  simpa only [ite_self] using
    arc (wz K D.hw D.hs x) _ (start_mem D.ht x i) _ bound left right tiny

end
end Tame.Ray.Box
