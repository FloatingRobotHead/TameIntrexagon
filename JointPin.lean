module

public import JointData
public import ShapeReach

@[expose] public section

/-! Choose one plane and a connected set of its four-point frames that
meets a universal component at every marked level. The anchor plane is
identified in the original chart, independently of the finite family. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

private theorem Marked.anchor_planes {K : Knot} {D : ConeTest K} (h : Marked D) :
    ∃ L : Set (Set Space), L.Finite ∧ (∀ P ∈ L, P ∈ Support.planes K ∧ SpannedByArcs K P) ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P → P ∈ L := by
  obtain ⟨f,_,fin,att,sp,_⟩ := h.reg.lab
  let L := {P | P ∈ range f ∧ P ∈ Support.planes K ∧ SpannedByArcs K P}
  refine ⟨L,fin.subset (fun _ h => h.1),fun _ hp => hp.2,?_⟩
  rintro P p v ⟨_,⟨z,hz,rfl⟩,e⟩ hv
  have on : Carries K D.w z.1 P := by
    unfold Carries
    rw [e]
    exact hv
  let x : ↥(Prod.fst '' D.S) := ⟨z.1,mem_image_of_mem _ hz⟩
  have g := h.reg.good z hz
  have fe : f x = P := attached_eq_of_grid g (h.one z hz) (att x) p on
  refine ⟨⟨x,fe⟩,p,?_⟩
  obtain ⟨onZ,sparse⟩ := sp ⟨z,hz⟩
  rw [← fe]
  exact (att x).spanned g (h.reg.real z hz).fit onZ sparse

theorem Series.pin {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    (series : Series T R) (no : ¬ HasTrefoilHexagon K) (A : ∀ n, (R n).Planes) :
    ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
      ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧
        ∀ n, (B ∩ (R n).winners (A n)).Nonempty := by
  obtain ⟨L,fin,listed,anchor⟩ := (series.marked 0).anchor_planes
  let U := fun n => (R n).winners (A n)
  have closed : ∀ n, IsClosed (U n) := fun n =>
    (R n).winners_closed (series.marked n).reg (A n)
  suffices ∃ P ∈ L, ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧
      ∀ n, (B ∩ U n).Nonempty by
    obtain ⟨P,hp,b⟩ := this
    exact ⟨P,(listed P hp).1,(listed P hp).2,b⟩
  apply Continuation.finite_components fin (InSection K)
    (fun P h => section_compact (listed P h).1) U closed
  intro s
  obtain ⟨D,f,lo,H,r,zero,fix,hT,chart,sub,eqs,ctrl,sel,cross⟩ := series.charts s
  have reach : JointReach K D.w lo H (fun l => (D.vary f l).S) (T ∘ r) (U ∘ r) :=
    D.shape_reach f cross (fun n => R (r n)) (fun n => (series.marked (r n)).reg)
      (fun n => A (r n)) chart
  have subU : ∀ n, (U ∘ r) n ⊆ TestFrames K D.w (fun l => (D.vary f l).S) ((T ∘ r) n) :=
    fun n => ((R (r n)).winners_sub (A (r n))).trans (sub n)
  obtain ⟨P,p,V,sv,conn,start,hit⟩ := joint_finite_visit no reach subU eqs hT ctrl sel s
  simp only [Function.comp_apply,zero] at start
  refine ⟨P,?_,V,?_,conn,start,?_⟩
  · obtain ⟨v,hv,hu⟩ := start
    exact anchor P p v ((R 0).winners_sub (A 0) hu) (sv hv).2
  · intro y hy j
    obtain ⟨l,_,z,_,rfl⟩ := (sv hy).1
    exact ⟨vertices_mem K D.w z.1 j,(sv hy).2 j⟩
  · intro n hn
    simpa only [Function.comp_apply,fix n hn] using hit n hn

end
end Tame.Ray.Box
