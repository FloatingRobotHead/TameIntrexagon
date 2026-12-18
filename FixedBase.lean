module

public import BasePlane
public import ClosedFamily
public import CompactPlanes
public import PlaneFour

@[expose] public section

/-! Projection to bases retains the plane even if the hits cannot
be chosen continuously along the bases. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def timesOf (hw : 0 < w) (hs : w < 1/2) (z : TestPoint τ) :=
  orderedTimes hw hs z.1 z.2.1 z.2.2.1

theorem timesOf_cont (hw : 0 < w) (hs : w < 1/2) :
    Continuous (timesOf (τ := τ) hw hs) := by
  apply continuous_pi
  intro i
  have ca : Continuous (fun z : TestPoint τ => z.1.1.1.val) := continuous_fst.fst.fst.subtype_val
  have cw : Continuous (fun z : TestPoint τ => z.1.1.1.val + z.1.1.2.val) :=
    ca.add continuous_fst.fst.snd.subtype_val
  fin_cases i
  · exact ca
  · exact ca.add ((gap_continuous w false).comp continuous_fst)
  · exact ca.add continuous_snd.fst.subtype_val
  · exact cw
  · exact cw.add ((gap_continuous w true).comp continuous_fst)
  · exact ca.add continuous_snd.snd.fst.subtype_val

def Labelled (K : Knot) (hw : 0 < w) (hs : w < 1/2) (S : Set (TestPoint τ)) : Prop :=
  let B := Prod.fst '' S
  ∃ f : B → Set Space, IsLocallyConstant f ∧ (range f).Finite ∧
    (∀ x : B, Attached K hw hs x.val (f x)) ∧
    (∀ z : S, let P := f ⟨z.val.1,mem_image_of_mem _ z.property⟩
              (∀ i, K.curve (timesOf hw hs z.val i) ∈ P) ∧ SparseSix K (timesOf hw hs z.val) P) ∧
    (∀ T : Set B, IsPreconnected T → ∀ x ∈ T, ∀ y ∈ T, f x = f y ∧
      ∀ i, connectedComponentIn (K.curve ⁻¹' f x) (clock w x.val i) =
        connectedComponentIn (K.curve ⁻¹' f x) (clock w y.val i))

theorem on_flat {x : FrameBase τ} {a b : Time} {p u v : ℝ} {X Y : Point}
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y) {P : Set Space}
    (hp : Attached K hw hs x P) (cf : CollinearFrame K hw hs x) :
    (∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P) ∧
    SparseSix K (orderedTimes hw hs x a b) P := by
  have inactive (i) : vertices K w x i ∉ K.activeImage P := by
    rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq hp.plane.closed]
    exact fun e => e.2 (hp.flat cf i)
  have low : SparseHits K w x P True True :=
    ⟨fun i _ _ _ _ _ hi => (inactive i hi).elim,fun i _ _ hi => (inactive i hi).elim,
      fun i hi => (inactive i hi).elim⟩
  refine ⟨?_,low.on_six hw hs a b (fun _ => trivial) (fun _ => trivial)⟩
  obtain ⟨H,d,_,rfl⟩ := hp.plane
  have e (j : Fin 4) : H (vertices K w x j) = d := hp.onFrame j
  intro i
  fin_cases i
  · exact e 0
  · exact e 1
  · change H (K.curve (orderedTimes hw hs x a b 2)) = _
    rw [← fit.red]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) X
  · exact e 2
  · exact e 3
  · change H (K.curve (orderedTimes hw hs x a b 5)) = _
    rw [← fit.blue]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) Y

theorem labelled_test {S : Set (TestPoint τ)} (hc : IsCompact S)
    (sel : ∀ z ∈ S, Selected K hw hs z.1)
    (fit : ∀ z ∈ S, HasFit K (timesOf hw hs z))
    (ahead : ∀ z ∈ S, AheadHits K z.1 z.2.1 z.2.2.1)
    (sp : ∀ z ∈ S, SparsePlane K (timesOf hw hs z)) :
    Labelled K hw hs S := by
  obtain ⟨D,fin,plane,cover⟩ := compact_planes hc (timesOf_cont hw hs) sp (by
    intro z hz H d
    obtain ⟨_,_,_,_,_,h⟩ := fit z hz
    exact h.plane_four H d)
  let B := Prod.fst '' S
  have good : ∀ x ∈ B, GoodRear K hw hs x := by
    rintro _ ⟨z,hz,rfl⟩
    exact (sel z hz).1
  have flat : ∀ x ∈ B, CollinearFrame K hw hs x → FlatFrame K w x := by
    rintro _ ⟨z,hz,rfl⟩ cf
    obtain ⟨_,_,_,_,_,h⟩ := fit z hz
    exact (sel z hz).2.1 ⟨_,_,h.order,h.width,h.separated,all_on_frame_line h cf,ahead z hz⟩
  have carry (z : TestPoint τ) (P : Set Space) (h : ∀ i, K.curve (timesOf hw hs z i) ∈ P) :
      Carries K w z.1 P := by
    intro j
    rw [← six_frame K hw hs z.1 z.2.1 z.2.2.1 j]
    exact h (frameIndex j)
  obtain ⟨f,lc,ff,att⟩ := labelled_bases (hc.image continuous_fst) good flat fin plane (by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨P,hp,on,_⟩ := cover z hz
    exact ⟨P,hp,carry z P on⟩)
  refine ⟨f,lc,ff,att,?_,fun _ h _ hx _ hy => plane_intervals lc att h hx hy⟩
  rintro ⟨z,hz⟩
  let x : ↥B := ⟨z.1,mem_image_of_mem _ hz⟩
  change (∀ i, K.curve (timesOf hw hs z i) ∈ f x) ∧ SparseSix K (timesOf hw hs z) (f x)
  by_cases cf : CollinearFrame K hw hs z.1
  · obtain ⟨_,_,_,_,_,h⟩ := fit z hz
    exact on_flat h (att x) cf
  obtain ⟨P,hp,on,sparse⟩ := cover z hz
  have other : Attached K hw hs z.1 P := ⟨plane _ hp,carry z P on,fun e => (cf e).elim⟩
  rw [(att x).unique other (good _ x.property)]
  exact ⟨on,sparse⟩

end
end Tame.Ray.Box
