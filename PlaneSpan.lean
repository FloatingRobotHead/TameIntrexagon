module

public import Prepared

@[expose] public section

/-! Planar intervals on one straight line do not create the obstruction.
The parts of the curve locally contained in the assigned plane must
together determine that plane. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def SpannedByArcs (K : Knot) (P : Set Space) : Prop :=
  IsPlane P ∧ ∀ Q, IsPlane Q → MapsTo K.curve (interior (K.curve ⁻¹' P)) Q → P = Q

theorem Attached.spanned {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} {a b : Time} {p u v : ℝ} {X Y : Point} {P : Set Space}
    (hp : Attached K hw hs x P) (good : GoodRear K hw hs x)
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (on : ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P)
    (sp : SparseSix K (orderedTimes hw hs x a b) P) :
    SpannedByArcs K P := by
  refine ⟨hp.plane,?_⟩
  intro Q hq sub
  apply hp.unique _ good
  by_cases cf : CollinearFrame K hw hs x
  · apply attach_flat hq
    intro j
    exact interior_maximal (show interior (K.curve ⁻¹' P) ⊆ K.curve ⁻¹' Q from
      fun _ h => sub h) isOpen_interior (hp.flat cf j)
  refine ⟨hq,?_,fun e => (cf e).elim⟩
  obtain ⟨H,d,_,rfl⟩ := hq
  let t := orderedTimes hw hs x a b
  have active (i) (h : H (K.curve (t i)) ≠ d) : K.curve (t i) ∈ K.activeImage P := by
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp.plane.closed]
    exact ⟨on i,fun mem => h (sub mem)⟩
  have all : ∀ i, H (K.curve (t i)) = d := by
    apply fit.plane_four H d
    intro i j k ij ik jk hi hj
    exact by_contra fun hk => sp i j k ij ik jk (active i hi) (active j hj) (active k hk)
  intro j
  rw [← six_frame K hw hs x a b j]
  exact all (frameIndex j)

theorem Prepared.spanned {K : Knot} (h : Prepared K) :
    ∃ P, SpannedByArcs K P ∧ ∃ t, HasFit K t ∧
      (∀ i, K.curve (t i) ∈ P) ∧ SparseSix K t P := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,_,_,_,_,_,_,_,_,hH,_,_,go⟩ := h
  obtain ⟨w,hw,hs,all⟩ := go H hH le_rfl
  obtain ⟨C,_,_,_,sel,E,_,_,_,solutions⟩ := all (fun _ _ => H) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  obtain ⟨_,⟨z,hz,_⟩,sol,f,_,_,att,allz,_⟩ := solutions 0
  have hp := att ⟨z.1,mem_image_of_mem _ hz⟩
  obtain ⟨on,sp⟩ := allz ⟨z,hz⟩
  have fit := (sol z hz).1.fit
  exact ⟨_,hp.spanned (sel 0 z.1 hz.1).1 fit on sp,_,⟨p,_,_,_,_,fit⟩,on,sp⟩

/-- Every proper plane admits a different proper plane containing all
arcs of the knot that lie locally in the first one. This permits straight
arcs, with no bound on how many there are. -/
def ThinPlanarParts (K : Knot) : Prop :=
  ∀ P, IsPlane P → ∃ Q, IsPlane Q ∧ P ≠ Q ∧ MapsTo K.curve (interior (K.curve ⁻¹' P)) Q

theorem Prepared.not_thin {K : Knot} (h : Prepared K) : ¬ ThinPlanarParts K := by
  intro thin
  obtain ⟨P,hp,_⟩ := h.spanned
  obtain ⟨Q,hq,ne,sub⟩ := thin P hp.1
  exact ne (hp.2 Q hq sub)

end
end Tame.Ray.Box
