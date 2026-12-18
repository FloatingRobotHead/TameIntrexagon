module
public import StarTower
public import SurfaceGlue
public import BoundaryPush

/-!
# The boundary at every level of the tower

On a level projecting by q to the starting space, a point is interior
if its image is interior and q is a local homeomorphism there. This is
an open condition. It descends through every step, even where the lifted
image is a proper subset of the covering space.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial Terminal
noncomputable section

section Regularity
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def regularPart (q : X → Y) (O : Set Y) : Set X :=
  {x | q x ∈ O ∧ ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ q = e}

theorem regularPart_open {q : X → Y} (cq : Continuous q) {O : Set Y} (hO : IsOpen O) :
    IsOpen (regularPart q O) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨h,e,he,eq⟩
  exact ⟨q ⁻¹' O ∩ e.source,fun y hy => ⟨hy.1,e,hy.2,eq⟩,
    (hO.preimage cq).inter e.open_source,h,he⟩

theorem regularPart_down {q : X → Y} {p : Z → X} (cq : Continuous q)
    (iq : IsLocallyInjective q) (cp : Continuous p) (O : Set Y) :
    MapsTo p (regularPart (q ∘ p) O) (regularPart q O) := by
  rintro z ⟨ho,e,hz,eq⟩
  refine ⟨ho,?_⟩
  let s : e.target → X := fun y => p (e.symm y.val)
  have cs : Continuous s := cp.comp (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun)
  have sec (y : e.target) : q (s y) = y.val := by
    change (q ∘ p) (e.symm y.val) = _
    rw [eq,e.right_inv y.property]
  let y : e.target := ⟨e z,e.map_source hz⟩
  have atZ : s y = p z := congrArg p (e.left_inv hz)
  rw [← atZ]
  exact chart_at_section cq iq cs sec y (by rw [e.open_target.interior_eq]; exact y.property)

end Regularity

/-- The cut model records the local incidences and their realization.
There is no conclusion about the topology or characteristic of the
cut pieces among the fields. -/
structure MarkedCut {X : Type} [TopologicalSpace X] (a : T → X) where
  N : Level
  geom : N.Geometry
  stars : StarData X N
  b : Fin N.c
  cut : (N.surface b).Cut
  P : Type
  rules : Rules P
  support : P → Set X
  edge : P → Set X
  realization : rules.ArcRealization support edge
  sides : Fin cut.n → P
  model : ∀ i, rules.sk (sides i) = cut.pieces i
  rim : ∀ i, edge (sides i) = range a

def Spans {X : Type} [TopologicalSpace X] (a : T → X) (U : Set X) : Prop :=
  ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ (∀ s, d (diskBoundary s) = a s) ∧
    ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U

theorem MarkedCut.disk {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    {a : T → X} (M : MarkedCut a) (stop : ∀ p : ConnectedCover X, ¬ p.Two)
    (ea : IsEmbedding a) :
    M.cut.n = 2 ∧ ∀ i : Fin M.cut.n,
      ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ range f = M.support (M.sides i) ∧
        ∀ s, f (diskBoundary s) = a s := by
  have h := (boundary_of_stop stop M.N M.geom M.stars M.b).2 M.cut
  exact ⟨h.1,fun i => M.realization.parametrized _ (by rw [M.model]; exact h.2 i)
    ea (M.rim i).symm⟩

theorem MarkedCut.proper {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] {a : T → X} (M : MarkedCut a)
    (stop : ∀ p : ConnectedCover X, ¬ p.Two) (ea : IsEmbedding a) {U : Set X}
    (op : IsOpen U) (charts : HasHalfBoxes Uᶜ) : Spans a U := by
  obtain ⟨pair,models⟩ := M.disk stop ea
  obtain ⟨f,ef,_,hf⟩ := models ⟨0,by omega⟩
  obtain ⟨g,eg,bg,hg⟩ := push_disk op.isClosed_compl charts ef.isEmbedding
  exact ⟨g,eg,fun s => (bg s).trans (hf s),fun z hz => not_not.mp (hg z hz)⟩

end
end WeakSakuma
end
