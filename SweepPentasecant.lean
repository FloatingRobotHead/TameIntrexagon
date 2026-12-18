module

public import SweepFive
public import SweepSequence
public import SweepOuter

@[expose] public section

/-!
# An ordered pentasecant through the same fixed endpoint

Taking the outer limit turns the blended rear point into a curve point.
The other three projected stations keep strict gaps. In particular, the
outer limit gives five distinct collinear points on the unchanged curve,
even when the interval on the mixed arm has collapsed to one point.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot}

def PinnedPentasecant (K : Knot) (H I J : Set Space) (b : Bool) (P : Space) : Prop :=
  ∃ A W : Space, ∃ a v g : ℝ,
    A ∈ I ∧ W ∈ J ∧ W-A ≠ 0 ∧ 1 < a ∧ a < v ∧ v < g ∧
    P = A + a • (W-A) ∧
    let V := A + v • (W-A)
    let G := A + g • (W-A)
    A ∈ H ∧ W ∈ H ∧ P ∈ H ∧ V ∈ H ∧ G ∈ H ∧
    Function.Injective (FiveTurns.listing b A W P V G) ∧
    FiveTurns.cycle K (FiveTurns.listing b A W P V G)

namespace Mixed.Sweep
open ScaleArray.Sweep FiveTurns
variable {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

theorem Sample.cycle_of {m n k : ℕ} {p z : (A.test m n k).S}
    (h : Sample A E rev t y p z) :
    let r := reading A rev p z
    cycle K (listing rev r.A r.W r.P r.V r.G) := by
  obtain ⟨u,o,ha,hv,hl,hr,hg,hp,_⟩ := h.timestamps
  exact from_six o ha hv (by cases rev <;> first | exact hl | exact hr) hg
    (hp.trans h.pair.fixed.symm)

theorem pentasecant (samples : ∀ᶠ m in atTop, Samples A E rev t y m) :
    PinnedPentasecant K A.P A.I A.J rev (point K rev t) := by
  obtain ⟨M,extract⟩ := outer_limit A rev
  obtain ⟨N,high⟩ := eventually_atTop.mp (samples.and (eventually_ge_atTop M))
  let j : ℕ → ℕ := fun i => N+i
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono
    (show ∀ i, id i ≤ j i from fun i => Nat.le_add_left _ _) tendsto_id
  have hn (i) : N ≤ j i := Nat.le_add_right _ _
  have pick (i : ℕ) : ∃ k, ∃ p z : (A.test (j i) 0 k).S, Sample A E rev t y p z :=
    ((high _ (hn i)).1 0).exists
  choose k p z h using pick
  obtain ⟨d⟩ := extract j hj (fun i => (high _ (hn i)).2) k p z
    (fun i => ⟨(h i).accurate,(h i).pair.base,(h i).pair.station,
      (h i).pair.before,(h i).pair.after⟩)
  let r (i : ℕ) := reading A rev (p (d.φ i)) (z (d.φ i))
  let a := d.A
  let w := d.W
  let axis := w-a
  let P := a + d.a • axis
  let V := a + d.v • axis
  let G := a + d.g • axis
  have ca : Tendsto (fun i => (r i).A) atTop (𝓝 a) := d.ca
  have cw : Tendsto (fun i => (r i).W) atTop (𝓝 w) := d.cw
  have cp : Tendsto (fun i => (r i).P) atTop (𝓝 P) := d.tracks.first_hit
  have cv : Tendsto (fun i => (r i).V) atTop (𝓝 V) := d.tracks.middle_hit
  have cg : Tendsto (fun i => (r i).G) atTop (𝓝 G) := d.tracks.last_hit
  have eq : point K rev t = P := by
    refine tendsto_nhds_unique ?_ cp
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h (d.φ i)).pair.fixed.symm)
  have ai : a ∈ A.I := (SectionInterval.isClosed_of_listed A.pin.left A.pin.listed).mem_of_tendsto ca
    (Eventually.of_forall fun i => (A.pin.ends _ _ (h (d.φ i)).pair.last).1)
  have wj : w ∈ A.J := (SectionInterval.isClosed_of_listed A.pin.right A.pin.listed).mem_of_tendsto cw
    (Eventually.of_forall fun i => (A.pin.ends _ _ (h (d.φ i)).pair.last).2.2.1)
  have hc := listed_closed A.pin.listed
  have pc : P ∈ A.P := hc.mem_of_tendsto cp (Eventually.of_forall fun i =>
    (A.hits_on rev ⟨_,(h (d.φ i)).pair.first,rfl⟩ E).2)
  have vc : V ∈ A.P := hc.mem_of_tendsto cv (Eventually.of_forall fun i =>
    (A.hits_on (!rev) ⟨_,(h (d.φ i)).pair.last,rfl⟩ E).2)
  have gc : G ∈ A.P := hc.mem_of_tendsto cg (Eventually.of_forall fun i =>
    (A.hits_on rev ⟨_,(h (d.φ i)).pair.last,rfl⟩ E).2)
  rw [eq]
  have inj : Function.Injective (listing rev a w P V G) := axis_injective rev a w d.nonzero d.order
  refine ⟨a,w,d.a,d.v,d.g,ai,wj,d.nonzero,d.order.1,d.order.2.1,d.order.2.2,rfl,
    A.pin.left.on_plane ai,A.pin.right.on_plane wj,pc,vc,gc,inj,?_⟩
  apply closed_on_distinct (v := fun i => listing rev (r i).A (r i).W (r i).P (r i).V (r i).G)
    (fun i => (h (d.φ i)).cycle_of) _ inj
  intro l
  generalize rev = b
  cases b <;> fin_cases l <;> first | exact ca | exact cw | exact cp | exact cv | exact cg

end Mixed.Sweep
end
end Tame.Ray.Box
