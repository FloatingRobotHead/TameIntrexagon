module

public import PlaneUnique
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-! The labels live on the four-point bases. Multiple choices of the
two hits at the same base cannot give different labels. -/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}
    {P Q : Set Space}

def IsPlane (P : Set Space) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ P = {y | H y = d}

theorem IsPlane.closed (h : IsPlane P) : IsClosed P := by
  obtain ⟨H,d,_,rfl⟩ := h
  exact isClosed_eq H.continuous_of_finiteDimensional continuous_const

def Carries (K : Knot) (w : ℝ) (x : FrameBase τ) (P : Set Space) : Prop :=
  ∀ j, vertices K w x j ∈ P

theorem closed_carries (K : Knot) (τ w : ℝ) (h : IsPlane P) :
    IsClosed {x : FrameBase τ | Carries K w x P} := by
  unfold Carries
  rw [setOf_forall]
  exact isClosed_iInter fun j => h.closed.preimage
    ((continuous_apply j).comp (vertices_continuous K w))

structure Attached (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ)
    (P : Set Space) : Prop where
  plane : IsPlane P
  onFrame : Carries K w x P
  flat : CollinearFrame K hw hs x → ∀ j, clock w x j ∈ interior (K.curve ⁻¹' P)

theorem Attached.unique (p : Attached K hw hs x P) (q : Attached K hw hs x Q)
    (good : GoodRear K hw hs x) : P = Q := by
  obtain ⟨H,d,hn,rfl⟩ := p.plane
  obtain ⟨G,e,gn,rfl⟩ := q.plane
  by_cases cf : CollinearFrame K hw hs x
  · exact flat_unique good cf H G d e hn gn (p.flat cf) (q.flat cf)
  exact frame_unique cf H G d e hn gn (p.onFrame) (q.onFrame)

theorem attach_flat (hp : IsPlane P) (h : ∀ j, clock w x j ∈ interior (K.curve ⁻¹' P)) :
    Attached K hw hs x P := by
  refine ⟨hp,?_,fun _ => h⟩
  intro j
  rw [← clock_vertices]
  change clock w x j ∈ K.curve ⁻¹' P
  exact interior_subset (h j)

theorem labelled_bases {B : Set (FrameBase τ)} (hc : IsCompact B)
    (good : ∀ x ∈ B, GoodRear K hw hs x)
    (flat : ∀ x ∈ B, CollinearFrame K hw hs x → FlatFrame K w x)
    {D : Set (Set Space)} (fin : D.Finite) (plane : ∀ P ∈ D, IsPlane P)
    (cover : ∀ x ∈ B, ∃ P ∈ D, Carries K w x P) :
    ∃ f : B → Set Space, IsLocallyConstant f ∧ (range f).Finite ∧
      ∀ x : B, Attached K hw hs x.val (f x) := by
  have existsA (x : B) : ∃ P, Attached K hw hs x.val P := by
    by_cases cf : CollinearFrame K hw hs x.val
    · obtain ⟨H,d,hn,h⟩ := flat _ x.property cf
      exact ⟨_,attach_flat ⟨H,d,hn,rfl⟩ h⟩
    obtain ⟨P,hp,on⟩ := cover _ x.property
    exact ⟨P,plane P hp,on,fun e => (cf e).elim⟩
  choose f af using existsA
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases cf : CollinearFrame K hw hs x.val
    · have local' : ∀ᶠ y : B in 𝓝 x, ∀ j, clock w y.val j ∈ interior (K.curve ⁻¹' f x) := by
        rw [eventually_all]
        exact fun j => ((clock_continuous w j).comp continuous_subtype_val).continuousAt
          (isOpen_interior.mem_nhds ((af x).flat cf j))
      filter_upwards [local'] with y hy
      exact (af y).unique (attach_flat (af x).plane hy) (good _ y.property)
    have off : ∀ᶠ y : B in 𝓝 x, ¬ CollinearFrame K hw hs y.val := by
      have ne : Rear.mark K hw hs x.val ≠ 0 := mt (Rear.mark_zero K hw hs x.val).mp cf
      have closed : IsClosed {y : B | Rear.mark K hw hs y.val = 0} :=
        isClosed_eq ((Rear.mark_cont K hw hs).comp continuous_subtype_val) continuous_const
      filter_upwards [closed.isOpen_compl.mem_nhds (x := x) ne] with y hy
      exact mt (Rear.mark_zero K hw hs y.val).mpr hy
    letI : Fintype D := fin.fintype
    have test : ∀ᶠ y : B in 𝓝 x, ∀ P : D, Carries K w y.val P.val → Carries K w x.val P.val := by
      rw [eventually_all]
      intro P
      by_cases h : Carries K w x.val P.val
      · exact Eventually.of_forall (fun _ _ => h)
      have closed : IsClosed {y : B | Carries K w y.val P.val} :=
        (closed_carries K τ w (plane P.val P.property)).preimage continuous_subtype_val
      filter_upwards [closed.isOpen_compl.mem_nhds (x := x) h] with y hy
      exact fun e => (hy e).elim
    filter_upwards [off,test] with y hy ht
    obtain ⟨P,hp,h⟩ := cover _ y.property
    have ay : Attached K hw hs y.val P := ⟨plane P hp,h,fun e => (hy e).elim⟩
    have ax : Attached K hw hs x.val P := ⟨plane P hp,ht ⟨P,hp⟩ h,fun e => (cf e).elim⟩
    exact ((af y).unique ay (good _ y.property)).trans (ax.unique (af x) (good _ x.property))
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  exact ⟨f,lc,lc.range_finite,af⟩

end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set Topology
noncomputable section

theorem plane_intervals {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {B : Set (FrameBase τ)} {f : B → Set Space} (lc : IsLocallyConstant f)
    (att : ∀ x : B, Attached K hw hs x.val (f x))
    {T : Set B} (conn : IsPreconnected T) {x y : B} (hx : x ∈ T) (hy : y ∈ T) :
    f x = f y ∧ ∀ i, connectedComponentIn (K.curve ⁻¹' f x) (clock w x.val i) =
      connectedComponentIn (K.curve ⁻¹' f x) (clock w y.val i) := by
  refine ⟨lc.apply_eq_of_isPreconnected conn hx hy,?_⟩
  intro i
  let g : B → ℝ := fun z => clock w z.val i
  have cg : Continuous g := (clock_continuous w i).comp continuous_subtype_val
  have sub : g '' T ⊆ K.curve ⁻¹' f x := by
    rintro _ ⟨z,hz,rfl⟩
    rw [lc.apply_eq_of_isPreconnected conn hx hz]
    change K.curve (clock w z.val i) ∈ f z
    rw [clock_vertices]
    exact (att z).onFrame i
  exact connectedComponentIn_eq ((conn.image g cg.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hx) sub (mem_image_of_mem _ hy))

end
end Tame.Ray.Box
