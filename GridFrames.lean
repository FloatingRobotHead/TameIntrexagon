module

public import FlatListed
public import ThinRemainder
public import RearKey

@[expose] public section

/-!
A plane through the four vertices can be ambiguous when they are collinear.
On our horizontal and vertical tests, two active contacts in a listed plane
are excluded. Thus at least three clocks are interior in each candidate plane.
Two candidates share a planar arc and must coincide. Two interior clocks also
prevent an uncovered collinear frame from approaching a covered one.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

abbrev FourPoints := Fin 4 → Space

def InPlane (P : Set Space) : Set FourPoints := {v | ∀ j, v j ∈ P}

theorem plane_of_listed {P : Set Space} (hp : P ∈ Support.planes K) : IsPlane P := by
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,rfl⟩
  intro h
  have m : H.toLinearMap n = 1 := hn
  simp [h] at m

def AtMostOne (K : Knot) (v : FourPoints) : Prop :=
  ∀ P ∈ Support.planes K, ∀ i j, i ≠ j → v i ∈ K.activeImage P → v j ∉ K.activeImage P

theorem AtMostOne.interior_except {P : Set Space} (one : AtMostOne K (vertices K w x))
    (hp : P ∈ Support.planes K) (on : Carries K w x P) :
    ∃ i : Fin 4, ∀ j, j ≠ i → clock w x j ∈ interior (K.curve ⁻¹' P) := by
  have except : ∃ i : Fin 4, ∀ j, j ≠ i → vertices K w x j ∉ K.activeImage P := by
    by_cases h : ∃ i, vertices K w x i ∈ K.activeImage P
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j ne => one P hp i j ne.symm hi⟩
    exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := except
  refine ⟨i,?_⟩
  intro j ne
  by_contra h
  apply hi j ne
  rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)]
  refine ⟨?_,h⟩
  rw [mem_preimage, clock_vertices]
  exact on j

theorem unique_carrier (good : GoodRear K hw hs x)
    (one : CollinearFrame K hw hs x → AtMostOne K (vertices K w x))
    {P Q : Set Space} (p : P ∈ Support.planes K) (q : Q ∈ Support.planes K)
    (a : Carries K w x P) (b : Carries K w x Q) : P = Q := by
  obtain ⟨H,d,hn,rfl⟩ := plane_of_listed p
  obtain ⟨G,e,gn,rfl⟩ := plane_of_listed q
  by_cases cf : CollinearFrame K hw hs x
  · obtain ⟨i,hi⟩ := (one cf).interior_except p a
    obtain ⟨j,hj⟩ := (one cf).interior_except q b
    obtain ⟨k,ki,kj⟩ := (show ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
    exact flat_unique_at good cf H G d e hn gn a b k (hi k ki) (hj k kj)
  exact frame_unique cf H G d e hn gn a b

theorem listed_of_fit {a b : Time} (no : ¬ HasTrefoilHexagon K)
    (fit : HasFit K (orderedTimes hw hs x a b)) (off : ¬ CollinearFrame K hw hs x) :
    ∃ P ∈ Support.planes K, Carries K w x P := by
  obtain ⟨p,u,v,X,Y,f⟩ := fit
  have nl : ¬ OnLine K (orderedTimes hw hs x a b) := by
    intro line
    apply off
    intro j
    rw [ordered_rearLine K hw hs x a b,common_line f.order f.width line,
      ← six_frame K hw hs x a b j]
    exact line _
  obtain ⟨P,hp,on⟩ := (f.alternative.resolve_left no).resolve_left nl
  refine ⟨P,hp,?_⟩
  intro j
  rw [← six_frame K hw hs x a b j]
  exact on _

private theorem collinear_transfer {y : FrameBase τ} (e : vertices K w x = vertices K w y)
    (cf : CollinearFrame K hw hs x) : CollinearFrame K hw hs y := by
  intro i
  rw [wz_line]
  change vertices K w y i ∈ axisLine (vertices K w y 2) (vertices K w y 3 - vertices K w y 2)
  rw [← e]
  have h := cf i
  rw [wz_line] at h
  exact h

def TwoInterior (K : Knot) (w : ℝ) (x : FrameBase τ) : Prop :=
  ∃ P ∈ Support.planes K, ∃ i j : Fin 4, i ≠ j ∧
    clock w x i ∈ interior (K.curve ⁻¹' P) ∧ clock w x j ∈ interior (K.curve ⁻¹' P)

theorem two_interior_open (K : Knot) (w τ : ℝ) :
    IsOpen {x : FrameBase τ | TwoInterior K w x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨P,p,i,j,ij,hi,hj⟩
  have a : ∀ᶠ y : FrameBase τ in 𝓝 x, clock w y i ∈ interior (K.curve ⁻¹' P) :=
    (clock_continuous w i).continuousAt (isOpen_interior.mem_nhds hi)
  have b : ∀ᶠ y : FrameBase τ in 𝓝 x, clock w y j ∈ interior (K.curve ⁻¹' P) :=
    (clock_continuous w j).continuousAt (isOpen_interior.mem_nhds hj)
  filter_upwards [a,b] with y hy hz
  exact ⟨P,p,i,j,ij,hy,hz⟩

theorem AtMostOne.two_interior {P : Set Space} (one : AtMostOne K (vertices K w x))
    (p : P ∈ Support.planes K) (a : Carries K w x P) : TwoInterior K w x := by
  obtain ⟨k,hk⟩ := one.interior_except p a
  obtain ⟨i,j,ij,ik,jk⟩ := (show ∀ k : Fin 4, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) k
  exact ⟨P,p,i,j,ij,hk i ik,hk j jk⟩

def Covered (K : Knot) : Set FourPoints := ⋃ P : Support.planes K, InPlane P.val

theorem covered_iff {v : FourPoints} :
    v ∈ Covered K ↔ ∃ P ∈ Support.planes K, ∀ j, v j ∈ P := by
  constructor
  · intro hv
    obtain ⟨P,hP⟩ := mem_iUnion.mp hv
    exact ⟨_,P.property,hP⟩
  rintro ⟨P,p,on⟩
  exact mem_iUnion.mpr ⟨⟨P,p⟩,on⟩

/-- Only the projected vertices need form a continuum. A lift of the continuum
across the seam of the parametrizing square is unnecessary. -/
theorem uncovered_closed {V : Set FourPoints} (cv : IsCompact V)
    (on : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → Completed K hw hs x ∧ AtMostOne K v)) :
    IsClosed (V \ Covered K) := by
  let B : Set (FrameBase τ) := (vertices K w ⁻¹' V) ∩ {x | Rear.mark K hw hs x = 0} ∩
    {x | TwoInterior K w x}ᶜ
  have cb : IsCompact B :=
    (((cv.isClosed.preimage (vertices_continuous K w)).inter
      (isClosed_eq (Rear.mark_cont K hw hs) continuous_const)).inter
        (two_interior_open K w τ).isClosed_compl).isCompact
  suffices V \ Covered K = vertices K w '' B from
    this.symm ▸ (cb.image (vertices_continuous K w)).isClosed
  ext v
  constructor
  · rintro ⟨hv,notin⟩
    obtain ⟨x,rfl,off,line⟩ := on v hv
    have cf : CollinearFrame K hw hs x := Classical.byContradiction fun h => notin (off h)
    refine ⟨x,⟨⟨hv,(Rear.mark_zero K hw hs x).mpr cf⟩,?_⟩,rfl⟩
    rintro ⟨P,p,i,j,ij,hi,hj⟩
    apply notin
    apply covered_iff.mpr
    refine ⟨P,p,line_in_plane_of_two (line cf).1 cf p ij ?_ ?_⟩
    · rw [← clock_vertices]
      exact (show clock w x i ∈ K.curve ⁻¹' P from interior_subset hi)
    rw [← clock_vertices]
    exact (show clock w x j ∈ K.curve ⁻¹' P from interior_subset hj)
  rintro ⟨x,⟨⟨hv,zero⟩,no⟩,rfl⟩
  refine ⟨hv,?_⟩
  intro hit
  obtain ⟨P,p,a⟩ := covered_iff.mp hit
  obtain ⟨y,e,_,line⟩ := on _ hv
  have cf : CollinearFrame K hw hs x := (Rear.mark_zero K hw hs x).mp zero
  exact no (AtMostOne.two_interior (x := x) (line (collinear_transfer e.symm cf)).2 p a)

theorem across_grid_frames {V : Set FourPoints} (cv : IsCompact V) (conn : IsConnected V)
    (anchor : ∃ v ∈ V, v ∈ Covered K)
    (on : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧ GoodRear K hw hs x ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → Completed K hw hs x ∧ AtMostOne K v))
    (D : Set (Set FourPoints)) (count : D.Countable)
    (thin : ∀ A ∈ D, IsCompact A ∧ IsTotallyDisconnected A)
    (cover : V \ Covered K ⊆ ⋃₀ D) :
    ∃ P ∈ Support.planes K, ∀ v ∈ V, ∀ j, v j ∈ P := by
  by_cases sub : V.Subsingleton
  · obtain ⟨v,hv,c⟩ := anchor
    obtain ⟨P,p,a⟩ := covered_iff.mp c
    exact ⟨P,p,fun y hy => (sub hv hy) ▸ a⟩
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  have closed (P : Support.planes K) : IsClosed (InPlane P.val) := by
    unfold InPlane
    rw [setOf_forall]
    exact isClosed_iInter fun j => (listed_closed P.property).preimage (continuous_apply j)
  have bad : IsClosed (V \ Covered K) := by
    apply uncovered_closed (τ := τ) (hw := hw) (hs := hs) cv
    intro v hv
    obtain ⟨x,e,_,h⟩ := on v hv
    exact ⟨x,e,h⟩
  have uniq : ∀ v ∈ V, ∀ P Q : Support.planes K, v ∈ InPlane P.val → v ∈ InPlane Q.val → P = Q := by
    intro v hv P Q p q
    obtain ⟨x,rfl,g,_,line⟩ := on v hv
    exact Subtype.ext (unique_carrier g (fun cf => (line cf).2) P.property Q.property p q)
  obtain ⟨P,subP⟩ := Continuation.one_closed_piece cv conn sub
    (fun P : Support.planes K => InPlane P.val) closed uniq bad D count thin cover
  exact ⟨_,P.property,fun _ hv => subP hv⟩

end
end Tame.Ray.Box
