module

public import WeakJoined
public import ThirdSection
public import PersistentLift
public import LeftSecant

@[expose] public section

/-!
# Tame knots after the winding and interval arguments

All the spatial assertions in a witness concern one plane of the
original knot. When its two distinguished components differ, the
third component and both of its endpoints precede every choice of
scale. The two endpoint quadrisecants need not be the same line.
-/
namespace Tame
open Set Ray Ray.Box Filter Topology
namespace Ray.Box
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

namespace Mixed
structure Endpoints (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (x y s t : ℝ) : Prop where
  fixed : Persistent A E rev x y s t
  lift : ∀ m, A.Ready m → ∀ n, ∀ᶠ k in atTop, LiftedArc A E rev s t m n k
  left : PinnedQuadrisecant K A.P A.I A.J rev (point K rev s)
  right : PinnedQuadrisecant K A.P A.I A.J rev (point K rev t)

theorem Persistent.endpoints (h : Persistent A E rev x y s t)
    (seam : A.Seamed) (no : ¬ HasTrefoilHexagon K) :
    Endpoints A E rev x y s t := by
  refine ⟨h,h.lifted seam no,?_,?_⟩
  · apply A.left_quadrisecant E
    filter_upwards [A.ready] with m ready
    exact (h.exact_hits m ready 0).mono fun _ pass => pass.1.left
  apply A.pinned_quadrisecant E
  filter_upwards [A.ready] with m ready
  exact (h.exact_hits m ready 0).mono fun _ pass => pass.1.right

end Mixed

structure Joined (A : ScaleArray K L) : Prop where
  seam : A.Seamed
  model : A.Pictures
  controls : A.Controlled
  recovery : ∀ᶠ m in atTop, A.Ready m ∧ ∀ n, A.Recovery m n
  bad : BadSection K A.P A.I A.J
  cutting : ¬ OneSided K A.P
  complex : ¬ TwoPieceSection K A.P
  shared : A.I = A.J → ¬ TwoPieces K A.I
  distinct : A.I ≠ A.J → ∃ (G : PlaneEquation A.P) (r : Bool) (a b u v : ℝ),
    Mixed.Endpoints A G r a b u v

theorem ScaleArray.joined (seam : A.Seamed) (h : UniformManyHits K)
    (no : ¬ HasTrefoilHexagon K) : Joined A := by
  refine ⟨seam,A.pictures,A.controlled no,?_,A.bad_section h,A.not_supporting h no,
    A.not_two_pieces h,A.coincident_complex h,?_⟩
  · exact A.ready.mono fun _ ready => ⟨ready,ready.recovery no⟩
  intro ne
  obtain ⟨G,r,a,b,u,v,p⟩ := Mixed.persistent_of_distinct A seam no ne
  exact ⟨G,r,a,b,u,v,p.endpoints seam no⟩

end Ray.Box

def JoinedObstruction (K : Knot) : Prop :=
  CombinedObstruction K ∧ ¬ SectionTest K ∧
    ∀ L : Set (Set Space), L.Countable → ∃ A : ScaleArray K L, Joined A

variable {K : Knot}
theorem joined_of_failure (h : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    JoinedObstruction K := by
  refine ⟨combined_of_failure h no,fun t => no (intrexagon_of_section_test h t),?_⟩
  intro L cl
  obtain ⟨A,seam⟩ := ScaleArray.seamed (h.hits (Option Bool)) no cl
  exact ⟨A,ScaleArray.joined seam h no⟩

theorem regular_joined (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0)
    (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ JoinedObstruction K :=
  or_iff_not_imp_left.mpr (joined_of_failure (regular_uniform_hits h nz ne))

theorem homeomorphic_joined (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ JoinedObstruction K :=
  or_iff_not_imp_left.mpr (joined_of_failure (tame.uniform_many_hits WeakSakuma.winding_one_pl ne))

theorem joined_alternatives (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ ResidualTransfer K ∨ JoinedObstruction K := by
  by_cases yes : HasTrefoilHexagon K
  · exact Or.inl yes
  rcases tame_alternatives tame ne with found|exc|obs
  · exact Or.inl found
  · exact Or.inr (Or.inl exc)
  exact Or.inr (Or.inr (joined_of_failure obs.1.1.1 yes))

theorem main_of_joined_cases
    (transfer : ∀ K : Knot, IsTame K → ResidualTransfer K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      JoinedObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases joined_alternatives tame ne with done|exc|obs
  · exact done
  · exact transfer K tame exc
  exact plane K tame ne obs

end Tame
