module
public import FaceControl
public import DiskIncidence
public import DiskPurity

/-!
# All full facet pairs over an actual collision

At either source point, *every* incident triangle is movable.
The facet sets count the segments through a point, independently
of any choice of enumeration of triangles.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V}

abbrev Coords (V : Type) := (V → ℝ) × (V → ℝ)
def stations (K : Tower.Complex V) (x : Coords V) : Set (Finset V × Finset V) :=
  facetsAt K x.1 ×ˢ facetsAt K x.2

theorem facets_single {x : V → ℝ} {S : Finset V} (s : S ∈ facetsAt K x)
    (card : (coeffs x).card = 3) : (facetsAt K x).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  have same (L) (h : L ∈ facetsAt K x) : coeffs x = L :=
    Finset.eq_of_subset_of_card_le h.2.1 (h.1.trans card.symm).le
  refine ⟨S,Set.ext fun L => ?_⟩
  exact ⟨fun h => (same L h).symm.trans (same S s),fun e => (mem_singleton_iff.mp e).symm ▸ s⟩

structure CollisionData (K : Tower.Complex V) (v : V → R3) (W : Set V)
    (B : Set (Coords V)) : Prop where
  generic : Generic W v
  near : ∀ x ∈ B, (stations K x).Nonempty
  valid : ∀ x ∈ B, ∀ P ∈ stations K x, admissible K W P.1 P.2 ∧
    x ∈ facePair K v P.1 P.2 ∧ facePair K v P.1 P.2 ⊆ B
  count : ∀ x ∈ B, ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3 ∨
    (coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) → (stations K x).ncard = 2
  swap : ∀ x ∈ B, x.swap ∈ B

variable [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem Mesh.collision_data (protect : M.Protected E) (loc : IsLocallyInjective q)
    {v : M.V → R3} (gen : Generic M.W v)
    (linear : ∀ z, q (E.shadow z) = affine v (M.coord z)) :
    CollisionData M.K v M.W (doubleCoords M.coord E.shadow) := by
  have small {z w} (ne : z ≠ w) (eq : E.shadow z = E.shadow w) :
      ‖z.val‖ < M.b := lt_of_not_ge (fun h => ne (protect z w h eq))
  have coface (z) (hz : ‖z.val‖ < M.b) : (facetsAt M.K (M.coord z).val).Nonempty :=
    M.K.disk_coface M.coord M.dim z (hz.trans (M.lt.trans M.small)) _ (fun _ => coeffs_mem)
  have card (z) (hz : ‖z.val‖ < M.b) (n : (coeffs (M.coord z).val).card = 2) :
      (facetsAt M.K (M.coord z).val).ncard = 2 :=
    M.K.disk_pair M.coord M.dim z (hz.trans (M.lt.trans M.small)) _ (fun _ => coeffs_mem) n
  constructor
  · exact gen
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact (coface z (small ne eq)).prod (coface w (small ne.symm eq.symm))
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ ⟨S,T⟩ ⟨hs,ht⟩
    have sz : (M.coord z).val ∈ M.K.core S :=
      core_of_coeffs (M.coord z).property hs.2.1
    have tw : (M.coord w).val ∈ M.K.core T :=
      core_of_coeffs (M.coord w).property ht.2.1
    have li := local_comp E.continuous E.locally loc
    have dis := disjoint_faces M.coord v li linear hs.2.2 ht.2.2 ne eq sz tw
    have hit : pairCoords M.coord (z,w) ∈ facePair M.K v S T :=
      ⟨sz,tw,(linear z).symm.trans ((congrArg q eq).trans (linear w))⟩
    exact ⟨⟨hs.2.2,ht.2.2,M.movable z (small ne eq) hs,
        M.movable w (small ne.symm eq.symm) ht,dis,hs.1.le,ht.1.le⟩,hit,
      whole_pair M.coord v E.continuous loc linear hs.2.2 ht.2.2 dis
        ⟨_,hit,⟨z,w⟩,⟨ne,eq⟩,rfl⟩⟩
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ h
    have sz := small ne eq
    have tw := small ne.symm eq.symm
    change ((facetsAt M.K (M.coord z).val) ×ˢ (facetsAt M.K (M.coord w).val)).ncard = 2
    rw [Set.ncard_prod]
    rcases h with ⟨hz,hw⟩|⟨hz,hw⟩
    · rw [card z sz hz,facets_single (coface w tw).choose_spec hw,mul_one]
    · rw [card w tw hw,facets_single (coface z sz).choose_spec hz,one_mul]
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact ⟨(w,z),⟨ne.symm,eq.symm⟩,rfl⟩

end
end WeakSakuma.Position
end
