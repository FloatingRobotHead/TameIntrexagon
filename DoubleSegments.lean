module
public import WholePair
public import PairUnion
public import CompactSegment
public import PairSmall
public import TriplePair

/-!
# The ordered double locus is polygonal

The intersection of projected simplices need not belong to the same
sheet. Once a genuine collision occurs on a pair, local injectivity of
the projection forces equality throughout the convex solution set.
Each nonempty solution set that survives is a closed segment, possibly
a point. Both projections of these ordered pairs are injective.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {S T : Finset V}

theorem pair_segment {g : StandardDisk → X} {e : StandardDisk ≃ₜ ↥K.points}
    (two : AtMostTwo g) (gen : Generic W v) (ok : admissible K W S T)
    (ne : (facePair K v S T).Nonempty) (sub : facePair K v S T ⊆ doubleCoords e g) :
    ∃ x y, facePair K v S T = segment ℝ x y := by
  obtain ⟨left,right⟩ := pair_projections two e
  have ⟨s,t,_,_,_,ls,lt⟩ := ok
  have build := compact_segment ne (facePair_compact K v S T) (facePair_convex v s t)
  by_cases a : S.card ≤ 2
  · obtain ⟨L,h⟩ := pair_small (K := K) a
    exact build (L.comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ hx _ hy eq =>
      left (sub hx) (sub hy) (h hx.1 hy.1 eq))
  by_cases b : T.card ≤ 2
  · obtain ⟨L,h⟩ := pair_small (K := K) b
    exact build (L.comp (ContinuousLinearMap.snd ℝ _ _)) (fun _ hx _ hy eq =>
      right (sub hx) (sub hy) (h hx.2.1 hy.2.1 eq))
  obtain ⟨i,h⟩ := triple_pair gen ok (by omega) (by omega)
  let L : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact build (L.comp (ContinuousLinearMap.fst ℝ _ _)) (fun x hx y hy eq =>
    left (sub hx) (sub hy) (h x hx y hy eq))

def Segments {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Set Y) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → Y), B = ⋃ j, segment ℝ (a j) (b j)

variable [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : WeakSakuma.T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem Mesh.Positioned.segments (pos : M.Positioned E) (two : p.Two)
    (loc : IsLocallyInjective q) : Segments (doubleCoords M.coord E.shadow) := by
  obtain ⟨v,gen,_,lin⟩ := pos.1
  let B := doubleCoords M.coord E.shadow
  let J := {u : Finset M.V × Finset M.V //
    admissible M.K M.W u.1 u.2 ∧ (facePair M.K v u.1 u.2 ∩ B).Nonempty}
  let R (j : J) := facePair M.K v j.val.1 j.val.2
  have inside (j : J) : R j ⊆ B :=
    whole_pair M.coord v E.continuous loc lin j.property.1.1 j.property.1.2.1
      j.property.1.2.2.2.2.1 j.property.2
  have full : B = ⋃ j, R j := by
    refine subset_antisymm ?_ (iUnion_subset inside)
    intro x hx
    obtain ⟨s,t,ok,m⟩ := pos.pair_union lin x hx
    exact mem_iUnion.mpr ⟨⟨(s,t),ok,x,m,hx⟩,m⟩
  have piece (j : J) : ∃ x y, R j = segment ℝ x y :=
    pair_segment (AtMostTwo.proj two E.emb.injective) gen j.property.1
      (j.property.2.mono inter_subset_left) (inside j)
  choose x y h using piece
  exact ⟨J,inferInstance,x,y,full.trans (iUnion_congr h)⟩

end
end WeakSakuma.Position
end
