module
public import MarkedTower
public import LiftedMark
public import TerminalBoundary
public import CellDimension

/-!
# Compatible coordinates for the last level, boundary and lifted curve

The second block of coordinates distinguishes sheets of the projection.
On the new boundary no entry of this block exceeds the truncation value.
Adding those tests and the zero coordinates of the first block therefore
ensures the boundary is a union of closed sign faces.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FiniteHulls (M : Set E) (k : ℕ) : Prop :=
  ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
    M = ⋃ s ∈ S, convexHull ℝ s

theorem FiniteHulls.forget {M : Set E} {k : ℕ} (poly : FiniteHulls M k) :
    ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite) ∧ M = ⋃ s ∈ S, convexHull ℝ s := by
  obtain ⟨S,f,b,e⟩ := poly
  exact ⟨S,f,fun s h => (b s h).1,e⟩

theorem finite_hulls {ι : Type} {s : ι → Set E} {C : Set ι} {k : ℕ} {M : Set E}
    (f : C.Finite) (b : ∀ i ∈ C, (s i).Finite ∧ (s i).ncard ≤ k)
    (e : M = ⋃ i ∈ C, convexHull ℝ (s i)) : FiniteHulls M k := by
  refine ⟨s '' C,f.image s,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact b i hi
  rw [e,biUnion_image]

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

abbrev Space := (P.V → ℝ) × (Fin H.n → ℝ)
abbrev embed : H.B.X → H.Space := H.L.coordinates H.r

theorem embed_closed : IsClosedEmbedding H.embed :=
  H.L.coordinates_embedding H.last.full H.last.tracks H.r (by norm_num) P.dim

theorem region_hulls : FiniteHulls (range H.embed) 4 := by
  have e := H.L.range_coordinates H.last.full H.last.tracks H.r (by norm_num) P.dim
  exact finite_hulls (C := univ) (s := H.L.vertices H.B) (toFinite _)
    (fun i _ => H.L.vertex_count H.B i P.dim) (by simpa using e)

theorem curve_hulls (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (ad : P.Adapted m) : FiniteHulls (H.embed '' range H.curve) 2 := by
  obtain ⟨_,f,b,e⟩ := H.lifted_mark h em ad.small ad.faces
  exact finite_hulls f b e

def supplementary : P.V ⊕ Fin H.n → AffineTest H.Space
  | .inl i => ⟨(LinearMap.proj i).comp (LinearMap.fst ℝ _ _),0⟩
  | .inr j => ⟨(LinearMap.proj j).comp (LinearMap.snd ℝ _ _),1/8⟩

theorem boundary_closed_faces (ad : P.Adapted m) {J : Type} [Fintype J]
    (A : FiniteCells H.Space J) (reg : A.region = range H.embed)
    (extra : ∀ k, H.supplementary k ∈ range A.test) :
    ∀ x ∈ H.embed '' H.interiorSetᶜ, ∀ y, A.label x ⊆ A.label y →
      y ∈ H.embed '' H.interiorSetᶜ := by
  rintro _ ⟨x,hx,rfl⟩ y sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  have hy := A.saturated _ (show H.embed x ∈ A.region by rw [reg]; exact mem_range_self x) y pos neg
  rw [reg] at hy
  obtain ⟨z,rfl⟩ := hy
  have le (k) : (H.supplementary k).eval (H.embed x) ≤ 0 →
      (H.supplementary k).eval (H.embed z) ≤ 0 := by
    obtain ⟨j,e⟩ := extra k
    rw [← e]
    exact neg j
  refine ⟨z,H.terminal_boundary_mono ad.links.closedFace x z hx ?_ ?_,rfl⟩
  · intro i eq
    have zero : (H.embed x).1 i - 0 ≤ 0 := (sub_nonpos.mpr eq.le)
    exact (sub_nonpos.mp (le (.inl i) zero)).antisymm (P.K.nonneg _ (H.r.q z).property i)
  · intro j t
    exact sub_nonpos.mp (le (.inr j) (sub_nonpos.mpr t))

/-- A simultaneous triangulation in the coordinates of the finite tower.
The two marked subsets are full subcomplexes. Every vertex occurs. -/
structure Triangulation where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ H.B.X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  linear : ∃ v : V → H.Space, ∀ x, H.embed (e x) = ∑ i, x.val i • v i
  dim : ∀ x : ↥K.points, ({i | x.val i ≠ 0} : Set V).ncard ≤ 4
  boundary : ∃ W : Set V, ∀ x, e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  bdim : ∀ x, e x ∈ H.interiorSetᶜ → ({i | x.val i ≠ 0} : Set V).ncard ≤ 3
  marked : ∃ W : Set V, ∀ x, e x ∈ range H.curve ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range H.curve → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] Triangulation.finite

end Presentation.Rise
end
end WeakSakuma
end
