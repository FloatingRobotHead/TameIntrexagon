module
public import SakumaIV
public import PLRecognize

/-! # The link of a vertex in the terminal triangulation -/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

def closedStar : Set H.B.X :=
  {x | ∃ y ∈ D.star v, ∀ i, x ∈ D.star i → y ∈ D.star i}

def opposite : Set H.B.X := D.closedStar v \ D.star v

abbrev Neighbor := LinkLower.Label (linkFamily D.star v)

def linkMark (x : ↥(D.opposite v)) : Set (D.Neighbor v) :=
  {i | x.val ∈ D.star i.val.val}

abbrev linkProjection (x : ↥(D.opposite v)) : R3 := P.e (H.r.q x.val)

theorem neighbor_of_mem {x : ↥(D.opposite v)} {i : D.V} (h : x.val ∈ D.star i) :
    ∃ j : D.Neighbor v, j.val.val = i := by
  obtain ⟨y,hy,sub⟩ := x.property.1
  have ne : i ≠ v := fun e => x.property.2 (e ▸ h)
  exact ⟨⟨⟨i,ne⟩,y,hy,sub i h⟩,rfl⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
