module
public import PlaneTest

/-!
# Sign faces of a finite affine arrangement
A label records both weak signs. Thus equality at a plane adds
both signs and a subface has a larger label.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

structure Arrangement (J : Type) [Fintype J] where
  test : J → PlaneTest
  region : Set R3
  compact : IsCompact region
  saturated : ∀ x ∈ region, ∀ y : R3,
    (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
    (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ region

namespace Arrangement
variable {J : Type} [Fintype J] (A : Arrangement J)

def label (x : R3) : Set (J × Bool) :=
  {p | if p.2 then 0 ≤ (A.test p.1).eval x else (A.test p.1).eval x ≤ 0}

theorem sub_iff {x y : R3} : A.label x ⊆ A.label y ↔
    (∀ i, 0 ≤ (A.test i).eval x → 0 ≤ (A.test i).eval y) ∧
    (∀ i, (A.test i).eval x ≤ 0 → (A.test i).eval y ≤ 0) := by
  constructor
  · exact fun h => ⟨fun i => @h (i,true),fun i => @h (i,false)⟩
  rintro ⟨pos,neg⟩ ⟨i,_|_⟩
  · exact neg i
  exact pos i

abbrev V := ↥(A.label '' A.region)

def center (i : A.V) := i.property.choose

theorem center_mem (i : A.V) : A.center i ∈ A.region := i.property.choose_spec.1
@[simp] theorem center_label (i : A.V) : A.label (A.center i) = i.val := i.property.choose_spec.2

theorem face_mem {i : A.V} {y : R3} (h : i.val ⊆ A.label y) : y ∈ A.region := by
  rw [← A.center_label i] at h
  exact A.saturated _ (A.center_mem i) y ((A.sub_iff).mp h).1 ((A.sub_iff).mp h).2

noncomputable instance vertices : Fintype A.V := by
  classical
  exact Fintype.ofFinite _

def Coords (u : A.V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
    ∀ i j, u i ≠ 0 → u j ≠ 0 → i.val ⊆ j.val ∨ j.val ⊆ i.val

def K : Tower.Complex A.V where
  points := {u | A.Coords u}
  nonneg _ h := h.1
  total _ h := h.2.1
  face _ h _ n t f := ⟨n,t,fun i j a b => h.2.2 i j (mt (f i) a) (mt (f j) b)⟩

def point (u : A.V → ℝ) : R3 := ∑ i, u i • A.center i

end Arrangement
end
end WeakSakuma
end
