module
public import FlatCleared
public import PeakFlat
public import PeakPush
public import Weight

/-!
# Clearing one open star

The cone chart is fixed on the opposite face, so the vertical push
extends by the identity. Both the forward and the inverse coordinate
changes preserve containment in finitely many planes.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U : Set X}
  {j : Peak → X} {r : Peak → Peak} {g : X → X}

theorem peak_preserves (fj : Finite3 (q ∘ j)) (cj : Continuous (q ∘ j))
    (ij : Injective (q ∘ j)) (fr : Finite3 (Subtype.val ∘ r))
    (inside : ∀ p, g (j p) = j (r p)) (outside : ∀ x, x ∉ interior (range j) → g x = x) :
    KeepsPlanes q g := by
  intro S h
  have flat : FlatCover ((q ∘ j) '' (j ⁻¹' S)) 2 :=
    h.mono (by rintro _ ⟨p,hp,rfl⟩; exact ⟨j p,hp,rfl⟩)
  have p := fr.flat_image (fj.flat_preimage cj ij flat)
  rw [image_comp] at p
  apply (h.union (fj.flat_image p)).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases a : x ∈ range j
  · obtain ⟨u,rfl⟩ := a
    rw [inside]
    exact .inr ⟨r u,⟨u,hx,rfl⟩,rfl⟩
  rw [outside x (fun b => a (interior_subset b))]
  exact .inl ⟨x,hx,rfl⟩

omit [TopologicalSpace X] in
theorem peak_weight
    (rays : (∀ p : Peak, p.val.1 ≠ 1 → j p ∉ C) ∨
      ∃ R : Set Plane, R.Finite ∧ ∀ p : Peak, p.val.1 ≠ 1 → p.val.1 = ‖p.val.2‖ →
        (j p ∈ C ↔ ‖p.val.2‖ = 0 ∨ ∃ r ∈ R, p.val.2 = ‖p.val.2‖ • r)) :
    ∃ w : Plane → ℝ, Continuous w ∧ (∀ y, 0 ≤ w y) ∧ FiniteAffine slab w ∧
      ∀ p : Peak, p.val.1 ≠ 1 → p.val.1 = ‖p.val.2‖ → (j p ∈ C ↔ w p.val.2 = 0) := by
  rcases rays with none|⟨R,fin,eq⟩
  · exact ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,FiniteAffine.const slab 1,
      fun p hp _ => iff_of_false (none p hp) one_ne_zero⟩
  obtain ⟨w,c,n,f,z⟩ := ray_weight R fin
  exact ⟨w,c,n,f,fun p hp e => (eq p hp e).trans (z _).symm⟩

theorem peak_clear [T2Space X] (ej : IsEmbedding j) (fj : Finite3 (q ∘ j))
    (cj : Continuous (q ∘ j)) (ij : Injective (q ∘ j))
    (side : ∀ p, j p ∈ B ↔ p.val.1 = ‖p.val.2‖)
    (star : ∀ p, j p ∈ U ↔ p.val.1 ≠ 1)
    (int : U ⊆ interior (range j)) (sub : C ⊆ B)
    (rays : (∀ p : Peak, p.val.1 ≠ 1 → j p ∉ C) ∨
      ∃ R : Set Plane, R.Finite ∧ ∀ p : Peak, p.val.1 ≠ 1 → p.val.1 = ‖p.val.2‖ →
        (j p ∈ C ↔ ‖p.val.2‖ = 0 ∨ ∃ r ∈ R, p.val.2 = ‖p.val.2‖ • r)) :
    FlatCleared q B C U := by
  obtain ⟨w,cw,nw,fw,mark⟩ := peak_weight rays
  obtain ⟨r,cr,ir,fr,_,fixed,clear⟩ := peak_push w cw nw fw
  have front (p : Peak) (h : j p ∉ interior (range j)) : r p = p :=
    fixed p (.inl (by_contra fun ne => h (int ((star p).mpr ne))))
  obtain ⟨g,eg,inside,outside⟩ := extend_peak ej cr ir front
  refine ⟨g,eg,peak_preserves fj cj ij fr inside outside,?_,?_⟩
  · intro x hx
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      refine (inside p).trans (congrArg j (fixed p ?_))
      exact or_iff_not_imp_left.mpr fun ne => (mark p ne ((side p).mp (sub hx))).mp hx
    exact outside x (fun h => a (interior_subset h))
  intro x hx
  by_cases a : x ∈ range j
  · obtain ⟨p,rfl⟩ := a
    rw [inside,side] at hx
    obtain ⟨eq,z⟩ := clear p hx
    rw [eq] at hx
    refine ⟨(inside p).trans (congrArg j eq),fun h => ?_⟩
    have ne := (star p).mp h
    exact (mark p ne hx).mpr (z ne)
  have out : x ∉ interior (range j) := fun h => a (interior_subset h)
  exact ⟨outside x out,fun h => (out (int h)).elim⟩

end
end WeakSakuma
end
