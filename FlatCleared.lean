module
public import PeakModel
public import BoundaryPush
public import FlatSpan

/-!
# Composing local pushes while keeping finite plane covers

Once pushed off the boundary a point stays off it. Every point still on
the boundary stays fixed throughout the preceding moves.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U V : Set X}

def KeepsPlanes (q : X → R3) (g : X → X) : Prop :=
  ∀ S : Set X, FlatCover (q '' S) 2 → FlatCover (q '' (g '' S)) 2

def FlatCleared (q : X → R3) (B C U : Set X) : Prop :=
  ∃ g : X → X, IsClosedEmbedding g ∧ KeepsPlanes q g ∧ EqOn g id C ∧
    ∀ x, g x ∈ B → g x = x ∧ (x ∈ U → x ∈ C)

theorem FlatCleared.mono (h : FlatCleared q B C V) (le : U ⊆ V) : FlatCleared q B C U := by
  obtain ⟨f,e,p,fix,ok⟩ := h
  exact ⟨f,e,p,fix,fun x hx => ⟨(ok x hx).1,fun a => (ok x hx).2 (le a)⟩⟩

theorem FlatCleared.union (l : FlatCleared q B C U) (r : FlatCleared q B C V) :
    FlatCleared q B C (U ∪ V) := by
  obtain ⟨f,ef,pf,fixf,hf⟩ := l
  obtain ⟨g,eg,pg,fixg,hg⟩ := r
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro S h
    rw [image_comp]
    exact pg _ (pf _ h)
  · intro x hx
    change g (f x) = x
    rw [show f x = x from fixf hx]
    exact fixg hx
  intro x h
  obtain ⟨eq,hr⟩ := hg (f x) h
  have h' : f x ∈ B := eq ▸ (show g (f x) ∈ B from h)
  obtain ⟨same,hl⟩ := hf x h'
  rw [same] at hr
  exact ⟨eq.trans same,fun a => a.elim hl hr⟩

theorem FlatCleared.cover {J : Type} {s : Set J} {A : J → Set X} (fin : s.Finite)
    (part : ∀ j ∈ s, FlatCleared q B C (A j)) : FlatCleared q B C (⋃ j ∈ s, A j) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨id,.id,fun S h => by simpa using h,fun _ _ => rfl,fun _ _ => ⟨rfl,False.elim⟩⟩
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (part i (mem_insert i s)).union (ih fun j hj => part j (mem_insert_of_mem i hj))

theorem FlatCleared.push {a : T → X} {f : StandardDisk → X}
    (h : FlatCleared q Uᶜ (range a) Uᶜ)
    (ef : IsClosedEmbedding f) (edge : ∀ s, f (diskBoundary s) = a s)
    (planes : FlatCover (range (q ∘ f)) 2) : FlatSpan q a U := by
  obtain ⟨g,eg,keep,fix,out⟩ := h
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro s
    rw [comp_apply,edge]
    exact fix (mem_range_self s)
  · intro z hz
    by_contra he
    obtain ⟨eq,s⟩ := out (f z) he
    obtain ⟨t,et⟩ := s (eq ▸ (show g (f z) ∈ Uᶜ from he))
    have e : diskBoundary t = z := ef.injective ((edge t).trans et)
    rw [← e,diskBoundary,diskPoint_norm] at hz
    simp at hz
  rw [range_comp,range_comp]
  rw [range_comp] at planes
  exact keep _ planes

variable [T2Space X]
theorem extend_peak {j : Peak → X} (ej : IsEmbedding j)
    {r : Peak → Peak} (cr : Continuous r) (ir : Injective r)
    (front : ∀ p, j p ∉ interior (range j) → r p = p) :
    ∃ g : X → X, IsClosedEmbedding g ∧ (∀ p, g (j p) = j (r p)) ∧
      ∀ x, x ∉ interior (range j) → g x = x := by
  let g : X → X := extend j (j ∘ r) id
  have inBox (p) : g (j p) = j (r p) := ej.injective.extend_apply _ _ p
  have out (x) (h : x ∉ interior (range j)) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox,front p h]
    exact extend_apply' (f := j) (j ∘ r) id x a
  have cg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro A ca
    have eq : g ⁻¹' A = (A \ interior (range j)) ∪ j '' ((j ∘ r) ⁻¹' A) := by
      ext x
      constructor
      · intro a
        change g x ∈ A at a
        by_cases h : x ∈ interior (range j)
        · obtain ⟨p,rfl⟩ := interior_subset h
          exact .inr ⟨p,by rw [inBox] at a; exact a,rfl⟩
        rw [out x h] at a
        exact .inl ⟨a,h⟩
      rintro (⟨a,h⟩|⟨p,b,rfl⟩)
      · rw [mem_preimage,out x h]; exact a
      rw [mem_preimage,inBox]; exact b
    rw [eq]
    exact (ca.sdiff isOpen_interior).union
      (ej.continuous.isClosedMap _ (ca.preimage (ej.continuous.comp cr)))
  have inj : Injective g := by
    intro x y e
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox] at e
      by_cases b : y ∈ range j
      · obtain ⟨q,rfl⟩ := b
        rw [inBox] at e
        exact congrArg j (ir (ej.injective e))
      rw [out y (fun h => b (interior_subset h))] at e
      exact (b ⟨_,e⟩).elim
    rw [out x (fun h => a (interior_subset h))] at e
    by_cases b : y ∈ range j
    · obtain ⟨q,rfl⟩ := b
      rw [inBox] at e
      exact (a ⟨_,e.symm⟩).elim
    rw [out y (fun h => b (interior_subset h))] at e
    exact e
  have closed : IsClosedMap g := by
    intro A ca
    have eq : g '' A = (A \ interior (range j)) ∪ (j ∘ r) '' (j ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨y,a,rfl⟩
        by_cases h : y ∈ interior (range j)
        · obtain ⟨p,rfl⟩ := interior_subset h
          exact .inr ⟨p,a,(inBox _).symm⟩
        rw [out y h]
        exact .inl ⟨a,h⟩
      rintro (⟨a,h⟩|⟨p,b,rfl⟩)
      · exact ⟨_,a,out _ h⟩
      exact ⟨_,b,inBox _⟩
    rw [eq]
    exact (ca.sdiff isOpen_interior).union
      ((ej.continuous.comp cr).isClosedMap _ (ca.preimage ej.continuous))
  exact ⟨g,.of_continuous_injective_isClosedMap cg inj closed,inBox,out⟩


end
end WeakSakuma
end
