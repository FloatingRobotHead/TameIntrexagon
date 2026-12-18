module

public import ConeTags

@[expose] public section

/-!
# Assigning one label on an additional compact set

Choose a clopen part of the original set containing the overlap and
missing the protected frames. After changing the labels there, the two
locally constant assignments agree on the overlap. Their preimages of
any subset glue along the two closed pieces.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {X Z B : Set StageFrame} {ι : Type*}

private theorem retag_region (cx : IsCompact X) (cz : IsCompact Z) (cb : IsClosed B)
    (safe : ∀ C ⊆ X, IsConnected C → (C ∩ Z).Nonempty → Disjoint C B) :
    ∃ U : Set X, IsClopen U ∧ (∀ x : X, x.val ∈ Z → x ∈ U) ∧ ∀ x ∈ U, x.val ∉ B := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let V (i : Bool) := {x : X | x.val ∉ (if i then B else Z)}
  have op (i : Bool) : IsOpen (V i) := by
    have cl : IsClosed (if i then B else Z) := by split <;> first | exact cb | exact cz.isClosed
    exact cl.isOpen_compl.preimage continuous_subtype_val
  have cover (x : X) : ∃ i, connectedComponent x ⊆ V i := by
    by_cases hit : ∃ y ∈ connectedComponent x, y.val ∈ Z
    · obtain ⟨y,hy,hz⟩ := hit
      have sub : (Subtype.val : X → StageFrame) '' connectedComponent x ⊆ X := by
        rintro _ ⟨u,_,rfl⟩
        exact u.property
      have dis := safe _ sub (isConnected_connectedComponent.image _
        continuous_subtype_val.continuousOn) ⟨y.val,⟨y,hy,rfl⟩,hz⟩
      exact ⟨true,fun u hu => disjoint_left.mp dis (mem_image_of_mem _ hu)⟩
    exact ⟨false,fun u hu h => hit ⟨u,hu,h⟩⟩
  obtain ⟨f,_,cl,mem⟩ := Continuation.clopen_refinement op cover
  refine ⟨_,cl true,?_,?_⟩
  · intro x hx
    have h := mem x
    cases e : f x with
    | false =>
      rw [e] at h
      exact (h hx).elim
    | true => exact e
  intro x hx
  have h := mem x
  rw [show f x = true from hx] at h
  exact h

private theorem glue_default (cx : IsCompact X) (cz : IsCompact Z)
    (f : X → ι) (hf : IsLocallyConstant f) (d : ι) (agree : ∀ x : X, x.val ∈ Z → f x = d) :
    ∃ g : ↥(X ∪ Z) → ι, IsLocallyConstant g ∧ (∀ z, z.val ∈ Z → g z = d) ∧
      ∀ x : X, g ⟨x.val, Or.inl x.property⟩ = f x := by
  classical
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let g (x : ↥(X ∪ Z)) := if h : x.val ∈ X then f ⟨x.val,h⟩ else d
  have left (x : X) : g ⟨x.val, Or.inl x.property⟩ = f x := by simp [g,x.property]
  have right (z) (hz : z.val ∈ Z) : g z = d := by
    unfold g
    split
    · exact agree _ hz
    rfl
  refine ⟨g,?_,right,left⟩
  have closed (s : Set ι) : IsClosed (g ⁻¹' s) := by
    have cl : IsClosed (f ⁻¹' s) := ⟨hf sᶜ⟩
    have eq : g ⁻¹' s = Subtype.val ⁻¹' ((Subtype.val '' (f ⁻¹' s)) ∪ (Z ∩ { _v | d ∈ s })) := by
      ext y
      constructor
      · intro hy
        rcases y.property with h|h
        · refine Or.inl ⟨⟨y.val,h⟩,?_,rfl⟩
          rw [mem_preimage,← left]
          exact hy
        rw [mem_preimage,right y h] at hy
        exact Or.inr ⟨h,hy⟩
      rintro (⟨x,hx,eq⟩|⟨h,hd⟩)
      · have same : (⟨x.val,Or.inl x.property⟩ : ↥(X ∪ Z)) = y := Subtype.ext eq
        rw [← same,mem_preimage,left]
        exact hx
      rw [mem_preimage,right y h]
      exact hd
    have const : IsClosed { _v : StageFrame | d ∈ s } := by
      by_cases h : d ∈ s <;> simp [h]
    rw [eq]
    exact ((cl.isCompact.image continuous_subtype_val).isClosed.union
      (cz.isClosed.inter const)).preimage continuous_subtype_val
  exact fun s => isClosed_compl_iff.mp (closed sᶜ)

theorem retag (cx : IsCompact X) (cz : IsCompact Z) (cb : IsClosed B)
    (safe : ∀ C ⊆ X, IsConnected C → (C ∩ Z).Nonempty → Disjoint C B)
    (tag : X → ι) (lc : IsLocallyConstant tag) (d : ι) :
    ∃ tag' : ↥(X ∪ Z) → ι, IsLocallyConstant tag' ∧ (∀ z, z.val ∈ Z → tag' z = d) ∧
      ∀ x : X, let y : ↥(X ∪ Z) := ⟨x.val, Or.inl x.property⟩
               tag' y = tag x ∨ (tag' y = d ∧ x.val ∉ B) := by
  classical
  obtain ⟨U,cl,inside,off⟩ := retag_region cx cz cb safe
  let f (x : X) := if x ∈ U then d else tag x
  have loc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [cl.isOpen.mem_nhds hx] with y hy
      simp only [f,hx,hy,if_true]
    filter_upwards [cl.isClosed.isOpen_compl.mem_nhds hx,lc.eventually_eq x] with y hy h
    simp only [f,if_neg (show y ∉ U from hy),if_neg hx,h]
  obtain ⟨g,cg,fixed,eq⟩ := glue_default cx cz f loc d
    (fun x hz => if_pos (inside x hz))
  refine ⟨g,cg,fixed,?_⟩
  intro x
  dsimp only
  rw [eq]
  by_cases hx : x ∈ U
  · exact .inr ⟨if_pos hx,off _ hx⟩
  exact .inl (if_neg hx)

end
end Tame.Ray.Box.ConeTest
