module
public import TriangleMap
public import Statement

/-!
# Coordinates separating the sheets of a locally injective disk

At a center z choose an open patch with closure in one injectivity
neighborhood. A tent over the projected point f z vanishes on the
patch boundary. Extend it by zero outside the patch. Finitely many
positive sets of these tents cover the disk. Their values distinguish
points in the same fiber and use only finitely many affine formulas
in the original three coordinates.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
open scoped Classical
noncomputable section

namespace SheetCoordinates

private theorem choices :
    ∃ S : Set (R3 →ₗ[ℝ] ℝ), S.Finite ∧ ∀ x, ∃ i ∈ S, ‖x‖ = i x := by
  let a : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
  let b : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let c : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let S := ({a,b,c} : Set (R3 →ₗ[ℝ] ℝ))
  have fin : S.Finite := by simp [S]
  refine ⟨S ∪ (fun i => -i) '' S, fin.union (fin.image _), ?_⟩
  intro x
  have aux : ∃ j ∈ S, ‖x‖ = |j x| := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    rcases max_choice |x.1| (max |x.2.1| |x.2.2|) with e|e
    · exact ⟨a,by simp [S],e⟩
    rcases max_choice |x.2.1| |x.2.2| with h|h
    · exact ⟨b,by simp [S],e.trans h⟩
    · exact ⟨c,by simp [S],e.trans h⟩
  obtain ⟨j,hj,e⟩ := aux
  rcases abs_choice (j x) with h|h
  · exact ⟨j,.inl hj,e.trans h⟩
  exact ⟨-j,.inr ⟨j,hj,rfl⟩,e.trans h⟩

private theorem tent {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (z : StandardDisk) :
    ∃ (p : StandardDisk → ℝ) (S : Set (R3 →ᵃ[ℝ] ℝ)), Continuous p ∧
      0 < p z ∧ InjOn f {x | 0 < p x} ∧ S.Finite ∧ ∀ x, ∃ a ∈ S, p x = a (f x) := by
  obtain ⟨U,ou,hz,inj⟩ := loc z
  obtain ⟨V,ov,sub,inside,_⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ou (singleton_subset_iff.mpr hz)
  have hzv : z ∈ V := sub rfl
  have out : f z ∉ f '' frontier V := by
    rintro ⟨x,hx,eq⟩
    have e := inj (inside (frontier_subset_closure hx)) hz eq
    exact hx.2 (ov.interior_eq.symm ▸ e.symm ▸ hzv)
  have closed := ((isClosed_frontier (s := V)).isCompact.image cf).isClosed
  obtain ⟨r,pos,dis⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  let w (x : StandardDisk) := max 0 (r - ‖f x - f z‖)
  let p := V.piecewise w (fun _ => 0)
  have cp : Continuous p := by
    apply continuous_piecewise _ (show Continuous w by unfold w; fun_prop).continuousOn
      continuous_const.continuousOn
    intro x hx
    have le : r ≤ ‖f x - f z‖ := le_of_not_gt fun lt =>
      dis (show f x ∈ ball (f z) r by rwa [mem_ball,dist_eq_norm]) (mem_image_of_mem f hx)
    exact max_eq_left (sub_nonpos.mpr le)
  have zero {x : StandardDisk} (h : x ∉ V) : p x = 0 := piecewise_eq_of_notMem _ _ _ h
  obtain ⟨A,fa,abs⟩ := choices
  let L (j : R3 →ₗ[ℝ] ℝ) : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (r + j (f z)) - j.toAffineMap
  refine ⟨p,insert 0 (L '' A),cp,?_,?_,(fa.image L).insert _,?_⟩
  · simp [p,hzv,w,pos]
  · apply inj.mono
    intro x hx
    apply inside
    apply subset_closure
    exact by_contra fun h => (show 0 < p x from hx).ne' (zero h)
  intro x
  have u : p x = 0 ∨ p x = r - ‖f x - f z‖ := by
    by_cases hx : x ∈ V
    · rw [show p x = w x from piecewise_eq_of_mem _ _ _ hx]
      exact max_choice _ _
    exact Or.inl (zero hx)
  rcases u with h|h
  · exact ⟨0,Or.inl rfl,h⟩
  obtain ⟨j,hj,e⟩ := abs (f x - f z)
  refine ⟨L j,Or.inr (mem_image_of_mem L hj),?_⟩
  rw [h,e,map_sub]
  change r - (j (f x) - j (f z)) = r + j (f z) - j (f x)
  ring

end SheetCoordinates

theorem sheet_coordinates {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f) :
    ∃ (J : Type) (_ : Fintype J) (g : StandardDisk → J → ℝ),
      IsEmbedding (fun x => (f x,g x)) ∧
      ∃ A : Set (R3 →ᵃ[ℝ] (J → ℝ)), A.Finite ∧ ∀ x, ∃ a ∈ A, g x = a (f x) := by
  choose p S cp pos inj fin select using SheetCoordinates.tent cf loc
  let V (z) := {x | 0 < p z x}
  have op (z) : IsOpen (V z) := isOpen_lt continuous_const (cp z)
  obtain ⟨B,sub⟩ := isCompact_univ.elim_finite_subcover V op
    (fun z _ => mem_iUnion.mpr ⟨z,pos z⟩)
  let g (x : StandardDisk) (j : ↥B) := p j.val x
  have cg : Continuous g := continuous_pi fun j => cp j.val
  let A := {a : ↥B → (R3 →ᵃ[ℝ] ℝ) | ∀ j, a j ∈ S j.val}
  have fa : A.Finite := Set.Finite.pi' (fun j : ↥B => fin j.val)
  let pack (a : ↥B → (R3 →ᵃ[ℝ] ℝ)) : R3 →ᵃ[ℝ] (↥B → ℝ) := AffineMap.pi a
  refine ⟨↥B,inferInstance,g,?_,pack '' A,fa.image _,?_⟩
  · apply ((cf.prodMk cg).isClosedEmbedding ?_).isEmbedding
    intro x y eq
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    have e : p j x = p j y := congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
    exact inj j hx (show 0 < p j y from e ▸ (show 0 < p j x from hx)) (congrArg Prod.fst eq)
  intro x
  choose a ha e using fun j : ↥B => select j.val x
  exact ⟨pack a,mem_image_of_mem pack (show a ∈ A from ha),funext e⟩

end
end WeakSakuma
end
