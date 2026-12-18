module

public import SweepEndpointList
public import TwoSides
public import EndTimes

@[expose] public section

/-!
# One supporting contact and a prescribed point

For a fixed point P, the lines through P with a one-sided planar
contact away from P form a countable family. Apply the two-point
support comparison with one slot held constant. This also works at
contacts of arbitrarily high order.
-/
namespace Tame.Ray.Box.FlatLimit
open Set Filter Topology TopologicalSpace Rear Rear.Sides
noncomputable section
variable {K : Knot} {H : Set Space} {P : Space} {t : ℝ}

abbrev TestIndex := Fin 3 × (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(countableBasis ℝ)

def supporting (X Y : ℝ → Space) (j : TestIndex) : Set (Set Space) :=
  {L | ∃ s ∈ j.2.2.2.val, X s j.1 < Y s j.1 ∧
    (∀ q ∈ j.2.2.2.val, Tests j.1 j.2.1 j.2.2.1 (X s) (Y s) (X q) (Y q)) ∧
    L = axisLine (X s) (Y s - X s)}

theorem small (X Y : ℝ → Space) : (⋃ j, supporting X Y j).Countable := by
  letI : Countable (countableBasis ℝ) := (countable_countableBasis _).to_subtype
  apply countable_iUnion
  intro j
  apply Set.Subsingleton.countable
  rintro _ ⟨p,hp,lt,tp,rfl⟩ _ ⟨q,hq,lt',tq,rfl⟩
  exact Sides.compare lt lt' (tp q hq) (tq p hp)

theorem cover {X Y : ℝ → Space} {i : Fin 3} {u v : Fin 3 → Bool}
    (lt : X t i < Y t i) (near : ∀ᶠ s in 𝓝 t, Tests i u v (X t) (Y t) (X s) (Y s)) :
    axisLine (X t) (Y t - X t) ∈ ⋃ j, supporting X Y j := by
  obtain ⟨U,hu,p,sub⟩ := (isBasis_countableBasis ℝ).exists_closure_subset near
  exact mem_iUnion.mpr ⟨(i,u,v,⟨U,hu⟩),t,p,lt,fun _ m => sub (subset_closure m),rfl⟩

def supportLines (K : Knot) (P : Space) :=
  (⋃ j, supporting (fun _ => P) K.curve j) ∪ (⋃ j, supporting K.curve (fun _ => P) j)

theorem weak_mem (A : OrientedPlane H) (hp : P ∈ H) (ne : P ≠ K.curve t)
    (h : WeakPlaneSide K H P t) :
    axisLine P (K.curve t - P) ∈ supportLines K P := by
  obtain ⟨i,hi⟩ : ∃ i, P i ≠ K.curve t i := by
    by_contra! e
    exact ne (by ext j; exact e j)
  have ci : Continuous (fun s : ℝ => K.curve s i) :=
    (coord i).continuous_of_finiteDimensional.comp K.continuous
  rcases hi.lt_or_gt with lt|lt
  · left
    choose v hv using fun k => transfer A hp ne h (form i k P (K.curve t)) _ rfl (equal i k _ _ lt)
    apply cover (X := fun _ => P) (Y := K.curve) (u := fun _ => true) (v := v) lt
    filter_upwards [(ci.tendsto t).eventually_const_lt lt,eventually_all.mpr hv] with s hs sig
    exact ⟨hs,lt,fun k => ⟨by simp [sign],sig k⟩⟩
  right
  have a : P ∈ axisLine (K.curve t) (P - K.curve t) := Submodule.subset_span (mem_singleton _)
  have b : K.curve t ∈ axisLine (K.curve t) (P - K.curve t) := by simp [axisLine]
  rw [chord_line a b ne]
  choose u hu using fun k => transfer A hp ne h (form i k (K.curve t) P) _ (equal i k _ _ lt) rfl
  apply cover (X := K.curve) (Y := fun _ => P) (u := u) (v := fun _ => true) lt
  filter_upwards [(ci.tendsto t).eventually_lt_const lt,eventually_all.mpr hu] with s hs sig
  exact ⟨lt,hs,fun k => ⟨sig k,by simp [sign,equal i k _ _ lt]⟩⟩

theorem countable_sections (K : Knot) (H : Set Space) :
    {I | SectionInterval K H I}.Countable := by
  let f (q : ℚ) := connectedComponentIn (range K.curve ∩ H) (K.curve q)
  apply (countable_range f).mono
  intro I h
  have hh : SectionInterval K H I := h
  obtain ⟨s,_,e,_,non⟩ := hh
  let C := connectedComponentIn (K.curve ⁻¹' H) s
  have diff : ¬ C.Subsingleton := fun sub => non (e.symm ▸ sub.image _)
  obtain ⟨u,hu,v,hv,ne⟩ := not_subsingleton_iff.mp diff
  have pick (a b : ℝ) (ha : a ∈ C) (hb : b ∈ C) (lt : a < b) : I ∈ range f := by
    obtain ⟨q,l,r⟩ := exists_rat_btwn lt
    have hq : (q : ℝ) ∈ C := isPreconnected_connectedComponentIn.ordConnected.out ha hb ⟨l.le,r.le⟩
    have hit : K.curve q ∈ I := by rw [e]; exact mem_image_of_mem _ hq
    exact ⟨q,(SectionInterval.join h hit).symm⟩
  exact ne.lt_or_gt.elim (pick u v hu hv) (pick v u hv hu)

end
end Tame.Ray.Box.FlatLimit
