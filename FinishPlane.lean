module

public import AnnulusStep
public import FinishCompress
public import FinishRadial
public import FinishInitial
public import GeometryIntrexagon

@[expose] public section

/-!
# Nested annuli around a planar separator

Fix one chart e taking a bounded complementary point to zero and one
annulus containing e(C) in its interior. Use all inverse images of that
annulus under charts F with F(C) = e(C). Every new chart can be used
again because the change of coordinates fixes the separator pointwise.
-/
namespace Tame
open Set Cylinder
noncomputable section
local notation "P" => (ℝ × ℝ)

theorem nested_plane_annuli {C : Set P} (cp : IsCompact C) (cn : IsConnected C)
    (two : TwoSides C) : PlanarStep C := by
  obtain ⟨e,r,R,hr,h0,bd,small,large⟩ := initial_plane_chart cp cn two
  let K := e '' C
  have ck : IsCompact K := cp.image e.continuous
  have nk : IsConnected K := cn.image e e.continuous.continuousOn
  have tk : TwoSides K := two_sides_map two e
  obtain ⟨z,hz⟩ := nk.nonempty
  have lt := (small z hz).trans (large z hz)
  let B : Set (Set P) := {S | ∃ F : P ≃ₜ P, F '' C = K ∧ S = F ⁻¹' planarBand r R}
  refine ⟨B,⟨_,e,rfl,rfl⟩,?_⟩
  rintro _ ⟨F,eq,rfl⟩ V ov cv
  have sub : K ⊆ F '' V := eq ▸ image_mono cv
  obtain ⟨g,a,d,ha,ar,Rd,fix,outer,inner⟩ :=
    squeeze_both ck nk tk h0 bd (F.isOpenMap _ ov) sub hr small large
  let G := F.trans g
  have same : G '' C = K := by
    change (g ∘ F) '' C = K
    rw [image_comp,eq]
    exact (show EqOn g id K from fun x hx => fix x hx).image_eq.trans (image_id _)
  let T := G ⁻¹' planarBand r R
  have inside : C ⊆ interior T := by
    have op : IsOpen {x : P | r < ‖G x‖ ∧ ‖G x‖ < R} :=
      (isOpen_lt continuous_const G.continuous.norm).inter
        (isOpen_lt G.continuous.norm continuous_const)
    have subT : {x : P | r < ‖G x‖ ∧ ‖G x‖ < R} ⊆ T :=
      fun _ hx => ⟨hx.1.le,hx.2.le⟩
    refine Subset.trans ?_ (interior_maximal subT op)
    intro x hx
    have mem : G x ∈ K := same ▸ mem_image_of_mem G hx
    exact ⟨small _ mem,large _ mem⟩
  have tv : T ⊆ V := by
    intro x hx
    exact F.injective.mem_set_image.mp (inner (F x) hx.1 hx.2)
  have out : G '' (F ⁻¹' planarBand r R) = planarBand a d := by
    ext y
    obtain ⟨x,rfl⟩ := G.surjective y
    rw [G.injective.mem_set_image]
    exact (outer (F x)).symm
  have inn : G '' T = planarBand r R := image_preimage_eq _ G.surjective
  obtain ⟨f,big,little⟩ := straighten_bands ha ar lt Rd
  refine ⟨T,⟨G,same,rfl⟩,inside,tv,G.trans f,?_,?_⟩
  · change (f ∘ G) '' _ = _
    rw [image_comp,out,big]
  change (f ∘ G) '' T = _
  rw [image_comp,inn,little]

theorem plane_step_complete : PlaneStepClaim :=
  fun _ cp cn two => (nested_plane_annuli cp cn two).lift cp

/-- No orientation or smoothness condition is imposed on H. -/
theorem homeomorphism_preserves_round (H : Space ≃ₜ Space) : PreservesRound H :=
  transfer_of_plane_step plane_step_complete H

/-- An ambient homeomorphism to a circle suffices for unknottedness. -/
theorem isUnknot_iff_homeomorphicCircle (S : Set Space) :
    IsUnknot S ↔ HomeomorphicCircle S := by
  refine ⟨IsUnknot.homeomorphic, ?_⟩
  rintro ⟨H,e⟩
  exact (homeomorphism_preserves_round H).pullback (by rw [e]; exact AmbientIsotopic.refl _)

/-- This is the original proposition in Tame.Statement. -/
theorem tame_intrexagon_complete : MainClaim :=
  main_of_round_transfer homeomorphism_preserves_round

/-- The hypotheses and the six closed straight edges, written explicitly. -/
theorem tame_intrexagon_six (K : Knot)
    (tame : ∃ (n : ℕ) (v : Fin (n + 3) → Space) (H : Space ≃ₜ Space),
      Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v))
    (ne : ¬ AmbientIsotopic (range K.curve) roundCircle) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K.curve ∘ t) ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (K.curve (t i)) (K.curve (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  (tame_intrexagon_complete K tame ne).unpack

end
end Tame
