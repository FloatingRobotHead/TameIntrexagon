module

public import PlaneSphereSeparator
public import PlaneStereographic

@[expose] public section

/-!
# One compact planar separator visible in both coordinate systems

A level separator on the source plane lies on a sphere in the target.
The image of the perpendicular line supplies an omitted pole. On the
compact separator the pole has a positive height gap, so the capped
stereographic projection is exact there. The resulting chart is an
ambient homeomorphism known to preserve the unknot.
-/
namespace Tame
open Set Function Topology
noncomputable section
local notation "P" => (ℝ × ℝ)

theorem plane_sphere_chart (H : Space ≃ₜ Space) :
    ∃ C D : Set P, IsCompact C ∧ IsConnected C ∧ (0:P) ∉ C ∧ ((1,0):P) ∉ C ∧
      ¬JoinedIn Cᶜ 0 (1,0) ∧ (∀ E ⊂ C, IsClosed E → JoinedIn Eᶜ 0 (1,0)) ∧
      (∀ z ∉ C, JoinedIn Cᶜ 0 z ∨ JoinedIn Cᶜ (1,0) z) ∧ IsCompact D ∧
      ∃ (e : C ≃ₜ D) (A : Space ≃ₜ Space), PreservesRound A ∧
        (∀ x : C, A (H (planePoint x.val)) = planePoint (e x).val) ∧
        ∃ (r δ : ℝ) (p : Space) (R : Space ≃ₗᵢ[ℝ] Space), 0 < r ∧ 0 < δ ∧
          ‖p-H 0‖ = r ∧ R (p-H 0) = r • Stereo.north ∧
          (∀ x : P, H (planePoint x) ≠ p) ∧
          ∀ x : C, ‖H (planePoint x) - H 0‖ = r ∧
            δ ≤ r - R (H (planePoint x) - H 0) 2 ∧
            (e x).val = Stereo.project r δ (R (H (planePoint x) - H 0)) := by
  obtain ⟨r,⟨hr,upper⟩,C,sub,cp,conn,sep,minimal,two⟩ := plane_sphere_separator H
  have na : (0:P) ∉ C := by
    intro h
    have eq : ‖H (planePoint 0) - H 0‖ = r := sub h
    simp [planePoint_zero] at eq
    exact hr.ne eq
  have nb : ((1,0):P) ∉ C := fun h => upper.ne' (sub h)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp cp
  obtain ⟨p,hp,avoid⟩ := Stereo.plane_pole H hr
  obtain ⟨R,rp⟩ := Stereo.frame hr hp
  let u (x : C) := R (H (planePoint x.val) - H 0)
  have cu : Continuous u := R.continuous.comp
    ((H.continuous.comp (planePoint_closed.continuous.comp continuous_subtype_val)).sub
      continuous_const)
  have rad (x : C) : ‖u x‖ = r := (R.norm_map _).trans (sub x.property)
  have low (x : C) : u x 2 < r := by
    apply Stereo.below hr (rad x)
    rw [← rp]
    exact fun eq => avoid x.val (sub_left_inj.mp (R.injective eq))
  have nonempty : (univ : Set C).Nonempty := ⟨conn.nonempty.to_subtype.some,mem_univ _⟩
  have high : Continuous (fun x : C => u x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp cu
  obtain ⟨w,_,cap⟩ := isCompact_univ.exists_isMaxOn nonempty high.continuousOn
  let δ := r - u w 2
  have pos : 0 < δ := sub_pos.mpr (low w)
  have gap (x : C) : δ ≤ r - u x 2 := sub_le_sub_left (cap (mem_univ x)) r
  obtain ⟨B,pB,hB⟩ := Stereo.orient_ambient R (H 0)
  obtain ⟨T,pT,hT⟩ := Stereo.project_ambient r pos
  let A := B.trans T
  let f (x : C) := Stereo.project r δ (u x)
  have formula (x : C) : A (H (planePoint x.val)) = planePoint (f x) := by
    change T (B _) = _
    rw [hB]
    exact hT (u x) (rad x) (gap x)
  have inj : Injective f := by
    intro x y eq
    have same := (formula x).trans ((congrArg planePoint eq).trans (formula y).symm)
    exact Subtype.ext (planePoint_closed.injective (H.injective (A.injective same)))
  have cf : Continuous f := by
    apply planePoint_closed.isEmbedding.continuous_iff.mpr
    exact (A.continuous.comp (H.continuous.comp
      (planePoint_closed.continuous.comp continuous_subtype_val))).congr formula
  refine ⟨C,range f,cp,conn,na,nb,sep,minimal,two,isCompact_range cf,
    (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph,A,pB.comp pT,formula,
    r,δ,p,R,hr,pos,hp,rp,avoid,?_⟩
  exact fun x => ⟨sub x.property,gap x,rfl⟩

theorem plane_common_separator (H : Space ≃ₜ Space) :
    ∃ C D : Set P, IsCompact C ∧ IsConnected C ∧ (0:P) ∉ C ∧ ((1,0):P) ∉ C ∧
      ¬JoinedIn Cᶜ 0 (1,0) ∧ (∀ z ∉ C, JoinedIn Cᶜ 0 z ∨ JoinedIn Cᶜ (1,0) z) ∧
      IsCompact D ∧ ∃ (e : C ≃ₜ D) (A : Space ≃ₜ Space), PreservesRound A ∧
        (∀ x : C, A (H (planePoint x.val)) = planePoint (e x).val) := by
  obtain ⟨C,D,k,c,na,nb,s,_,two,d,e,A,pA,eq,_⟩ := plane_sphere_chart H
  exact ⟨C,D,k,c,na,nb,s,two,d,e,A,pA,eq⟩

end
end Tame
