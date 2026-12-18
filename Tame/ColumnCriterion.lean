module

public import Tame.Embedded
public import Tame.Identified
public import Mathlib.Tactic.Positivity
public import Tame.FrameMap

@[expose] public section

/-!
# Embedded models under qualitative determinant inequalities

The signs of the pair determinants allow the slopes to approach one
another arbitrarily closely. For embeddedness, we use only nonvanishing
of the minors needed to construct a separating affine function.
-/
namespace Tame.Model

def Ordered (f : Fin 6 → ℝ × ℝ) : Prop :=
  ∀ i j : Fin 6, i < j → 0 < (f i).1 * (f j).2 - (f j).1 * (f i).2

theorem Sectors.ordered {f : Fin 6 → ℝ × ℝ} (sec : Sectors f) : Ordered f := by
  intro i j h
  rw [mul_comm (f j).1]
  exact sub_pos.mpr (sec.det i j h)

theorem Ordered.area_ne {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {i j : Fin 6} (ne : i ≠ j) : Lift.area (f i) (f j) ≠ 0 := by
  unfold Lift.area
  rcases ne.lt_or_gt with lt|gt
  · rw [mul_comm (f i).2]
    exact (sec i j lt).ne'
  · rw [mul_comm (f i).2]
    exact (sub_neg.mpr (sub_pos.mp (sec j i gt))).ne

end Tame.Model

namespace Tame.Lift
open Model
noncomputable section

/-- A signed dependence on any ordered triple, with arbitrary
prescribed values on the three remaining labels. -/
theorem choose_signs_ordered {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {u v w : Fin 6} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (other : Fin 6 → ℝ) :
    ∃ sg : Fin 6 → ℝ, (∀ i, i ≠ u → i ≠ v → i ≠ w → sg i = other i) ∧
      Nonempty (Dependence f sg u v w) := by
  let sg : Fin 6 → ℝ := fun i =>
    if i = u then area (f v) (f w) * orient u
    else if i = v then area (f w) (f u) * orient v
    else if i = w then area (f u) (f v) * orient w
    else other i
  have su : sg u = area (f v) (f w) * orient u := by simp [sg]
  have sv : sg v = area (f w) (f u) * orient v := by simp [sg,uv.symm]
  have sw : sg w = area (f u) (f v) * orient w := by simp [sg,uw.symm,vw.symm]
  refine ⟨sg,fun i hu hv hw => by simp [sg, hu, hv, hw],
    ⟨⟨uv,uw,vw,1,1,1,one_pos,one_pos,one_pos,?_,?_,?_,?_⟩⟩⟩
  · rw [su]
    exact mul_ne_zero (sec.area_ne vw) (orient_ne u)
  · rw [sv]
    exact mul_ne_zero (sec.area_ne uw.symm) (orient_ne v)
  · rw [sw]
    exact mul_ne_zero (sec.area_ne uv) (orient_ne w)
  · have sq (i : Fin 6) : orient i * orient i = 1 := by unfold orient; split <;> norm_num
    simpa only [su, sv, sw, one_mul, smul_smul, mul_assoc, sq, mul_one]
      using area_dependency (f u) (f v) (f w)

/-- Two spare labels suffice to separate a vertex from any other three. -/
theorem ordered_distinguish {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Ordered (changed p b d v w)) (i j k l : Fin 6) :
    ∃ a : Space →ᵃ[ℝ] ℝ, a (modelSpaceVertex p v w i) ≠ 0 ∧
      ∀ r ∈ ({j,k,l} : Set (Fin 6)), r ≠ i → a (modelSpaceVertex p v w r) = 0 := by
  have card : 1 < ({i,j,k,l} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h : ({i,j,k,l} : Finset (Fin 6)).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨u,hu,y,hy,uy⟩ := Finset.one_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hu hy
  obtain ⟨_,_,dep⟩ := choose_signs_ordered sec (Ne.symm hu.1) (Ne.symm hy.1) uy (fun _ => 0)
  let D := Classical.choice dep
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd D.kernel
  refine ⟨a,by rw [ha]; exact D.ne_u,?_⟩
  intro r hr ne
  rw [ha]
  apply D.support _ ne
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · exact (Ne.symm hu.2.1)
    · exact (Ne.symm hu.2.2.1)
    · exact (Ne.symm hu.2.2.2)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · exact (Ne.symm hy.2.1)
    · exact (Ne.symm hy.2.2.1)
    · exact (Ne.symm hy.2.2.2)

/-- Qualitative minor signs suffice for embeddedness along a deformation. -/
theorem ordered_embedded {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Ordered (changed p b d v w)) :
    Function.Injective (polygonMap (fun i => modelSpaceVertex p v w (cyclicIndex i))) := by
  apply Separates.embedded
  intro i j k l
  obtain ⟨a,ne,h⟩ := ordered_distinguish hb hd sec (cyclicIndex i) (cyclicIndex j)
    (cyclicIndex k) (cyclicIndex l)
  refine ⟨a,ne,fun r hr hi => h _ ?_ (fun he => hi (cyclicIndex_bijective.1 he))⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl <;> simp

end
end Tame.Lift

/-!
# Trefoil identification throughout the ordered chamber

Starting from strictly ordered column directions, first shrink columns
1 and 4 by a factor of ten, recomputing the two axial columns. Then
hold the first row fixed and interpolate the four inner slopes to
1/5, 1/2, 2, 4. The first segment preserves all directions and the
second interpolates every determinant linearly. The final columns
belong to the sector family already identified with the torus trefoil.
-/

namespace Tame.Lift
open Model
noncomputable section
namespace Chamber

private theorem ordered_transfer (p : ℝ) {u z u' z' : Data}
    (hu : 0 < u.1) (hz : 0 < z.1) (hu' : 0 < u'.1) (hz' : 0 < z'.1)
    (h : ∀ t : Time, Ordered (blend t (cols u z) (cols u' z')))
    (ref : TrefoilHexagon (hex p u' z')) : TrefoilHexagon (hex p u z) := by
  let F := fun t => hex p (path t u u') (path t z z')
  have ru (t) : (path t u u').1 ≠ 0 := (mix_pos t hu hu').ne'
  have rz (t) : (path t z z').1 ≠ 0 := (mix_pos t hz hz').ne'
  have cf : Continuous F := by
    apply cont_hex continuous_const _ _ ru rz <;> simp only [path, mix] <;> fun_prop
  have ef (t) : Function.Injective (polygonMap (F t)) := by
    have sec := h t
    rw [← cols_path, cols_decode p (ru t) (rz t)] at sec
    exact ordered_embedded (one_div_ne_zero (ru t)) (one_div_ne_zero (rz t)) sec
  have e0 : F 0 = hex p u z := by simp [F,path,mix]
  have e1 : F 1 = hex p u' z' := by simp [F,path,mix]
  have iso := embedded_hexagon_path F cf ef
  rw [e0,e1] at iso
  obtain ⟨_,m,hm⟩ := ref
  exact ⟨e0 ▸ ef 0, m, iso.trans hm⟩

/-- Linear interpolation towards positive multiples of the individual
columns preserves the strict signs of all pair determinants. -/
private theorem ordered_rescale {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f)
    (hs : ∀ i, ∃ c : ℝ, 0 < c ∧ (g i).1 = c * (f i).1 ∧ (g i).2 = c * (f i).2)
    (t : Time) : Ordered (blend t f g) := by
  have scale (i) : ∃ c : ℝ, 0 < c ∧ (blend t f g i).1 = c * (f i).1 ∧
      (blend t f g i).2 = c * (f i).2 := by
    obtain ⟨a,ha,hax,hay⟩ := hs i
    refine ⟨_, mix_pos t one_pos ha, ?_, ?_⟩ <;> simp only [blend,mix,hax,hay] <;> ring
  intro i j hij
  obtain ⟨a,ha,hax,hay⟩ := scale i
  obtain ⟨b,hb,hbx,hby⟩ := scale j
  rw [hax, hby, hbx, hay]
  convert mul_pos (mul_pos ha hb) (hf i j hij) using 1
  ring

/-- Interpolation of the second row with the first row fixed is linear
on all pair determinants. -/
private theorem ordered_vertical {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f) (hg : Ordered g)
    (hs : ∀ i, (g i).1 = (f i).1) (t : Time) : Ordered (blend t f g) := by
  have same (i) : (blend t f g i).1 = (f i).1 := by
    simp only [blend, mix, hs]
    ring
  intro i j hij
  rw [same, same]
  convert mix_pos t (hf i j hij) (hg i j hij) using 1
  simp only [blend, mix, hs]
  ring

private def shrink (u : Data) : Data :=
  (u.2.1 - (u.2.1-u.1)/10, u.2.1, u.2.2.1, u.2.2.2/10)

private theorem ordered_shrink {u z : Data} (hu : 0 < u.1) (hz : 0 < z.1)
    (hu' : 0 < (shrink u).1) (hz' : 0 < (shrink z).1)
    (h : Ordered (cols u z)) (t : Time) :
    Ordered (blend t (cols u z) (cols (shrink u) (shrink z))) := by
  apply ordered_rescale h _ t
  intro i
  fin_cases i
  · exact ⟨_, div_pos hu' hu, (div_mul_cancel₀ _ hu.ne').symm, (mul_zero _).symm⟩
  · refine ⟨1/10, by norm_num, ?_, ?_⟩ <;> simp [cols, shrink] <;> ring
  · exact ⟨1, one_pos, (one_mul _).symm, (one_mul _).symm⟩
  · exact ⟨1, one_pos, (one_mul _).symm, (one_mul _).symm⟩
  · refine ⟨1/10, by norm_num, ?_, ?_⟩ <;> simp [cols, shrink] <;> ring
  · exact ⟨_, div_pos hz' hz, (mul_zero _).symm, (div_mul_cancel₀ _ hz.ne').symm⟩

/-- The new inner second coordinates after shrinking and changing slopes.
The axial entry is determined by the affine relation between the columns. -/
private def sectorRow (u : Data) : Data :=
  let a := (u.2.1-u.1+u.2.2.2)/100
  let b := u.2.2.1/2
  let c := 2 * (u.2.1-u.2.2.1)
  let d := (u.2.1-u.1-u.2.2.2)/5
  (b+c-a-d, b+c, b, a-d)

private theorem sectorRow_sec {u z : Data} (hu : 0 < u.1) (hz : 0 < z.1)
    (h : Ordered (cols u z)) : Sectors (cols (shrink u) (sectorRow u)) := by
  have pos (i : Fin 6) (hi : i < 5) : 0 < (cols u z i).1 := by
    have e := h i 5 hi
    change 0 < (cols u z i).1 * z.1 - 0 * (cols u z i).2 at e
    rw [zero_mul, sub_zero] at e
    exact pos_of_mul_pos_left e hz.le
  have a := pos 1 (by decide)
  have b := pos 2 (by decide)
  have c := pos 3 (by decide)
  have d := pos 4 (by decide)
  simp only [cols] at a b c d
  constructor <;> simp only [cols, shrink, sectorRow] <;> linarith

private theorem shrink_z_pos {u z : Data} (hu : 0 < u.1) (hz : 0 < z.1)
    (h : Ordered (cols u z)) : 0 < (shrink z).1 := by
  have pos (i : Fin 6) (hi : 0 < i) : 0 < (cols u z i).2 := by
    have e := h 0 i hi
    change 0 < u.1 * (cols u z i).2 - (cols u z i).1 * 0 at e
    rw [mul_zero, sub_zero] at e
    exact pos_of_mul_pos_right e hu.le
  have b := pos 2 (by decide)
  have c := pos 3 (by decide)
  simp only [cols] at b c
  simp only [shrink]
  linarith

private theorem ordered_hex (p : ℝ) {u z : Data} (hu : 0 < u.1) (hz : 0 < z.1)
    (h : Ordered (cols u z)) : TrefoilHexagon (hex p u z) := by
  have sec := sectorRow_sec hu hz h
  have hu' : 0 < (shrink u).1 := sec.Vx
  have hz' := shrink_z_pos hu hz h
  have hy : 0 < (sectorRow u).1 := sec.Dy
  have seg := ordered_shrink hu hz hu' hz' h
  apply ordered_transfer p hu hz hu' hz' seg
  have h' := seg 1
  have endpt : Ordered (cols (shrink u) (shrink z)) := by
    have e : blend 1 (cols u z) (cols (shrink u) (shrink z)) =
        cols (shrink u) (shrink z) := by
      funext i
      simp [blend, mix]
    rwa [e] at h'
  have fixed (i : Fin 6) : (cols (shrink u) (sectorRow u) i).1 =
      (cols (shrink u) (shrink z) i).1 := by
    fin_cases i <;> rfl
  apply ordered_transfer p hu' hz' hu' hy (ordered_vertical endpt sec.ordered fixed)
  rw [cols_decode p hu'.ne' hy.ne'] at sec
  exact model_trefoil (one_div_pos.mpr hu') (one_div_pos.mpr hy) sec

end Chamber
open Chamber

/-- Strict ordering of the six column directions suffices for the model
to be a trefoil, with no quantitative separation of the slopes. -/
theorem ordered_trefoil {p b d : ℝ} {v w : Point} (hb : 0 < b) (hd : 0 < d)
    (sec : Ordered (changed p b d v w)) : ModelTrefoil p v w := by
  unfold ModelTrefoil
  rw [← hex_encode _ hb.ne' hd.ne']
  rw [← cols_encode _ hb.ne' hd.ne'] at sec
  exact ordered_hex p (one_div_pos.mpr hb) (one_div_pos.mpr hd) sec

end
end Tame.Lift

/-!
# Column order near a triangle crossing

Use the frame A, U, W, Z and negate the coefficients of U and A. At the
crossing only the first two columns have vanishing determinant. For a
nearby configuration that determinant is exactly the signed U coefficient
of D.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

/-- Signed coefficients in the order U, Z, W, A. -/
abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def cols (v d : Coeff) : Fin 6 → ℝ × ℝ :=
  ![(1,0), (v.1,d.1), (v.2.1,d.2.1), (v.2.2.1,d.2.2.1),
    (v.2.2.2,d.2.2.2), (0,1)]

def nomV (a z w C t l m : ℝ) : Coeff :=
  (C, t*z + l + m*(z/(z+w)), t*w + m*(w/(z+w)), t*a)

def nomD (a z w : ℝ) : Coeff := (0,z,w,a)

theorem continuous_cols (i : Fin 6) :
    Continuous (fun r : Coeff × Coeff => cols r.1 r.2 i) := by
  fin_cases i <;> simp [cols] <;> constructor <;> fun_prop

private def minor (i j : Fin 6) (r : Coeff × Coeff) : ℝ :=
  (cols r.1 r.2 i).1 * (cols r.1 r.2 j).2 - (cols r.1 r.2 j).1 * (cols r.1 r.2 i).2

private theorem nominal_pos {a z w C t l m : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 < t) (hl : 0 < l) (hm : 0 < m)
    (i j : Fin 6) (hij : i < j) (hne : ¬ (i = 0 ∧ j = 1)) :
    0 < minor i j (nomV a z w C t l m, nomD a z w) := by
  have zw : 0 < (t*z+l+m*(z/(z+w)))*w - (t*w+m*(w/(z+w)))*z := by
    convert mul_pos hl hw using 1
    ring
  have za : 0 < (t*z+l+m*(z/(z+w)))*a - t*a*z := by
    convert mul_pos (show 0 < l + m*(z/(z+w)) by positivity) ha using 1
    ring
  have wa : 0 < (t*w+m*(w/(z+w)))*a - t*a*w := by
    convert mul_pos (show 0 < m*(w/(z+w)) by positivity) ha using 1
    ring
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact (hne (by decide)).elim |
      (first | exact zw | exact za | exact wa | (simp [minor, cols, nomV, nomD] <;> positivity))

/-- The one strict inequality lost at the nominal crossing is recovered
exactly when the signed U coefficient of D becomes positive. -/
theorem triangle_order {a z w C t l m : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 < t) (hl : 0 < l) (hm : 0 < m) :
    ∀ᶠ r : Coeff × Coeff in 𝓝 (nomV a z w C t l m, nomD a z w),
      0 < r.2.1 → Model.Ordered (cols r.1 r.2) := by
  suffices h : ∀ᶠ r : Coeff × Coeff in 𝓝 (nomV a z w C t l m, nomD a z w),
      ∀ i j : Fin 6, i < j → 0 < r.2.1 → 0 < minor i j r from
    h.mono fun _ hr hu i j hij => hr i j hij hu
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · by_cases he : i = 0 ∧ j = 1
    · obtain ⟨rfl,rfl⟩ := he
      exact Eventually.of_forall fun r _ hu => by simpa [minor, cols] using hu
    have hc : Continuous (minor i j) :=
      ((continuous_cols i).fst.mul (continuous_cols j).snd).sub
        ((continuous_cols j).fst.mul (continuous_cols i).snd)
    exact (hc.continuousAt.tendsto.eventually_const_lt
      (nominal_pos ha hz hw hC ht hl hm i j hij he)).mono fun _ h _ _ => h
  · exact Eventually.of_forall fun _ h => (hij h).elim

end
end Tame.Triangle

/-!
# From signed coefficients to an affine trefoil

With the frame parameter zero and both row factors one, the two
coefficient rows directly recover the model coordinates. No station
inequalities or uniform bounds on the angles are needed.
-/
namespace Tame.Triangle
open Model Lift
noncomputable section

/-- The two negative coefficients correspond to the split starting points. -/
def point (A U W Z : Space) (r : Coeff) :=
  (-r.1) • U + r.2.1 • Z + r.2.2.1 • W - r.2.2.2 • A

def Normal (r : Coeff) : Prop := -r.1 + r.2.1 + r.2.2.1 - r.2.2.2 = 1

/-- Coordinates in the standard model with frame parameter zero. -/
def coordinates (r : Coeff) : Point := (r.2.1 + r.2.2.1, r.2.1, r.1 - r.2.2.2)

variable {v d : Coeff} {A U V W Z D : Space}

theorem coordinates_cols (hv : Normal v) (hd : Normal d) :
    changed 0 1 1 (coordinates v) (coordinates d) = cols v d := by
  unfold Normal at hv hd
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [changed,coordinates,cols] <;> linarith

theorem frameMap_coordinates (A U W Z : Space) (hv : Normal v) :
    frameMap A U W Z 0 (toSpace (coordinates v)) = point A U W Z v := by
  obtain ⟨u,z,w,a⟩ := v
  change -u + z + w - a = 1 at hv
  have e : w = 1 + u - z + a := by linarith
  subst w
  rw [frameMap_apply]
  simp only [coordinates,point]
  module


private theorem cycle_apply (A U V W Z D : Space) (i : Fin 6) :
    ![V,U,Z,W,A,D] (cyclicIndex i) = ![A,U,V,W,Z,D] i := by
  fin_cases i <;> rfl

private theorem cyc_frame (A U W Z : Space) (hv : Normal v) (hd : Normal d) (i : Fin 6) :
    frameMap A U W Z 0 (modelSpaceVertex 0 (coordinates v) (coordinates d) (cyclicIndex i)) =
      ![A,U,point A U W Z v,W,Z,point A U W Z d] i := by
  rw [frameMap_projection]
  unfold framePoints
  rw [frameMap_coordinates A U W Z hv,frameMap_coordinates A U W Z hd]
  exact cycle_apply _ _ _ _ _ _ i

private theorem affine_transfer {v w : Point} {p : ℝ} (model : ModelTrefoil p v w)
    (e : Space ≃ᵃ[ℝ] Space) (X : Fin 6 → Space)
    (hit : ∀ i, e (modelSpaceVertex p v w (cyclicIndex i)) = X i) :
    TrefoilHexagon X := by
  unfold ModelTrefoil at model
  simpa only [Function.comp_def,hit] using model.affine e

/-- A spanning frame carries the model into the given six vertices
by an affine equivalence. -/
theorem points_of_model (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hv : Normal v) (hd : Normal d)
    (model : ModelTrefoil 0 (coordinates v) (coordinates d)) :
    TrefoilHexagon ![A,U,point A U W Z v,W,Z,point A U W Z d] := by
  have bij := (frameMap_bijective_iff A U W Z 0).mpr span
  apply affine_transfer model (AffineEquiv.ofBijective bij)
  intro i
  exact cyc_frame A U W Z hv hd i

end
end Tame.Triangle

namespace Tame.Triangle
open Model Lift

/-- A criterion in the signed barycentric coordinates of the two
vertices outside the frame. -/
theorem coefficient_trefoil {A U V W Z D : Space} {v d : Coeff}
    (span : Submodule.span ℝ {U-A, W-A, Z-A} = ⊤) (hv : Normal v) (hd : Normal d)
    (order : Model.Ordered (cols v d)) (red : V = point A U W Z v)
    (blue : D = point A U W Z d) : TrefoilHexagon ![A,U,V,W,Z,D] := by
  rw [red, blue]
  apply points_of_model span hv hd
  apply ordered_trefoil zero_lt_one zero_lt_one
  rwa [coordinates_cols hv hd]

end Tame.Triangle
