module

public import Tame.ColumnCriterion
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Signed frame coordinates depend continuously on all five points

Use Cramer's rule on the three vectors based at A. The first coordinate
is negated and the middle two are exchanged to match the column order.
-/

namespace Tame.Triangle
open Filter Topology
noncomputable section

def det₃ (u w z : Space) : ℝ :=
  u 0 * (w 1 * z 2 - w 2 * z 1) -
  u 1 * (w 0 * z 2 - w 2 * z 0) +
  u 2 * (w 0 * z 1 - w 1 * z 0)

def coeff (A U W Z X : Space) : Coeff :=
  let u := U-A
  let w := W-A
  let z := Z-A
  let x := X-A
  let δ := det₃ u w z
  let a := det₃ x w z / δ
  let b := det₃ u x z / δ
  let c := det₃ u w x / δ
  (-a,c,b,a+c+b-1)

theorem coeff_normal (A U W Z X : Space) : Normal (coeff A U W Z X) := by
  simp only [Normal,coeff]
  ring

variable {A U W Z X : Space}

private theorem expand_three {u w z : Space}
    (span : Submodule.span ℝ {u,w,z} = ⊤) (x : Space) :
    ∃ a b c : ℝ, x = a • u + b • w + c • z := by
  have h : x ∈ Submodule.span ℝ {u,w,z} := by rw [span]; exact Submodule.mem_top
  obtain ⟨a,b,c,e⟩ := Submodule.mem_span_triple.mp h
  exact ⟨a,b,c,e.symm⟩

private theorem expand_det (u w z x y : Space) (a b c : ℝ) :
    det₃ (a • u + b • w + c • z) x y =
      a * det₃ u x y + b * det₃ w x y + c * det₃ z x y := by
  simp [det₃]
  ring

private theorem det_swap (u w z : Space) : det₃ u w z = -det₃ w u z := by
  unfold det₃
  ring

private theorem det_rotate (u w z : Space) : det₃ u w z = det₃ w z u := by
  unfold det₃
  ring

private theorem det_repeat (u w : Space) : det₃ u u w = 0 := by
  unfold det₃
  ring

set_option maxHeartbeats 800000 in
theorem det₃_ne {u w z : Space} (span : Submodule.span ℝ {u,w,z} = ⊤) :
    det₃ u w z ≠ 0 := by
  intro h
  have first (x) (hx : x ∈ ({u,w,z} : Set Space)) (y)
      (hy : y ∈ ({u,w,z} : Set Space)) (t)
      (ht : t ∈ ({u,w,z} : Set Space)) : det₃ x y t = 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy ht
    rcases hx with hx|hx|hx <;> subst x <;> rcases hy with hy|hy|hy <;> subst y <;>
      rcases ht with ht|ht|ht <;> subst t <;>
      simp only [det₃] at h ⊢ <;>
      (solve | ring | linear_combination h | linear_combination -h)
  have second (x y) (hy : y ∈ ({u,w,z} : Set Space)) (t)
      (ht : t ∈ ({u,w,z} : Set Space)) : det₃ x y t = 0 := by
    obtain ⟨a,b,c,rfl⟩ := expand_three span x
    rw [expand_det,first u (by simp) y hy t ht, first w (by simp) y hy t ht,
      first z (by simp) y hy t ht]
    simp
  have third (x y t) (ht : t ∈ ({u,w,z} : Set Space)) : det₃ x y t = 0 := by
    obtain ⟨a,b,c,rfl⟩ := expand_three span y
    rw [det_swap,expand_det,det_swap u,det_swap w,det_swap z,
      second x u (by simp) t ht,second x w (by simp) t ht,second x z (by simp) t ht]
    simp
  have all (x y t) : det₃ x y t = 0 := by
    obtain ⟨a,b,c,rfl⟩ := expand_three span t
    rw [← det_rotate _ x y,expand_det,det_rotate u,det_rotate w,det_rotate z,
      third x y u (by simp),third x y w (by simp),third x y z (by simp)]
    simp
  have e := all !₂[1,0,0] !₂[0,1,0] !₂[0,0,1]
  norm_num [det₃] at e


private theorem coeff_expand (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (a b c : ℝ) (he : X-A = a • (U-A) + b • (W-A) + c • (Z-A)) :
    coeff A U W Z X = (-a,c,b,a+c+b-1) := by
  have ne := det₃_ne span
  have e₁ : det₃ (X-A) (W-A) (Z-A) = a * det₃ (U-A) (W-A) (Z-A) := by
    rw [he]; simp [det₃]; ring
  have e₂ : det₃ (U-A) (X-A) (Z-A) = b * det₃ (U-A) (W-A) (Z-A) := by
    rw [he]; simp [det₃]; ring
  have e₃ : det₃ (U-A) (W-A) (X-A) = c * det₃ (U-A) (W-A) (Z-A) := by
    rw [he]; simp [det₃]; ring
  simp only [coeff,e₁,e₂,e₃,mul_div_cancel_right₀ _ ne]

theorem point_coeff (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤) :
    point A U W Z (coeff A U W Z X) = X := by
  obtain ⟨a,b,c,e⟩ := expand_three span (X-A)
  rw [coeff_expand span a b c e]
  simp only [point]
  calc
    _ = X-A + A := by rw [e]; module
    _ = X := sub_add_cancel _ _

theorem coeff_unique {r : Coeff} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hn : Normal r) (he : point A U W Z r = X) : coeff A U W Z X = r := by
  obtain ⟨u,z,w,a⟩ := r
  change -u + z + w - a = 1 at hn
  have eq : a = -u + z + w - 1 := by linarith
  subst a
  rw [coeff_expand span (-u) w z,neg_neg]
  rw [← he]
  simp only [point]
  module

private theorem tendsto_det₃ {α : Type*} {F : Filter α} {f g h : α → Space}
    {u w z : Space} (hf : Tendsto f F (𝓝 u)) (hg : Tendsto g F (𝓝 w))
    (hh : Tendsto h F (𝓝 z)) : Tendsto (fun x => det₃ (f x) (g x) (h x)) F (𝓝 (det₃ u w z)) := by
  have coord {k : α → Space} {t : Space} (hk : Tendsto k F (𝓝 t)) (i : Fin 3) :
      Tendsto (fun x => k x i) F (𝓝 (t i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto t).comp hk
  exact (((coord hf 0).mul (((coord hg 1).mul (coord hh 2)).sub
    ((coord hg 2).mul (coord hh 1)))).sub
    ((coord hf 1).mul (((coord hg 0).mul (coord hh 2)).sub
      ((coord hg 2).mul (coord hh 0))))).add
    ((coord hf 2).mul (((coord hg 0).mul (coord hh 1)).sub ((coord hg 1).mul (coord hh 0))))

theorem tendsto_coeff {α : Type*} {L : Filter α} {A' U' V' W' Z' : α → Space}
    {V : Space} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cw : Tendsto W' L (𝓝 W))
    (cz : Tendsto Z' L (𝓝 Z)) (cv : Tendsto V' L (𝓝 V)) :
    Tendsto (fun x => coeff (A' x) (U' x) (W' x) (Z' x) (V' x)) L (𝓝 (coeff A U W Z V)) := by
  have hu := cu.sub ca
  have hw := cw.sub ca
  have hz := cz.sub ca
  have hx := cv.sub ca
  have den := tendsto_det₃ hu hw hz
  have ne := det₃_ne span
  have a := (tendsto_det₃ hx hw hz).div den ne
  have b := (tendsto_det₃ hu hx hz).div den ne
  have c := (tendsto_det₃ hu hw hx).div den ne
  exact a.neg.prodMk_nhds (c.prodMk_nhds (b.prodMk_nhds (((a.add c).add b).sub_const 1)))

set_option maxHeartbeats 600000 in
theorem span_of_det₃_ne {u w z : Space} (ne : det₃ u w z ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_span_triple.mpr
  refine ⟨det₃ x w z / det₃ u w z, det₃ u x z / det₃ u w z, det₃ u w x / det₃ u w z, ?_⟩
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [det₃] <;> ring

theorem eventually_span (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤) :
    ∀ᶠ y : Space × Space × Space × Space in 𝓝 (A,U,W,Z),
      Submodule.span ℝ {y.2.1-y.1,y.2.2.1-y.1,y.2.2.2-y.1} = ⊤ := by
  have h := tendsto_id (x := 𝓝 (A,U,W,Z))
  have den := tendsto_det₃ (h.snd_nhds.fst_nhds.sub h.fst_nhds) (h.snd_nhds.snd_nhds.fst_nhds.sub h.fst_nhds)
    (h.snd_nhds.snd_nhds.snd_nhds.sub h.fst_nhds)
  exact (den.eventually_ne (det₃_ne span)).mono fun _ ne => span_of_det₃_ne ne

end
end Tame.Triangle

/-!
# Resolving a transverse triangle crossing

The line AD crosses WZ, and UV passes through the open triangle on
that intersection, Z and D. The signed coefficient of U records the
side of the plane AWZ. All six points may vary independently.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

variable {A U V W Z D : Space} {a z w C t l m : ℝ}

theorem value_of_point (H : Space →ₗ[ℝ] ℝ) (s : ℝ) {r : Coeff} (hn : Normal r) :
    H (point A U W Z r) - s = -r.1*(H U-s) + r.2.1*(H Z-s) +
      r.2.2.1*(H W-s) - r.2.2.2*(H A-s) := by
  simp only [point,map_add,map_sub,map_smul,smul_eq_mul]
  unfold Normal at hn
  linear_combination s * hn

theorem nom_eq (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hz : 0 < z) (hw : 0 < w) (sumd : z+w-a = 1) (sumv : -C+t+l+m = 1)
    (hd : D = z • Z + w • W - a • A)
    (hv : V = (-C) • U + t • D + l • Z + m • ((z/(z+w)) • Z + (w/(z+w)) • W)) :
    coeff A U W Z V = nomV a z w C t l m ∧ coeff A U W Z D = nomD a z w := by
  have mix : z/(z+w)+w/(z+w) = 1 := by rw [← add_div,div_self (by positivity)]
  constructor
  · apply coeff_unique span
    · simp only [Normal,nomV]
      linear_combination t * sumd + m * mix + sumv
    · rw [hv, hd]
      simp only [point,nomV]
      module
  · apply coeff_unique span
    · simpa [Normal,nomD] using sumd
    · simpa [point,nomD] using hd.symm

variable {α : Type*} {L : Filter α} {A' U' V' W' Z' D' : α → Space}

/-- Once the stated incidence holds at the limit, a single signed height
test certifies the knot type for every sufficiently close resolution. -/
theorem triangle_resolution (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 < t) (hl : 0 < l) (hm : 0 < m)
    (sumd : z+w-a = 1) (sumv : -C+t+l+m = 1)
    (hd : D = z • Z + w • W - a • A)
    (hv : V = (-C) • U + t • D + l • Z + m • ((z/(z+w)) • Z + (w/(z+w)) • W))
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cv : Tendsto V' L (𝓝 V))
    (cw : Tendsto W' L (𝓝 W)) (cz : Tendsto Z' L (𝓝 Z)) (cd : Tendsto D' L (𝓝 D)) :
    ∀ᶠ x in L, 0 < (coeff (A' x) (U' x) (W' x) (Z' x) (D' x)).2.2.1 ∧
      (0 < (coeff (A' x) (U' x) (W' x) (Z' x) (D' x)).1 →
        TrefoilHexagon ![A' x,U' x,V' x,W' x,Z' x,D' x]) := by
  obtain ⟨eqv,eqd⟩ := nom_eq span hz hw sumd sumv hd hv
  have vv := tendsto_coeff span ca cu cw cz cv
  have dd := tendsto_coeff span ca cu cw cz cd
  rw [eqv] at vv
  rw [eqd] at dd
  have frame := ca.prodMk_nhds (cu.prodMk_nhds (cw.prodMk_nhds cz))
  have ord := (vv.prodMk_nhds dd).eventually (triangle_order ha hz hw hC ht hl hm)
  filter_upwards [frame.eventually (eventually_span span),ord,
    dd.snd_nhds.snd_nhds.fst_nhds.eventually_const_lt hw] with x sp o p
  refine ⟨p, fun pos => ?_⟩
  exact coefficient_trefoil sp (coeff_normal _ _ _ _ _) (coeff_normal _ _ _ _ _) (o pos)
    (point_coeff sp).symm (point_coeff sp).symm

end
end Tame.Triangle

/-!
# Five planar contacts

The positive weights z,w,a encode T beyond the strict crossing of ET
and FG. The weights t,l,m put Q in the open triangle with corners T,
G and the crossing. No finiteness or regularity of contact is used.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

structure Marker (E Q F G T : Space) where
  a : ℝ
  z : ℝ
  w : ℝ
  t : ℝ
  l : ℝ
  m : ℝ
  ha : 0 < a
  hz : 0 < z
  hw : 0 < w
  ht : 0 < t
  hl : 0 < l
  hm : 0 < m
  sumd : z+w-a = 1
  sumq : t+l+m = 1
  tip : T = z • G + w • F - a • E
  inside : Q = t • T + l • G + m • ((z/(z+w)) • G + (w/(z+w)) • F)

variable {E Q F G T n U : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}

/-- A point away from the plane may replace the normal direction. -/
theorem frame_of_height (base : Submodule.span ℝ {n,F-E,G-E} = ⊤)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hu : H U ≠ s) :
    Submodule.span ℝ {U-E,F-E,G-E} = ⊤ := by
  have mem : U-E ∈ Submodule.span ℝ {n,F-E,G-E} := by rw [base]; exact Submodule.mem_top
  obtain ⟨c,b,d,e⟩ := Submodule.mem_span_triple.mp mem
  have hc : c ≠ 0 := by
    intro zero
    have h := congrArg H e
    simp [zero,he,hf,hg] at h
    exact hu (sub_eq_zero.mp (by simpa [eq_comm] using h))
  apply top_unique
  rw [← base]
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · apply Submodule.mem_span_triple.mpr
    refine ⟨c⁻¹,-(c⁻¹*b),-(c⁻¹*d),?_⟩
    rw [← e]
    calc
      _ = (c⁻¹*c) • x := by module
      _ = _ := by rw [inv_mul_cancel₀ hc,one_smul]
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)

end
end Tame.Triangle
