module
public import GeneralPosition

/-!
# Incidence and transversality consequences of the finite tests

The determinant with three common tails excludes a vertex in a plane
and separates opposite supporting lines. With two common tails it
gives a unique piercing of the plane, with opposite signs on either
side of the piercing. All conclusions apply to the same perturbed map.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set
noncomputable section

def alongLine (a b : R3) (t : ℝ) := a + t • (b-a)
def supportingLine (a b : R3) := range (alongLine a b)
def edge (a b : R3) := alongLine a b '' Icc 0 1
def supportingPlane (a b c : R3) : Set R3 :=
  {x | ∃ s t : ℝ, x = a + s • (b-a) + t • (c-a)}
def triangle (a b c : R3) : Set R3 :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ x = a + s • (b-a) + t • (c-a)}

theorem edge_subset_line (a b : R3) : edge a b ⊆ supportingLine a b :=
  image_subset_range _ _

theorem triangle_subset_plane (a b c : R3) : triangle a b c ⊆ supportingPlane a b c := by
  rintro x ⟨s,t,_,_,_,e⟩
  exact ⟨s,t,e⟩

/-- Cramer's vector identity, including the singular case. -/
theorem volume_resolve (u v w z : R3) :
    vol u v w • z = vol z v w • u + vol u z w • v + vol u v z • w := by
  apply Prod.ext
  · simp [vol]; ring
  apply Prod.ext <;> simp [vol] <;> ring

def side (a b c x : R3) := vol (b-a) (c-a) (x-a)

theorem plane_side {a b c x : R3} (h : x ∈ supportingPlane a b c) :
    side a b c x = 0 := by
  obtain ⟨s,t,rfl⟩ := h
  simp [side,vol]
  ring

theorem side_plane {a b c x w : R3} (h : vol (b-a) (c-a) w ≠ 0)
    (e : side a b c x = 0) : x ∈ supportingPlane a b c := by
  have z := volume_resolve (b-a) (c-a) w (x-a)
  rw [show vol (b-a) (c-a) (x-a) = 0 from e,zero_smul,add_zero] at z
  let d := vol (b-a) (c-a) w
  refine ⟨d⁻¹ * vol (x-a) (c-a) w,d⁻¹ * vol (b-a) (x-a) w,?_⟩
  rw [mul_smul,mul_smul,add_assoc,← smul_add,← z,inv_smul_smul₀ h,add_sub_cancel]

theorem line_side (a b c x y : R3) (t : ℝ) :
    side a b c (alongLine x y t) =
      side a b c x + t * vol (b-a) (c-a) (y-x) := by
  simp [side,alongLine,vol]
  ring

theorem opposite_lines {a b c d : R3} (h : vol (b-a) (c-a) (d-a) ≠ 0) :
    Disjoint (supportingLine a b) (supportingLine c d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,e⟩ ⟨t,rfl⟩
  have eq : a-c = t • (d-c) - s • (b-a) := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)
  have ev : vol (b-a) (c-a) (d-a) = vol (b-a) (d-c) (a-c) := by
    simp [vol]
    ring
  apply h
  rw [ev,eq]
  simp [vol]
  ring

/-- A nonzero direction determinant forces a unique intersection
of the entire supporting line with the entire supporting plane.
The sign switches strictly across it. -/
theorem line_plane_cross {a b c x y : R3} (h : vol (b-a) (c-a) (y-x) ≠ 0) :
    ∃ t : ℝ, (∀ s, alongLine x y s ∈ supportingPlane a b c ↔ s = t) ∧
      ∀ u v : ℝ, u < t → t < v →
      side a b c (alongLine x y u) * side a b c (alongLine x y v) < 0 := by
  let d := vol (b-a) (c-a) (y-x)
  let t := -side a b c x / d
  have eq : t * d = -side a b c x := div_mul_cancel₀ _ h
  have formula (s : ℝ) : side a b c (alongLine x y s) = (s-t) * d := by
    rw [line_side,sub_mul,eq,sub_neg_eq_add,add_comm]
  refine ⟨t,?_,?_⟩
  · intro s
    constructor
    · intro g
      have k := plane_side g
      rw [formula] at k
      exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right h)
    rintro rfl
    apply side_plane h
    rw [formula,sub_self,zero_mul]
  intro u v hu hv
  rw [formula,formula,mul_mul_mul_comm,← pow_two]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hv)) (sq_pos_of_ne_zero h)

variable {V : Type} {W : Set V} {p : V → R3}
namespace Generic

theorem vertex_plane (g : Generic W p) (e : Test W) (b : e.b = e.a) (c : e.c = e.a) :
    p e.k ∉ supportingPlane (p e.a) (p e.i) (p e.j) := by
  intro h
  apply g e
  rw [Test.value,b,c]
  exact plane_side h

theorem vertex_face (g : Generic W p) (e : Test W) (b : e.b = e.a) (c : e.c = e.a) :
    p e.k ∉ triangle (p e.a) (p e.i) (p e.j) :=
  fun h => g.vertex_plane e b c (triangle_subset_plane _ _ _ h)

theorem skew (g : Generic W p) (e : Test W) (b : e.b = e.a) (c : e.c = e.a) :
    Disjoint (supportingLine (p e.a) (p e.i)) (supportingLine (p e.j) (p e.k)) := by
  apply opposite_lines
  simpa only [Test.value,b,c] using g e

theorem edge_edge (g : Generic W p) (e : Test W) (b : e.b = e.a) (c : e.c = e.a) :
    Disjoint (edge (p e.a) (p e.i)) (edge (p e.j) (p e.k)) :=
  (g.skew e b c).mono (edge_subset_line _ _) (edge_subset_line _ _)

theorem transverse (g : Generic W p) (e : Test W) (b : e.b = e.a) :
    ∃ t : ℝ, (∀ s, alongLine (p e.c) (p e.k) s ∈
        supportingPlane (p e.a) (p e.i) (p e.j) ↔ s = t) ∧
      ∀ u v : ℝ, u < t → t < v →
      side (p e.a) (p e.i) (p e.j) (alongLine (p e.c) (p e.k) u) *
      side (p e.a) (p e.i) (p e.j) (alongLine (p e.c) (p e.k) v) < 0 := by
  apply line_plane_cross
  simpa only [Test.value,b] using g e

theorem edge_face (g : Generic W p) (e : Test W) (b : e.b = e.a) :
    (edge (p e.c) (p e.k) ∩ triangle (p e.a) (p e.i) (p e.j)).Subsingleton := by
  obtain ⟨t,eq,_⟩ := g.transverse e b
  rintro _ ⟨⟨s,_,rfl⟩,hs⟩ _ ⟨⟨r,_,rfl⟩,hr⟩
  rw [(eq s).mp (triangle_subset_plane _ _ _ hs),(eq r).mp (triangle_subset_plane _ _ _ hr)]


/-- With the edge base movable and distinct from the plane base,
an actual intersection is internal on both simplices. -/
theorem interior_piercing (g : Generic W p) (e : Test W)
    (wc : e.c ∈ W) (ca : e.c ≠ e.a) {z : R3}
    (hz : z ∈ edge (p e.c) (p e.k) ∩ triangle (p e.a) (p e.i) (p e.j)) :
    ∃ t u v : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ 0 < u ∧ 0 < v ∧ u+v < 1 ∧
      z = alongLine (p e.c) (p e.k) t ∧
      z = p e.a + u • (p e.i-p e.a) + v • (p e.j-p e.a) := by
  have x : p e.c ∉ triangle (p e.a) (p e.i) (p e.j) := by
    have h : e.a ≠ e.i ∧ e.a ≠ e.j ∧ e.a ≠ e.c := ⟨e.fa.1,e.fa.2.1,ca.symm⟩
    exact g.vertex_face
      ⟨e.i,e.j,e.c,e.a,e.a,e.a,e.wi,e.wj,wc,e.ij,e.fc.1.symm,e.fc.2.1.symm,h,h,h⟩ rfl rfl
  have y : p e.k ∉ triangle (p e.a) (p e.i) (p e.j) :=
    g.vertex_face {e with b := e.a, c := e.a, fb := e.fa, fc := e.fa} rfl rfl
  have ai : Disjoint (supportingLine (p e.a) (p e.i)) (supportingLine (p e.c) (p e.k)) := by
    have h : e.a ≠ e.i ∧ e.a ≠ e.c ∧ e.a ≠ e.k := ⟨e.fa.1,ca.symm,e.fa.2.2⟩
    exact g.skew
      ⟨e.i,e.c,e.k,e.a,e.a,e.a,e.wi,wc,e.wk,e.fc.1.symm,e.ik,e.fc.2.2,h,h,h⟩ rfl rfl
  have aj : Disjoint (supportingLine (p e.a) (p e.j)) (supportingLine (p e.c) (p e.k)) := by
    have h : e.a ≠ e.j ∧ e.a ≠ e.c ∧ e.a ≠ e.k := ⟨e.fa.2.1,ca.symm,e.fa.2.2⟩
    exact g.skew
      ⟨e.j,e.c,e.k,e.a,e.a,e.a,e.wj,wc,e.wk,e.fc.2.1.symm,e.jk,e.fc.2.2,h,h,h⟩ rfl rfl
  have ij : Disjoint (supportingLine (p e.c) (p e.k)) (supportingLine (p e.i) (p e.j)) := by
    have h : e.c ≠ e.k ∧ e.c ≠ e.i ∧ e.c ≠ e.j := ⟨e.fc.2.2,e.fc.1,e.fc.2.1⟩
    exact g.skew
      ⟨e.k,e.i,e.j,e.c,e.c,e.c,e.wk,e.wi,e.wj,e.ik.symm,e.jk.symm,e.ij,h,h,h⟩ rfl rfl
  obtain ⟨t,ht,et⟩ := hz.1
  obtain ⟨u,v,hu,hv,hs,eq⟩ := hz.2
  have line := edge_subset_line _ _ hz.1
  refine ⟨t,u,v,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,hu.lt_of_ne ?_,hv.lt_of_ne ?_,
    hs.lt_of_ne ?_,et.symm,eq⟩
  · intro h
    rw [← h,alongLine,zero_smul,add_zero] at et
    exact x (et.symm ▸ hz.2)
  · intro h
    rw [h,alongLine,one_smul,add_sub_cancel] at et
    exact y (et.symm ▸ hz.2)
  · intro h
    rw [← h,zero_smul,add_zero] at eq
    exact Set.disjoint_left.mp aj ⟨v,eq.symm⟩ line
  · intro h
    rw [← h,zero_smul,add_zero] at eq
    exact Set.disjoint_left.mp ai ⟨u,eq.symm⟩ line
  intro h
  apply Set.disjoint_left.mp ij line
  refine ⟨v,?_⟩
  rw [eq,show u = 1-v by linarith,alongLine]
  module

theorem opposite_sides (g : Generic W p) (e : Test W)
    (wc : e.c ∈ W) (ca : e.c ≠ e.a) {z : R3}
    (hz : z ∈ edge (p e.c) (p e.k) ∩ triangle (p e.a) (p e.i) (p e.j)) :
    side (p e.a) (p e.i) (p e.j) (p e.c) * side (p e.a) (p e.i) (p e.j) (p e.k) < 0 := by
  obtain ⟨t,_,_,ht,_,_,_,et,_⟩ := g.interior_piercing e wc ca hz
  obtain ⟨r,h,sign⟩ := g.transverse {e with b := e.a, fb := e.fa} rfl
  have m : t = r := (h t).mp (by rw [← et]; exact triangle_subset_plane _ _ _ hz.2)
  subst r
  simpa [alongLine] using sign 0 1 ht.1 ht.2

end Generic

theorem volume_coordinates {U V W X : R3} {s t r : ℝ}
    (eq : X = s • U + t • V - r • W) (h : vol U V W ≠ 0) :
    vol X V W / vol U V W = s ∧ vol U X W / vol U V W = t ∧
      -(vol U V X / vol U V W) = r := by
  rw [eq,div_eq_iff h,div_eq_iff h,← neg_div,div_eq_iff h]
  constructor
  · simp [vol]; ring
  constructor <;> simp [vol] <;> ring

theorem volume_pierce {a b c x y : R3} (h : vol (b-a) (c-a) (y-x) ≠ 0)
    {s t r : ℝ}
    (eq : vol (x-a) (c-a) (y-x) / vol (b-a) (c-a) (y-x) = s ∧
      vol (b-a) (x-a) (y-x) / vol (b-a) (c-a) (y-x) = t ∧
      -(vol (b-a) (c-a) (x-a) / vol (b-a) (c-a) (y-x)) = r)
    (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    (edge x y ∩ triangle a b c).Nonempty := by
  refine ⟨alongLine x y r,⟨r,⟨hr.1.le,hr.2.le⟩,rfl⟩,s,t,hs.le,ht.le,hst.le,?_⟩
  have e := congrArg (fun z : R3 => (vol (b-a) (c-a) (y-x))⁻¹ • z)
    (volume_resolve (b-a) (c-a) (y-x) (x-a))
  rw [inv_smul_smul₀ h,smul_add,smul_add,← mul_smul,← mul_smul,← mul_smul,
    ← div_eq_inv_mul,← div_eq_inv_mul,← div_eq_inv_mul,eq.1,eq.2.1,
    neg_eq_iff_eq_neg.mp eq.2.2] at e
  unfold alongLine
  calc
    x + r • (y-x) = a + (x-a) + r • (y-x) := by module
    _ = a + s • (b-a) + t • (c-a) := by rw [e]; module

open Filter Topology

/-- A crossing persists throughout some open neighborhood of the
vertex assignment. Neither edge endpoint nor any side of the triangle
can be the location of a first-order grazing contact. -/
theorem Generic.piercing_stable (g : Generic W p) (e : Test W)
    (wc : e.c ∈ W) (ca : e.c ≠ e.a)
    (hit : (edge (p e.c) (p e.k) ∩ triangle (p e.a) (p e.i) (p e.j)).Nonempty) :
    ∀ᶠ q in 𝓝 p, (edge (q e.c) (q e.k) ∩ triangle (q e.a) (q e.i) (q e.j)).Nonempty := by
  obtain ⟨z,hz⟩ := hit
  obtain ⟨r,s,t,hr,hs,ht,hst,er,est⟩ := g.interior_piercing e wc ca hz
  let u := fun q : V → R3 => q e.i - q e.a
  let v := fun q : V → R3 => q e.j - q e.a
  let w := fun q : V → R3 => q e.k - q e.c
  let x := fun q : V → R3 => q e.c - q e.a
  let d := fun q => vol (u q) (v q) (w q)
  have hd : d p ≠ 0 := g {e with b := e.a,fb := e.fa}
  have he : x p = s • u p + t • v p - r • w p := by
    change p e.c - p e.a = s • (p e.i - p e.a) + t • (p e.j - p e.a) - r • (p e.k - p e.c)
    rw [sub_eq_iff_eq_add]
    calc
      p e.c = z - r • (p e.k - p e.c) := by rw [er,alongLine,add_sub_cancel_right]
      _ = _ := by rw [est]; module
  obtain ⟨es,et,ei⟩ := volume_coordinates he hd
  have cu : Continuous u := (continuous_apply _).sub (continuous_apply _)
  have cv : Continuous v := (continuous_apply _).sub (continuous_apply _)
  have cw : Continuous w := (continuous_apply _).sub (continuous_apply _)
  have cx : Continuous x := (continuous_apply _).sub (continuous_apply _)
  have cd : Continuous d := vol_cont cu cv cw
  let S := fun q => vol (x q) (v q) (w q) / d q
  let T := fun q => vol (u q) (x q) (w q) / d q
  let R := fun q => -(vol (u q) (v q) (x q) / d q)
  have cs : ContinuousAt S p := (vol_cont cx cv cw).continuousAt.div cd.continuousAt hd
  have ct : ContinuousAt T p := (vol_cont cu cx cw).continuousAt.div cd.continuousAt hd
  have cr : ContinuousAt R p := ((vol_cont cu cv cx).continuousAt.div cd.continuousAt hd).neg
  change S p = s at es
  change T p = t at et
  change R p = r at ei
  subst s t r
  have de := (isOpen_ne_fun cd (continuous_const (y := (0:ℝ)))).mem_nhds hd
  filter_upwards [de,cs (Ioi_mem_nhds hs),ct (Ioi_mem_nhds ht),
    (cs.add ct) (Iio_mem_nhds hst),cr (Ioo_mem_nhds hr.1 hr.2)] with q hq a b c f
  exact volume_pierce (s := S q) (t := T q) (r := R q) hq ⟨rfl,rfl,rfl⟩ a b c f
end
end WeakSakuma.Position
end
