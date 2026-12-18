module

public import Tame.Departure

@[expose] public section

/-!
# Moving one of three collinear fixed vertices

Keep a nonsingular lift with heights z, zero over two fixed points.
Let F be an affine function vanishing on the line of fixed points and
constant in the normal direction. If the third point moves to X in the
plane, the new height F(P) − F(X) z / zₖ is zero at all three fixed points.
This is an invertible affine change whenever X is off the line. The new
heights at the active points tend to their prescribed signed values.
-/

namespace Tame.Lift
open Model Filter Topology
noncomputable section

private theorem affine_add (F : Space →ᵃ[ℝ] ℝ) (p n : Space) (c : ℝ) :
    F (p + c • n) = F p + c * F.linear n := by
  rw [add_comm, ← vadd_eq_add, F.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]

/-- A change of height over the plane H = a, keeping planar coordinates. -/
theorem change_height (F : Space →ᵃ[ℝ] ℝ) {n : Space} (hf : F.linear n = 0)
    {H : Space →ₗ[ℝ] ℝ} {a r : ℝ} (hn : H n = 1) (hr : r ≠ 0) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∀ P : Space, H P = a → ∀ s : ℝ,
      e (P + s • n) = P + (F P + r * s) • n := by
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n
  let g := (AffineMap.id ℝ Space) + L.toAffineMap.comp F
  have eq (p : Space) : g p = p + (F p) • n := rfl
  have fixed (p : Space) : F (g p) = F p := by
    rw [eq,affine_add,hf,mul_zero,add_zero]
  have inj : Function.Injective g := by
    intro x y e
    have hxy : F x = F y := by rw [← fixed x, e, fixed]
    rw [eq,eq,hxy] at e
    exact add_right_cancel e
  have sur : Function.Surjective g := by
    intro x
    refine ⟨x + (- F x) • n, ?_⟩
    rw [eq,affine_add,hf,mul_zero,add_zero,neg_smul]
    abel
  let D := Realization.dilation H a n hn r hr
  refine ⟨D.trans (AffineEquiv.ofBijective (φ := g) ⟨inj,sur⟩),?_⟩
  intro P hp s
  have ds : D (P + s • n) = P + (r*s) • n := by
    change P + s • n + ((r-1)*(H (P + s • n) - a)) • n = _
    rw [map_add,map_smul,smul_eq_mul,hp,hn]
    module
  change g (D (P + s • n)) = _
  rw [ds,eq,affine_add,hf,mul_zero,add_zero]
  module

private theorem sign_trans {x y z : ℝ} (xy : 0 < x*y) (yz : 0 < y*z) : 0 < x*z := by
  rcases (mul_pos_iff.mp xy) with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact mul_pos hx (pos_of_mul_pos_right yz hy.le)
  · rcases mul_pos_iff.mp yz with ⟨h,_⟩|⟨_,hz⟩
    · exact (not_lt_of_ge hy.le h).elim
    · exact mul_pos_of_neg_of_neg hx hz

/-- One point may leave the line inside the plane. Only the signs at the
other points with nonzero F values are needed on the original curve. -/
theorem move_in_plane (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space)
    (hn : H n = 1) (plane : ∀ i, H (K.curve (t i)) = a)
    (F : Space →ᵃ[ℝ] ℝ) (hf : F.linear n = 0) (z : Fin 6 → ℝ)
    (base : TrefoilHexagon (fun i => K.curve (t i) + z i • n))
    (m : Fin 6) (nonzero : z m ≠ 0) (at_m : F (K.curve (t m)) = 0)
    (fixed : ∀ i, i ≠ m → F (K.curve (t i)) = 0 → z i = 0)
    (sides : ∀ i, F (K.curve (t i)) ≠ 0 →
      ∃ᶠ s in 𝓝 (t i), 0 < (H (K.curve s) - a) * F (K.curve (t i)))
    (movable : ∃ᶠ x in 𝓝 (t m), H (K.curve x) = a ∧ F (K.curve x) ≠ 0) :
    HasTrefoilHexagon K := by
  let u (x : ℝ) (i : Fin 6) := if i = m then x else t i
  have cu : Continuous u := continuous_pi fun i => by
    by_cases h : i = m
    · simp only [u,h,if_true]
      exact continuous_id
    · simpa only [u,h,if_false] using (continuous_const : Continuous (fun _ : ℝ => t i))
  have ub : u (t m) = t := by funext i; by_cases e : i = m <;> simp [u,e]
  have order : ∀ᶠ x in 𝓝 (t m), StrictMono (u x) ∧ u x 5 < u x 0 + 1 := by
    have lim : Tendsto u (𝓝 (t m)) (𝓝 t) := by
      simpa only [ub] using (cu.continuousAt (x := t m)).tendsto
    exact lim.eventually (Realization.stable_times ord width)
  let W (x : ℝ) (i : Fin 6) := K.curve (u x i) + z i • n
  have cw : Continuous W := continuous_pi fun i =>
    (K.continuous.comp ((continuous_apply i).comp cu)).add continuous_const
  have tre : ∀ᶠ x in 𝓝 (t m), TrefoilHexagon (W x) := by
    have init : TrefoilHexagon (W (t m)) := by simpa only [W,ub] using base
    exact cw.continuousAt.eventually init.stable
  let c (x : ℝ) := - F (K.curve x) / z m
  have cont : Continuous c := by
    have cf : Continuous F := F.continuous_of_finiteDimensional
    exact (cf.comp K.continuous).neg.div_const _
  have zero : c (t m) = 0 := by simp [c,at_m]
  let h (x : ℝ) (i : Fin 6) := F (K.curve (u x i)) + c x * z i
  have signs : ∀ᶠ x in 𝓝 (t m), ∀ i, F (K.curve (t i)) ≠ 0 →
      0 < F (K.curve (t i)) * h x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases nz : F (K.curve (t i)) ≠ 0
    · have cf : Continuous F := F.continuous_of_finiteDimensional
      have ch : Continuous (fun x => F (K.curve (t i)) * h x i) :=
        continuous_const.mul ((cf.comp (K.continuous.comp ((continuous_apply i).comp cu))).add
          (cont.mul continuous_const))
      have hpos : 0 < F (K.curve (t i)) * h (t m) i := by
        simpa only [h,ub,zero,zero_mul,add_zero,sq] using sq_pos_of_ne_zero nz
      exact (continuousAt_const.eventually_lt ch.continuousAt hpos).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ he => (nz he).elim
  obtain ⟨x,⟨hx,ne⟩,⟨ord',width'⟩,lift,sg⟩ :=
    (movable.and_eventually (order.and (tre.and signs))).exists
  have hp (i) : H (K.curve (u x i)) = a := by
    by_cases e : i = m <;> simp [u,e,hx,plane]
  have active (i) (hi : h x i ≠ 0) : i ≠ m := by
    intro e
    subst i
    apply hi
    simp only [h,u,if_true,c]
    rw [div_mul_cancel₀ _ nonzero, add_neg_cancel]
  apply Realization.realize_lift K (u x) ord' width' H a n hn hp (h x)
  · intro i hi
    have im := active i hi
    have ni : F (K.curve (t i)) ≠ 0 := by
      intro e
      apply hi
      simp only [h,u,if_neg im,e,fixed i im e,mul_zero,add_zero]
    rw [show u x i = t i from if_neg im]
    exact (sides i ni).mono (fun _ hs => sign_trans hs (sg i ni))
  · obtain ⟨E,e⟩ := change_height (a := a) F hf hn
      (show c x ≠ 0 from div_ne_zero (neg_ne_zero.mpr ne) nonzero)
    have eq : E ∘ W x = fun i => K.curve (u x i) + h x i • n := by
      funext i
      exact e _ (hp i) (z i)
    rw [← eq]
    exact lift.affine E

namespace Record
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- The line determined by two vertices, written in coordinates based at i. -/
def Axis (i j : Fin 6) := Submodule.span ℝ {R.P j - R.P i}

theorem plane_coordinates {i j u : Fin 6} (span : Transverse R.P R.n i j u)
    {P : Space} (hp : R.H P = R.a) :
    ∃ α β : ℝ, α • (R.P j - R.P i) + β • (R.P u - R.P i) = P - R.P i := by
  have mem : P - R.P i ∈ Submodule.span ℝ {R.n, R.P j - R.P i, R.P u - R.P i} := by
    unfold Transverse at span
    rw [Set.pair_comm (R.P u - R.P i) R.n, Set.insert_comm (R.P j - R.P i) R.n] at span
    rw [span]; exact Submodule.mem_top
  obtain ⟨c,X,hX,e⟩ := Submodule.mem_span_insert.mp mem
  obtain ⟨α,β,he⟩ := Submodule.mem_span_pair.mp hX
  have zero : c = 0 := by
    rw [← he] at e
    have eq := congrArg R.H e
    simpa [hp,R.unit,R.plane] using eq.symm
  rw [zero,zero_smul,zero_add] at e
  exact ⟨α,β,he.trans e.symm⟩

theorem on_axis_of_failure {i j u k : Fin 6} (span : Transverse R.P R.n i j u)
    (fail : ¬ Transverse R.P R.n i j k) : R.P k - R.P i ∈ R.Axis i j := by
  obtain ⟨α,β,e⟩ := R.plane_coordinates span (R.plane k)
  by_cases zero : β = 0
  · rw [zero,zero_smul,add_zero] at e
    exact Submodule.mem_span_singleton.mpr ⟨α,e⟩
  exfalso
  apply fail
  let M := Submodule.span ℝ {R.P j - R.P i, R.P k - R.P i, R.n}
  have jmem : R.P j - R.P i ∈ M := Submodule.subset_span (by simp)
  have kmem : R.P k - R.P i ∈ M := Submodule.subset_span (by simp)
  have nmem : R.n ∈ M := Submodule.subset_span (by simp)
  have umem : R.P u - R.P i ∈ M := by
    apply (M.smul_mem_iff zero).mp
    rw [← e] at kmem
    exact (M.add_mem_iff_right (M.smul_mem α jmem)).mp kmem
  change M = ⊤
  apply top_unique
  unfold Transverse at span
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨jmem,Set.insert_subset_iff.mpr
    ⟨umem,Set.singleton_subset_iff.mpr nmem⟩⟩)

/-- On the record plane the zeros of F form precisely the line through i,j. -/
theorem axis_iff {i j u : Fin 6} (span : Transverse R.P R.n i j u)
    (F : Space →ᵃ[ℝ] ℝ) (fi : F (R.P i) = 0) (fj : F (R.P j) = 0) (fu : F (R.P u) ≠ 0)
    {P : Space} (hp : R.H P = R.a) : P - R.P i ∈ R.Axis i j ↔ F P = 0 := by
  have eval (X) : F.linear (X - R.P i) = F X := by
    simpa only [vsub_eq_sub,fi,sub_zero] using F.linearMap_vsub X (R.P i)
  constructor
  · intro mem
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp mem
    have eq := congrArg F.linear e
    rw [map_smul,eval,eval,fj,smul_zero] at eq
    exact eq.symm
  · intro e
    obtain ⟨α,β,coord⟩ := R.plane_coordinates span hp
    have eq := congrArg F.linear coord
    rw [map_add,map_smul,map_smul,eval,eval,eval,fj,smul_zero,zero_add,smul_eq_mul,e] at eq
    rw [(mul_eq_zero.mp eq).resolve_right fu,zero_smul,add_zero] at coord
    exact Submodule.mem_span_singleton.mpr ⟨α,coord⟩

/-- Choose a genuine lift and a vertical-invariant functional representing
the signed dependence. The lift needs extra heights only at k,y,z. -/
theorem planar_completion (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (fail : ¬ Transverse R.P R.n i j k) :
    ∃ (F : Space →ᵃ[ℝ] ℝ) (g : Fin 6 → ℝ), F.linear R.n = 0 ∧
      (∀ r, F (R.P r) = D.height r) ∧ g k ≠ 0 ∧
      (∀ r, r ≠ k → D.height r = 0 → g r = 0) ∧
      (∀ X, R.H X = R.a → (X - R.P i ∈ R.Axis i j ↔ F X = 0)) ∧
      TrefoilHexagon (fun r => K.curve (R.t r) + g (cyclicIndex r) • R.n) := by
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have ny (r) (h : D.height r = 0) : r ≠ y := by rintro rfl; exact D.ne_v h
  have nz (r) (h : D.height r = 0) : r ≠ z := by rintro rfl; exact D.ne_w h
  have span := R.spanExchange hb hd sec rank i j k u ij ik (nu i hi) jk (nu j hj) (nu k hk) fail
  obtain ⟨_,_,dep⟩ := choose_signs sec (ny k hk) (nz k hk) D.vw (fun _ => 0)
  let B := Classical.choice dep
  have off (r) (rk : r ≠ k) (h : D.height r = 0) : B.height r = 0 :=
    B.support r rk (ny r h) (nz r h)
  have bi := off i ik hi
  have bj := off j jk hj
  have bu := B.support u (nu k hk).symm D.uv D.uw
  obtain ⟨e,he⟩ := of_kernel hb hd B.kernel R.f R.n R.projection bi bj bu B.ne_u span
    (span.inPlane R.unit R.plane k)
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd D.kernel
  let F := a.comp e.symm.toAffineMap
  have eq (r) : F (R.P r + B.height r • R.n) = D.height r := by
    rw [← he]
    change a (e.symm (e _)) = _
    rw [e.symm_apply_apply,ha]
  have fi : F (R.P i) = 0 := by simpa only [bi,hi,zero_smul,add_zero] using eq i
  have fj : F (R.P j) = 0 := by simpa only [bj,hj,zero_smul,add_zero] using eq j
  have fu : F (R.P u) ≠ 0 := by
    have v := eq u
    rw [bu,zero_smul,add_zero] at v
    exact v.symm ▸ D.ne_u
  have axis (X) (h : R.H X = R.a) := R.axis_iff span F fi fj fu h
  have fk := (axis _ (R.plane k)).mp (R.on_axis_of_failure span fail)
  have fn : F.linear R.n = 0 := by
    have v := eq k
    rw [affine_add,fk,zero_add,hk] at v
    exact (mul_eq_zero.mp v).resolve_left B.ne_u
  have values (r) : F (R.P r) = D.height r := by
    simpa only [affine_add,fn,mul_zero,add_zero] using eq r
  refine ⟨F,B.height,fn,values,B.ne_u,off,axis,?_⟩
  unfold ModelTrefoil at model
  simpa only [Function.comp_def,he,R.at_time] using model.affine e

/-- A single planar escape from the fixed line suffices, including
arbitrarily recurrent departures and returns. -/
theorem of_planar_escape (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {i j : Fin 6} (m : Fin 6) (ij : i ≠ j) (ik : i ≠ cyclicIndex m) (jk : j ≠ cyclicIndex m)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height (cyclicIndex m) = 0)
    (fail : ¬ Transverse R.P R.n i j (cyclicIndex m))
    (move : ∃ᶠ x in 𝓝 (R.t m), R.H (K.curve x) = R.a ∧ K.curve x - R.P i ∉ R.Axis i j) :
    HasTrefoilHexagon K := by
  obtain ⟨F,g,fn,val,nonzero,off,axis,base⟩ :=
    R.planar_completion model hb hd sec rank D ij ik jk hi hj hk fail
  have he (r) : F (K.curve (R.t r)) = D.height (cyclicIndex r) := by
    rw [← R.at_time,val]
  refine move_in_plane K R.t R.ord R.width R.H R.a R.n R.unit
    (fun r => by rw [← R.at_time]; exact R.plane _) F fn (g ∘ cyclicIndex) base m
    nonzero ((he m).trans hk) ?_ ?_ ?_
  · intro r ne eq
    exact off _ (cyclicIndex_bijective.1.ne ne) ((he r).symm.trans eq)
  · intro r ne
    rw [he] at ne ⊢
    obtain ⟨c,hc,e⟩ := D.same_sign _ ne
    apply (sides _ ne r rfl).mono
    intro x hx
    rw [e,mul_left_comm]
    exact mul_pos hc hx
  · exact move.mono (fun x h => ⟨h.1,fun f => h.2 ((axis _ h.1).mpr f)⟩)
end Record

end
end Tame.Lift
