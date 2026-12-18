module

public import Tame.Slide

@[expose] public section

/-!
# The signed-column lemma by a maximal straight motion

A kernel vector supported on the three fixed labels gives simultaneous
motions along a line. Its overall sign is chosen to keep two labels
separated. The third, in another component, cannot meet either of them.
The new six points still arise by affine projection, so straightness applies
again at a farthest position and forces a strictly farther position.
-/

namespace Tame.Lift.Record
open Model Set Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

private theorem rates (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ (c : Fin 6 → ℝ) (a : Space →ᵃ[ℝ] ℝ), c i ≤ c j ∧
      (∀ r, a (modelSpaceVertex p v w r) = c r) ∧
      ∀ r, c r ≠ 0 ↔ r = i ∨ r = j ∨ r = k := by
  obtain ⟨_,_,dep⟩ := choose_signs sec ij ik jk (fun _ => 0)
  let B := Classical.choice dep
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd B.kernel
  let ξ : ℝ := if B.height i ≤ B.height j then 1 else -1
  have ne : ξ ≠ 0 := by unfold ξ; split <;> norm_num
  refine ⟨fun r => ξ * B.height r,ξ • a,?_,?_,?_⟩
  · dsimp [ξ]; split <;> linarith
  · intro r
    change ξ * a _ = _
    rw [ha]
  · intro r
    rw [Ne, mul_eq_zero, or_iff_right ne]
    constructor
    · intro h
      by_contra! bad
      exact h (B.support r bad.1 bad.2.1 bad.2.2)
    · rintro (rfl|rfl|rfl)
      · exact B.ne_u
      · exact B.ne_v
      · exact B.ne_w

private theorem complement {sg : Fin 6 → ℝ} {u y z : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0) (r : Fin 6) :
    D.height r = 0 ↔ r = i ∨ r = j ∨ r = k := by
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have ny (r) (h : D.height r = 0) : r ≠ y := by rintro rfl; exact D.ne_v h
  have nz (r) (h : D.height r = 0) : r ≠ z := by rintro rfl; exact D.ne_w h
  have eq : ({i,j,k,u,y,z} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [ij,ik,jk,nu i hi,nu j hj,nu k hk,ny i hi,ny j hj,ny k hk,
      nz i hi,nz j hj,nz k hk,D.uv,D.uw,D.vw]
  constructor
  · intro h
    have mem : r ∈ ({i,j,k,u,y,z} : Finset (Fin 6)) := eq.symm ▸ Finset.mem_univ r
    simpa [nu r h,ny r h,nz r h] using mem
  · rintro (rfl|rfl|rfl) <;> assumption

private theorem moving_span {Q : Fin 6 → Space} {i j u : Fin 6}
    (span : Transverse R.P R.n i j u)
    {a b : ℝ} (ha : a ≠ 0)
    (hj : Q j - Q i = a • (R.P j - R.P i))
    (hu : R.P u - R.P i = Q u - Q i + b • (R.P j - R.P i)) :
    Transverse Q R.n i j u := by
  let M := Submodule.span ℝ {Q j - Q i,Q u - Q i,R.n}
  have jmem : R.P j - R.P i ∈ M := by
    apply (M.smul_mem_iff ha).mp
    rw [← hj]; exact Submodule.subset_span (by simp)
  have umem : R.P u - R.P i ∈ M := by
    rw [hu]
    exact M.add_mem (Submodule.subset_span (by simp)) (M.smul_mem b jmem)
  have nmem : R.n ∈ M := Submodule.subset_span (by simp)
  change M = ⊤
  apply top_unique
  unfold Transverse at span
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨jmem,Set.insert_subset_iff.mpr
    ⟨umem,Set.singleton_subset_iff.mpr nmem⟩⟩)

private theorem distinct_moving {Q : Fin 6 → Space} {i j k : Fin 6}
    (pair : Q i ≠ Q j)
    (isolated : connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P j))
    (keep : ∀ r, r = i ∨ r = j ∨ r = k →
      Q r ∈ connectedComponentIn (R.lineSection i j) (R.P r)) :
    InjOn Q {r | r = i ∨ r = j ∨ r = k} := by
  have ki : Q k ≠ Q i := by
    intro e
    apply isolated.1
    rw [connectedComponentIn_eq (keep k (by simp)),connectedComponentIn_eq (keep i (by simp)),e]
  have kj : Q k ≠ Q j := by
    intro e
    apply isolated.2
    rw [connectedComponentIn_eq (keep k (by simp)),connectedComponentIn_eq (keep j (by simp)),e]
  rintro r hr s hs e
  rcases hr with h|h|h <;> subst r <;> rcases hs with a|a|a <;> subst s <;> try rfl
  · exact (pair e).elim
  · exact (ki e.symm).elim
  · exact (pair e.symm).elim
  · exact (kj e.symm).elim
  · exact (ki e).elim
  · exact (kj e).elim

private theorem near_on_axis (S : Record K p v w)
    (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : S.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → S.Offers r (sg r)) (no : ¬ HasTrefoilHexagon K)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (axis : ∀ r, D.height r = 0 → S.P r - R.P i ∈ R.Axis i j)
    (m : Fin 6) (hm : D.height (cyclicIndex m) = 0) :
    ∀ᶠ a in 𝓝 (S.t m), K.curve a ∈ R.lineSection i j ∧
      K.curve a - K.curve (S.t m) ∈ R.Axis i j := by
  have aux (r s : Fin 6) (rs : r ≠ s) (rm : r ≠ cyclicIndex m) (sm : s ≠ cyclicIndex m)
      (hr : D.height r = 0) (hs : D.height s = 0) :
      ∀ᶠ a in 𝓝 (S.t m), K.curve a - R.P i ∈ R.Axis i j := by
    filter_upwards [S.straight_near_fixed model hb hd sec rank D sides no m rs rm sm hr hs hm]
      with a ha
    have dir : S.P s - S.P r ∈ R.Axis i j := by
      simpa using (R.Axis i j).sub_mem (axis s hs) (axis r hr)
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp ha
    have h := (R.Axis i j).smul_mem c dir
    rw [e] at h
    simpa using (R.Axis i j).add_mem h (axis r hr)
  have ev : ∀ᶠ a in 𝓝 (S.t m), K.curve a - R.P i ∈ R.Axis i j := by
    by_cases e : i = cyclicIndex m
    · exact aux j k jk (e ▸ ij.symm) (e ▸ ik.symm) hj hk
    by_cases f : j = cyclicIndex m
    · exact aux i k ik e (f ▸ jk.symm) hi hk
    exact aux i j ij e f hi hj
  filter_upwards [ev] with a ha
  refine ⟨⟨⟨a,rfl⟩,ha⟩,?_⟩
  rw [← S.at_time]
  simpa using (R.Axis i j).sub_mem ha (axis _ hm)

/-- The signed-column lemma with the isolated fixed label named explicitly. -/
theorem signed_columns (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (isolated : connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P j)) : HasTrefoilHexagon K := by
  by_contra no
  have fail := R.fixed_collinear model hb hd D sides no hi hj hk
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have span := R.spanExchange hb hd sec rank i j k u ij ik (nu i hi) jk (nu j hj) (nu k hk) fail
  obtain ⟨F,_,_,hf,_,_,ax,_⟩ :=
    R.planar_completion model hb hd sec rank D ij ik jk hi hj hk fail
  have axis (r) : R.P r - R.P i ∈ R.Axis i j ↔ D.height r = 0 := by
    rw [ax _ (R.plane r),hf]
  let V := R.P j - R.P i
  have nv : V ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
  obtain ⟨c,a,le,ae,ce⟩ := rates hb hd sec ij ik jk
  have mv (r) : c r ≠ 0 ↔ D.height r = 0 :=
    (ce r).trans (complement D ij ik jk hi hj hk r).symm
  have rest (r) (hr : D.height r ≠ 0) : c r = 0 := by
    by_contra h
    exact hr ((mv r).mp h)
  obtain ⟨l,el⟩ := cyclicIndex_bijective.2 u
  obtain ⟨m,em⟩ := cyclicIndex_bijective.2 i
  have initial (r) (h : (c ∘ cyclicIndex) r ≠ 0) : K.curve (R.t r) ∈ R.lineSection i j := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [← R.at_time]
    exact (axis _).mpr ((mv _).mp h)
  have fixed : (c ∘ cyclicIndex) l = 0 := by rw [Function.comp_apply,el]; exact rest _ D.ne_u
  have moves : (c ∘ cyclicIndex) m ≠ 0 := by rw [Function.comp_apply,em]; exact (mv _).mpr hi
  obtain ⟨x,q,s,maxq⟩ := Slide.maximum R.ord R.width nv (R.closed_lineSection i j) initial fixed moves
  let Q (r) := R.P r + (q * c r) • V
  have same (r) (hr : D.height r ≠ 0) : Q r = R.P r := by simp [Q,rest r hr]
  have atX (r) : Q (cyclicIndex r) = K.curve (x r) := by
    rw [s.point,← R.at_time]; rfl
  have keep (r) (h : r = i ∨ r = j ∨ r = k) :
      Q r ∈ connectedComponentIn (R.lineSection i j) (R.P r) := by
    obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 r
    rw [atX,R.at_time]
    exact s.contact r ((ce _).mpr h)
  have move_axis (r) : Q r - R.P i ∈ R.Axis i j ↔ D.height r = 0 := by
    have dir : V ∈ R.Axis i j := Submodule.subset_span (by simp [V])
    have eq : Q r - R.P i = R.P r - R.P i + (q*c r) • V := by unfold Q; abel
    rw [eq,(R.Axis i j).add_mem_iff_left ((R.Axis i j).smul_mem _ dir),axis]
  have pos : 0 < 1 + q*(c j - c i) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg s.forward (sub_nonneg.mpr le))
  have eq : Q j - Q i = (1 + q*(c j - c i)) • V := by unfold Q V; module
  have pair : Q i ≠ Q j := by
    apply Ne.symm
    apply sub_ne_zero.mp
    rw [eq]
    exact smul_ne_zero pos.ne' nv
  have inj : Function.Injective Q := by
    intro r t e
    have iff : D.height r = 0 ↔ D.height t = 0 := by rw [← move_axis,← move_axis,e]
    by_cases h : D.height r = 0
    · exact R.distinct_moving pair isolated keep ((ce _).mp ((mv _).mpr h))
        ((ce _).mp ((mv _).mpr (iff.mp h))) e
    · rw [same r h,same t (mt iff.mpr h)] at e
      exact R.injective e
  have curve_inj : Function.Injective (K.curve ∘ x) := by
    intro r t e
    apply cyclicIndex_bijective.1
    apply inj
    rw [atX,atX]; exact e
  obtain ⟨ord,width⟩ := s.strict curve_inj
  let f := R.f + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q • V)).toAffineMap.comp a
  have proj (r) : f (modelSpaceVertex p v w r) = Q r := by
    change R.f _ + a (modelSpaceVertex p v w r) • (q • V) = _
    rw [R.projection,ae]
    unfold Q
    module
  have plane (r) : R.H (Q r) = R.a := by simp [Q,V,R.plane]
  let S : Record K p v w := ⟨x,ord,width,Q,atX,f,proj,R.H,R.a,R.n,R.unit,plane⟩
  have rank' : S.RankTwo := by
    refine ⟨i,j,u,R.moving_span span pos.ne' eq (b := q*c i) ?_⟩
    change R.P u - R.P i = Q u - Q i + (q*c i) • V
    rw [same u D.ne_u]
    unfold Q
    abel
  have sides' (r) (h : D.height r ≠ 0) : S.Offers r (sg r) := by
    intro t e
    have e' : (c ∘ cyclicIndex) t = 0 := by rw [Function.comp_apply,e]; exact rest _ h
    change ∃ᶠ a in 𝓝 (x t), 0 < (R.H (K.curve a) - R.a) * sg r
    rw [s.anchor t e']
    exact sides r h t e
  obtain ⟨y,r,lt,st⟩ := s.advance ord width nv (fun m h =>
    R.near_on_axis S model hb hd sec rank' D sides' no ij ik jk hi hj hk
      (fun r => (move_axis r).mpr) m ((mv _).mp h))
  exact lt.not_ge (maxq y r st)

end
end Tame.Lift.Record
