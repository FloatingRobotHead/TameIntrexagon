module

public import Tame.ColumnCriterion
public import Tame.Realization
public import Mathlib.Tactic.FinCases
public import Tame.TriangleTest

@[expose] public section

/-!
# Interchanging the two middle vertices

Express U in the frame determined by A, V, W and Z. The three minors
among Z, W and A are divided by the original positive U coefficient.
The minors paired with the new second column become the respective
D coefficients divided by the same positive scalar.
-/

namespace Tame.Triangle
noncomputable section

def swapV (v : Coeff) : Coeff :=
  (1/v.1,v.2.1/v.1,v.2.2.1/v.1,v.2.2.2/v.1)

def swapD (v d : Coeff) : Coeff :=
  (-d.1/v.1,d.2.1-d.1*v.2.1/v.1,d.2.2.1-d.1*v.2.2.1/v.1,d.2.2.2-d.1*v.2.2.2/v.1)

theorem direct_order {v d : Coeff} (u : 0 < v.1) (dp : 0 < d.1)
    (hv : 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2)
    (hd : 0 < d.2.1 ∧ 0 < d.2.2.1 ∧ 0 < d.2.2.2)
    (hm : v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧ v.2.1*d.2.2.2 > v.2.2.2*d.2.1 ∧
      v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1)
    (hu : v.1*d.2.1 > d.1*v.2.1 ∧ v.1*d.2.2.1 > d.1*v.2.2.1 ∧
      v.1*d.2.2.2 > d.1*v.2.2.2) :
    Model.Ordered (cols v d) := by
  obtain ⟨vz,vw,va⟩ := hv
  obtain ⟨dz,dw,da⟩ := hd
  obtain ⟨zw,za,wa⟩ := hm
  obtain ⟨uz,uw,ua⟩ := hu
  rw [mul_comm d.1] at uz uw ua
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) |
      exact sub_pos.mpr uz | exact sub_pos.mpr uw | exact sub_pos.mpr ua |
      exact sub_pos.mpr zw | exact sub_pos.mpr za | exact sub_pos.mpr wa |
      (simp [cols] <;> positivity)

theorem swap_order {v d : Coeff} (u : 0 < v.1) (dn : d.1 < 0)
    (hv : 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2)
    (hd : 0 < d.2.1 ∧ 0 < d.2.2.1 ∧ 0 < d.2.2.2)
    (hm : v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧ v.2.1*d.2.2.2 > v.2.2.2*d.2.1 ∧
      v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1) :
    Model.Ordered (cols (swapV v) (swapD v d)) := by
  have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < y-d.1*x/v.1 :=
    sub_pos.mpr ((div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos dn hx) u).trans hy)
  have inner {x y X Y : ℝ} (h : x*Y > X*y) :
      x/v.1 * (Y-d.1*X/v.1) > X/v.1 * (y-d.1*x/v.1) := by
    apply sub_pos.mp
    convert div_pos (sub_pos.mpr h) u using 1
    ring
  have outer {y : ℝ} (hy : 0 < y) (x : ℝ) :
      1/v.1 * (y-d.1*x/v.1) > -d.1/v.1 * (x/v.1) := by
    apply sub_pos.mp
    convert div_pos hy u using 1
    ring
  exact direct_order (one_div_pos.mpr u) (div_pos (neg_pos.mpr dn) u)
    ⟨div_pos hv.1 u, div_pos hv.2.1 u, div_pos hv.2.2 u⟩
    ⟨pos hv.1 hd.1, pos hv.2.1 hd.2.1, pos hv.2.2 hd.2.2⟩
    ⟨inner hm.1,inner hm.2.1,inner hm.2.2⟩
    ⟨outer hd.1 _,outer hd.2.1 _,outer hd.2.2 _⟩

end
end Tame.Triangle

/-!
# A frame with the two middle vertices exchanged

If Q has nonzero signed coefficient at M, the equation for Q can
be solved for M. Substitution in the equation for T' produces the
second row of the exchanged frame.
-/

namespace Tame.Triangle
noncomputable section
variable {v d : Coeff} {E M Q F G' T' : Space}

theorem normal_swapV (hv : Normal v) (hu : v.1 ≠ 0) : Normal (swapV v) := by
  unfold Normal at hv
  simp only [Normal, swapV]
  calc
    _ = (-1 + v.2.1 + v.2.2.1 - v.2.2.2) / v.1 := by ring
    _ = 1 := (div_eq_one_iff_eq hu).mpr (by linarith)

theorem normal_swapD (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0) :
    Normal (swapD v d) := by
  have h := normal_swapV hv hu
  simp only [Normal, swapV, swapD] at h hd ⊢
  calc
    _ = d.2.1 + d.2.2.1 - d.2.2.2 -
        d.1 * (-(1/v.1) + v.2.1/v.1 + v.2.2.1/v.1 - v.2.2.2/v.1) := by ring
    _ = 1 := by rw [h]; linarith

theorem point_swapV (hq : Q = point E M F G' v) (hu : v.1 ≠ 0) :
    point E Q F G' (swapV v) = M := by
  rw [hq]
  calc
    _ = (1/v.1 * v.1) • M := by simp only [point, swapV]; module
    _ = M := by rw [div_mul_cancel₀ _ hu, one_smul]

theorem point_swapD (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hu : v.1 ≠ 0) : point E Q F G' (swapD v d) = T' := by
  rw [hq, ht]
  calc
    _ = (-d.1/v.1 * v.1) • M + d.2.1 • G' + d.2.2.1 • F - d.2.2.2 • E := by
      simp only [point, swapD]
      module
    _ = _ := by rw [div_mul_cancel₀ _ hu]; rfl

theorem swap_span (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (hv : Normal v) (hu : v.1 ≠ 0) :
    Submodule.span ℝ {Q-E,F-E,G'-E} = ⊤ := by
  let S := Submodule.span ℝ {Q-E,F-E,G'-E}
  have q : Q-E ∈ S := Submodule.subset_span (by simp)
  have f : F-E ∈ S := Submodule.subset_span (by simp)
  have g : G'-E ∈ S := Submodule.subset_span (by simp)
  have m : M-E ∈ S := by
    apply (S.smul_mem_iff (neg_ne_zero.mpr hu)).mp
    have eq : (-v.1) • (M-E) = Q-E - v.2.1 • (G'-E) - v.2.2.1 • (F-E) := by
      have ha : v.2.2.2 = -v.1 + v.2.1 + v.2.2.1 - 1 := by
        unfold Normal at hv
        linarith
      rw [hq,point,ha]
      module
    rw [eq]
    exact S.sub_mem (S.sub_mem q (S.smul_mem _ g)) (S.smul_mem _ f)
  apply top_unique
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨m,Set.insert_subset_iff.mpr
    ⟨f,Set.singleton_subset_iff.mpr g⟩⟩)

/-- The original frame and the ordered columns in the exchanged frame
certify a trefoil with Q preceding M. -/
theorem swap_trefoil (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0)
    (ord : Model.Ordered (cols (swapV v) (swapD v d))) :
    TrefoilHexagon ![E,Q,M,F,G',T'] :=
  coefficient_trefoil (swap_span span hq hv hu)
    (normal_swapV hv hu) (normal_swapD hv hd hu) ord
    (point_swapV hq hu).symm (point_swapD hq ht hu).symm

end
end Tame.Triangle

/-!
# Choosing the two height ratios for a fixed marker

Only the first coordinates of the two coefficient rows vanish in the
limit. Their relative signs are controlled by the height ratio b, which
can be chosen on either side of z according to the order of the vertices.
-/

namespace Tame.Triangle
open Filter Topology

private theorem marker_minors {v d : Coeff} {ε b : ℝ}
    (he : 0 < ε) (hb : 0 < b) (ev : v.1 = ε * v.2.1) (ed : d.1 = ε * (d.2.1 - b))
    (hv : 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2)
    (hd : 0 < d.2.1 ∧ 0 < d.2.2.1 ∧ 0 < d.2.2.2)
    (hm : v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧ v.2.1*d.2.2.2 > v.2.2.2*d.2.1 ∧
      v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1) :
    0 < v.1 ∧ (b < d.2.1 → Model.Ordered (cols v d)) ∧
      (d.2.1 < b → Model.Ordered (cols (swapV v) (swapD v d))) := by
  have u : 0 < v.1 := ev.symm ▸ mul_pos he hv.1
  have extra {x y : ℝ} (hx : 0 < x) (h : x * d.2.1 ≤ v.2.1 * y) :
      v.1 * y > d.1 * x := by
    rw [ev,ed,mul_assoc,mul_assoc]
    apply mul_lt_mul_of_pos_left _ he
    rw [mul_comm _ x]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_self _ hb) hx) h
  refine ⟨u, fun low => ?_, fun high => ?_⟩
  · have dp : 0 < d.1 := ed.symm ▸ mul_pos he (sub_pos.mpr low)
    exact direct_order u dp hv hd hm
      ⟨extra hv.1 le_rfl, extra hv.2.1 hm.1.le, extra hv.2.2 hm.2.1.le⟩
  · have dn : d.1 < 0 := ed.symm ▸ mul_neg_of_pos_of_neg he (sub_neg.mpr high)
    exact swap_order u dn hv hd hm

/-- The order of the marker and the interior vertex determines which side
of the limiting ratio to use. No control on rates of convergence is needed. -/
theorem marker_order {a z w t l m b : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t) (hl : 0 < l)
    (hm : 0 < m) (hb : 0 < b) :
    ∀ᶠ r : Coeff × Coeff in 𝓝 (nomV a z w 0 t l m, nomD a z w),
      ∀ ε : ℝ, 0 < ε → r.1.1 = ε * r.1.2.1 → r.2.1 = ε * (r.2.2.1 - b) →
        0 < r.1.1 ∧ (b < z → Model.Ordered (cols r.1 r.2)) ∧
        (z < b → Model.Ordered (cols (swapV r.1) (swapD r.1 r.2))) := by
  let p := (nomV a z w 0 t l m, nomD a z w)
  have h := tendsto_id (x := 𝓝 p)
  have vz := h.fst_nhds.snd_nhds.fst_nhds
  have vw := h.fst_nhds.snd_nhds.snd_nhds.fst_nhds
  have va := h.fst_nhds.snd_nhds.snd_nhds.snd_nhds
  have dz := h.snd_nhds.snd_nhds.fst_nhds
  have dw := h.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have da := h.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have zw : 0 < (t*z+l+m*(z/(z+w)))*w - (t*w+m*(w/(z+w)))*z := by
    convert mul_pos hl hw using 1
    ring
  have za : 0 < (t*z+l+m*(z/(z+w)))*a - t*a*z := by
    convert mul_pos (show 0 < l + m*(z/(z+w)) by positivity) ha using 1
    ring
  have wa : 0 < (t*w+m*(w/(z+w)))*a - t*a*w := by
    convert mul_pos (show 0 < m*(w/(z+w)) by positivity) ha using 1
    ring
  have low : ∀ᶠ r in 𝓝 p, b < z → b < r.2.2.1 := by
    by_cases h : b < z
    · exact (dz.eventually_const_lt h).mono fun _ hr _ => hr
    · exact Eventually.of_forall fun _ hr => (h hr).elim
  have high : ∀ᶠ r in 𝓝 p, z < b → r.2.2.1 < b := by
    by_cases h : z < b
    · exact (dz.eventually_lt_const h).mono fun _ hr _ => hr
    · exact Eventually.of_forall fun _ hr => (h hr).elim
  filter_upwards [vz.eventually_const_lt (show 0 < t*z+l+m*(z/(z+w)) by positivity),
    vw.eventually_const_lt (show 0 < t*w+m*(w/(z+w)) by positivity),
    va.eventually_const_lt (mul_pos ht ha),
    dz.eventually_const_lt hz, dw.eventually_const_lt hw, da.eventually_const_lt ha,
    ((vz.mul dw).sub (vw.mul dz)).eventually_const_lt zw,
    ((vz.mul da).sub (va.mul dz)).eventually_const_lt za,
    ((vw.mul da).sub (va.mul dw)).eventually_const_lt wa, low, high]
    with r hvz hvw hva hdz hdw hda hzw hza hwa lo hi ε he ev ed
  obtain ⟨u, direct, swapped⟩ := marker_minors (v := r.1) (d := r.2) he hb ev ed
    ⟨hvz,hvw,hva⟩ ⟨hdz,hdw,hda⟩ ⟨sub_pos.mp hzw, sub_pos.mp hza, sub_pos.mp hwa⟩
  exact ⟨u,fun h => direct (lo h),fun h => swapped (hi h)⟩

end Tame.Triangle

/-!
# Moving the final pair of vertices at a prescribed height ratio
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

/-- The two contacts supply prescribed heights at a common small scale.
The earlier four vertices are unchanged. -/
theorem two_height (K : Knot) {e i j f g t : ℝ}
    (hei : e < i) (hij : i < j) (hjf : j < f) (hfg : f < g) (hgt : g < t)
    (width : t < e+1) (H : Space →ₗ[ℝ] ℝ) (a : ℝ)
    (hg : H (K.curve g) = a) (ht : H (K.curve t) = a)
    (gp : ∃ᶠ x in 𝓝 g, a < H (K.curve x)) (gm : ∃ᶠ x in 𝓝 g, H (K.curve x) < a)
    (tp : ∃ᶠ x in 𝓝 t, a < H (K.curve x)) (tm : ∃ᶠ x in 𝓝 t, H (K.curve x) < a)
    {η b : ℝ} (hne : η ≠ 0) (hb : 0 < b)
    (ready : ∀ᶠ p : Space × Space in 𝓝 (K.curve g,K.curve t),
      ∀ r : ℝ, 0 < r → H p.1 - a = r * η → H p.2 - a = r * (b * η) →
        TrefoilHexagon ![K.curve e,K.curve i,K.curve j,K.curve f,p.1,p.2]) :
    HasTrefoilHexagon K := by
  let pair := fun u : ℝ × ℝ => (K.curve u.1,K.curve u.2)
  have cp : Continuous pair :=
    (K.continuous.comp continuous_fst).prodMk (K.continuous.comp continuous_snd)
  have ord : ∀ᶠ u : ℝ × ℝ in 𝓝 (g,t), f < u.1 ∧ u.1 < u.2 ∧ u.2 < e+1 :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hfg).and
      ((continuous_fst.continuousAt.eventually_lt continuous_snd.continuousAt hgt).and
        (continuous_snd.continuousAt.eventually_lt continuousAt_const width))
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp (ord.and (cp.continuousAt.eventually ready))
  let D := fun s => H (K.curve s) - a
  have cD : Continuous D :=
    (H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const
  have reach {s z : ℝ} (hs : H (K.curve s) = a)
      (sp : ∃ᶠ x in 𝓝 s, a < H (K.curve x)) (sm : ∃ᶠ x in 𝓝 s, H (K.curve x) < a)
      (hz : z ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ x, dist x s < δ ∧ D x = r * z := by
    refine realize_one cD (sub_eq_zero.mpr hs) (fun _ => ?_) hδ
    rcases lt_or_gt_of_ne hz with neg | pos
    · exact sm.mono fun _ hx => mul_pos_of_neg_of_neg (sub_neg.mpr hx) neg
    · exact sp.mono fun _ hx => mul_pos (sub_pos.mpr hx) pos
  obtain ⟨r,⟨x,hx,ex⟩,⟨y,hy,ey⟩,hr⟩ := ((reach hg gp gm hne).and
    ((reach ht tp tm (mul_ne_zero hb.ne' hne)).and self_mem_nhdsWithin)).exists
  have close : dist (x,y) (g,t) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hx hy
  obtain ⟨⟨hfx,hxy,hyw⟩,lift⟩ := near close
  let u : Fin 6 → ℝ := ![e,i,j,f,x,y]
  have asc : StrictMono u := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    fin_cases k <;> first | exact hei | exact hij | exact hjf | exact hfx | exact hxy
  have knot : TrefoilHexagon (K.curve ∘ u) := by
    convert lift r hr ex ey using 1
    funext k
    fin_cases k <;> rfl
  obtain ⟨emb,m,iso⟩ := knot
  exact hexagon_of_cyclic_source_order K u asc hyw emb m iso

end
end Tame.Realization

/-!
# Realizing two opposite lifts of the same planar point

Choose both signs at the repeated parameter before deciding their order.
The two possible resolutions at the other moving vertex are sampled at
the same scale, so either order of the repeated pair suffices.
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

private theorem split_times {t : Fin 6 → ℝ}
    (ord : ∀ i : Fin 5, i ≠ 1 → t i.castSucc < t i.succ)
    (span : t 5 < t 0 + 1) :
    ∀ᶠ u in 𝓝 t, u 1 < u 2 → StrictMono u ∧ u 5 < u 0 + 1 := by
  have adj : ∀ᶠ u in 𝓝 t, ∀ i : Fin 5, i ≠ 1 → u i.castSucc < u i.succ := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = 1
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    exact ((continuous_apply i.castSucc).continuousAt.eventually_lt
      (continuous_apply i.succ).continuousAt (ord i h)).mono fun _ e _ => e
  have wide : ∀ᶠ u in 𝓝 t, u 5 < u 0 + 1 :=
    (continuous_apply 5).continuousAt.eventually_lt
      ((continuous_apply 0).add continuous_const).continuousAt span
  filter_upwards [adj,wide] with u hu hw h
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,hw⟩
  intro i
  by_cases hi : i = 1
  · subst i
    exact h
  exact hu i hi

/-- A coincident pair at positions 1 and 2 can be lifted provided the
actual nearby times end up in the specified order. -/
theorem split_lift_neighborhood (K : Knot) (t : Fin 6 → ℝ)
    (ord : ∀ i : Fin 5, i ≠ 1 → t i.castSucc < t i.succ) (span : t 5 < t 0 + 1)
    (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (plane : ∀ i, H (K.curve (t i)) = a) (z : Fin 6 → ℝ)
    (lift : TrefoilHexagon (fun i => K.curve (t i) + z i • n)) :
    ∀ᶠ u in 𝓝 t, u 1 < u 2 → ∀ r : ℝ, 0 < r →
      (∀ i, H (K.curve (u i)) - a = r * z i) → HasTrefoilHexagon K := by
  let g := fun s => H (K.curve s) - a
  have cg : Continuous g := (H.continuous_of_finiteDimensional.comp K.continuous).sub
    continuous_const
  have gt (i) : g (t i) = 0 := sub_eq_zero.mpr (plane i)
  let v := fun u : Fin 6 → ℝ => fun i => K.curve (u i) + (z i - g (u i)) • n
  have cv : Continuous v := continuous_pi fun i =>
    (K.continuous.comp (continuous_apply i)).add
      ((continuous_const.sub (cg.comp (continuous_apply i))).smul continuous_const)
  have base : TrefoilHexagon (v t) := by simpa only [v,gt,sub_zero] using lift
  filter_upwards [split_times ord span, cv.continuousAt.eventually base.stable]
    with u good knot split r hr heights
  obtain ⟨increasing,width⟩ := good split
  let E := dilation H a n hn r hr.ne'
  have eq : E ∘ (v u) = K.curve ∘ u := by
    funext i
    change (K.curve (u i) + (z i - g (u i)) • n) +
      ((r-1) * (H (K.curve (u i) + (z i - g (u i)) • n) - a)) • n = K.curve (u i)
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one, add_assoc, ← add_smul]
    have h : H (K.curve (u i)) - a = r * z i := heights i
    change g (u i) = r * z i at h
    rw [h, show H (K.curve (u i)) = r * z i + a from (sub_eq_iff_eq_add.mp (heights i))]
    module
  have original := knot.affine E
  rw [eq] at original
  obtain ⟨emb,m,iso⟩ := original
  exact hexagon_of_cyclic_source_order K u increasing width emb m iso

/-- The cyclically ordered five contacts E,Q,F,G,T are in the plane.
Assume Q and F admit both height signs, and that after splitting Q
vertically the two indicated lifted hexagons are trefoils. -/
theorem duplicate_lift (K : Knot) {e q f g t : ℝ}
    (heq : e < q) (hqf : q < f) (hfg : f < g) (hgt : g < t) (span : t < e+1)
    (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (he : H (K.curve e) = a) (hq : H (K.curve q) = a) (hf : H (K.curve f) = a)
    (hg : H (K.curve g) = a) (ht : H (K.curve t) = a)
    (qp : ∃ᶠ x in 𝓝 q, a < H (K.curve x)) (qm : ∃ᶠ x in 𝓝 q, H (K.curve x) < a)
    (fp : ∃ᶠ x in 𝓝 f, a < H (K.curve x)) (fm : ∃ᶠ x in 𝓝 f, H (K.curve x) < a)
    {ε ε' : ℝ} (hp : 0 < ε) (hm : 0 < ε')
    (pos : TrefoilHexagon ![K.curve e,K.curve q+n,K.curve q-n,K.curve f+ε • n,
      K.curve g,K.curve t])
    (neg : TrefoilHexagon ![K.curve e,K.curve q-n,K.curve q+n,K.curve f-ε' • n,
      K.curve g,K.curve t]) : HasTrefoilHexagon K := by
  let base : Fin 6 → ℝ := ![e,q,q,f,g,t]
  let plus : Fin 6 → ℝ := ![0,1,-1,ε,0,0]
  let minus : Fin 6 → ℝ := ![0,-1,1,-ε',0,0]
  have ord : ∀ i : Fin 5, i ≠ 1 → base i.castSucc < base i.succ := by
    intro i ne
    fin_cases i <;> first | exact heq | exact hqf | exact hfg | exact hgt | exact (ne rfl).elim
  have plane : ∀ i, H (K.curve (base i)) = a := by
    intro i
    fin_cases i <;> first | exact he | exact hq | exact hf | exact hg | exact ht
  have P : TrefoilHexagon (fun i => K.curve (base i) + plus i • n) := by
    convert pos using 1
    funext i
    fin_cases i <;> simp [base,plus,sub_eq_add_neg]
  have M : TrefoilHexagon (fun i => K.curve (base i) + minus i • n) := by
    convert neg using 1
    funext i
    fin_cases i <;> simp [base,minus,sub_eq_add_neg]
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp
    ((split_lift_neighborhood K base ord span H a n hn plane plus P).and
      (split_lift_neighborhood K base ord span H a n hn plane minus M))
  let D := fun s => H (K.curve s) - a
  have cD : Continuous D :=
    (H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const
  have qp' := realize_one cD (t := q) (z := 1) (sub_eq_zero.mpr hq)
    (fun _ => qp.mono fun x hx => mul_pos (sub_pos.mpr hx) zero_lt_one) hδ
  have qm' := realize_one cD (t := q) (z := -1) (sub_eq_zero.mpr hq)
    (fun _ => qm.mono fun x hx => mul_pos_of_neg_of_neg (sub_neg.mpr hx) (by norm_num)) hδ
  have fp' := realize_one cD (t := f) (z := ε) (sub_eq_zero.mpr hf)
    (fun _ => fp.mono fun x hx => mul_pos (sub_pos.mpr hx) hp) hδ
  have fm' := realize_one cD (t := f) (z := -ε') (sub_eq_zero.mpr hf)
    (fun _ => fm.mono fun x hx => mul_pos_of_neg_of_neg (sub_neg.mpr hx) (neg_neg_of_pos hm)) hδ
  obtain ⟨r,⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩,⟨w,hw,ew⟩,hr⟩ :=
    (qp'.and (qm'.and (fp'.and (fm'.and self_mem_nhdsWithin)))).exists
  have posr : 0 < r := hr
  have close (i j k : ℝ) (hi : dist i q < δ) (hj : dist j q < δ) (hk : dist k f < δ) :
      dist ![e,i,j,k,g,t] base < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro m
    fin_cases m <;> simp [base,hδ,hi,hj,hk]
  rcases lt_trichotomy x y with lt|eq|gt
  · apply (near (close x y z hx hy hz)).1 lt r posr
    intro i
    fin_cases i <;> first | exact ex | exact ey | exact ez | simp [plus,he,hg,ht]
  · subst y
    linarith
  · apply (near (close y x w hy hx hw)).2 gt r posr
    intro i
    fin_cases i <;> first | exact ex | exact ey | exact ew | simp [minus,he,hg,ht]

end
end Tame.Realization

/-!
# Splitting the interior contact

The construction works in either normal direction. Whichever order the
two opposite departures at Q have on the curve, F can move to the side
that resolves the crossing.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

theorem split_marker {E Q F G T n B : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (mk : Marker E Q F G T) (base : Submodule.span ℝ {B,F-E,G-E} = ⊤)
    (he : H E = s) (hq : H Q = s) (hf : H F = s) (hg : H G = s) (ht : H T = s)
    (hn : H n ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ TrefoilHexagon ![E,Q+n,Q-n,F+ε • n,G,T] := by
  have span := frame_of_height base he hf hg (U := Q+n) (by simp [hq,hn])
  have eq : Q-n = (-(1:ℝ)) • (Q+n) + (2*mk.t) • T + (2*mk.l) • G +
      (2*mk.m) • ((mk.z/(mk.z+mk.w)) • G + (mk.w/(mk.z+mk.w)) • F) := by
    calc
      _ = -(Q+n) + (2:ℝ) • Q := by module
      _ = _ := by
        refine (congrArg (fun R : Space => -(Q+n)+(2:ℝ) • R) mk.inside).trans ?_
        module
  have move : Tendsto (fun ε : ℝ => F + ε • n) (𝓝[>] 0) (𝓝 F) := by
    have cc : Continuous (fun ε : ℝ => F + ε • n) := by fun_prop
    simpa using cc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  have frame := (tendsto_const_nhds (x := E)).prodMk_nhds
    ((tendsto_const_nhds (x := Q+n)).prodMk_nhds (move.prodMk_nhds (tendsto_const_nhds (x := G))))
  have res := triangle_resolution span mk.ha mk.hz mk.hw zero_lt_one
    (mul_pos zero_lt_two mk.ht) (mul_pos zero_lt_two mk.hl) (mul_pos zero_lt_two mk.hm)
    mk.sumd (by linarith [mk.sumq]) mk.tip eq tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds move tendsto_const_nhds tendsto_const_nhds
  obtain ⟨ε,⟨p,knot⟩,sp,hε⟩ :=
    (res.and ((frame.eventually (eventually_span span)).and self_mem_nhdsWithin)).exists
  have pos : 0 < ε := hε
  let d := coeff E (Q+n) (F+ε • n) G T
  have pp : point E (Q+n) (F+ε • n) G d = T := point_coeff sp
  have val := value_of_point (A := E) (U := Q+n) (W := F+ε • n) (Z := G) H s
    (r := d) (coeff_normal _ _ _ _ _)
  rw [pp] at val
  simp only [map_add,map_smul,smul_eq_mul,he,hq,hf,hg,ht,sub_self,add_sub_cancel_left,
    mul_zero,add_zero,sub_zero] at val
  have h : d.1 = d.2.2.1 * ε := by
    apply mul_right_cancel₀ hn
    linarith
  refine ⟨ε,pos,knot ?_⟩
  change 0 < d.1
  rw [h]
  exact mul_pos p pos

/-- First five-contact test, in strict barycentric coordinates. -/
theorem five_marker_first (K : Knot) {e q f g t : ℝ}
    (heq : e < q) (hqf : q < f) (hfg : f < g) (hgt : g < t) (width : t < e+1)
    (H : Space →ₗ[ℝ] ℝ) (s : ℝ) (n : Space) (hn : H n = 1)
    (he : H (K.curve e) = s) (hq : H (K.curve q) = s) (hf : H (K.curve f) = s)
    (hg : H (K.curve g) = s) (ht : H (K.curve t) = s)
    (base : Submodule.span ℝ {n,K.curve f-K.curve e,K.curve g-K.curve e} = ⊤)
    (mk : Marker (K.curve e) (K.curve q) (K.curve f) (K.curve g) (K.curve t))
    (qp : ∃ᶠ x in 𝓝 q, s < H (K.curve x)) (qm : ∃ᶠ x in 𝓝 q, H (K.curve x) < s)
    (fp : ∃ᶠ x in 𝓝 f, s < H (K.curve x)) (fm : ∃ᶠ x in 𝓝 f, H (K.curve x) < s) :
    HasTrefoilHexagon K := by
  obtain ⟨ε,hε,pos⟩ := split_marker mk base he hq hf hg ht (n := n) (by rw [hn]; norm_num)
  obtain ⟨η,hη,neg⟩ := split_marker mk base he hq hf hg ht (n := -n) (by rw [map_neg,hn]; norm_num)
  apply Realization.duplicate_lift K heq hqf hfg hgt width H s n hn he hq hf hg ht
    qp qm fp fm hε hη pos
  simpa only [sub_eq_add_neg,neg_neg,smul_neg] using neg

end
end Tame.Triangle

/-!
# A marker off the plane

Use the height of M as the unit, with either sign. Give G and T small
heights r and br in these units. The two cases use b = z/2 and b = 2z,
so no search for a configuration with equal crossing heights is necessary.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

theorem marker_resolve {E M Q F G T : Space} {H : Space →ₗ[ℝ] ℝ} {s b : ℝ}
    (mk : Marker E Q F G T) (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤)
    (he : H E = s) (hq : H Q = s) (hf : H F = s) (hm : H M ≠ s) (hb : 0 < b) :
    ∀ᶠ p : Space × Space in 𝓝 (G,T), ∀ r : ℝ, 0 < r →
      H p.1 - s = r * (H M-s) → H p.2 - s = r * (b * (H M-s)) →
      (b < mk.z → TrefoilHexagon ![E,M,Q,F,p.1,p.2]) ∧
      (mk.z < b → TrefoilHexagon ![E,Q,M,F,p.1,p.2]) := by
  obtain ⟨eqv,eqd⟩ := nom_eq (C := 0) (t := mk.t) (l := mk.l) (m := mk.m)
    (V := Q) span mk.hz mk.hw mk.sumd (by simpa using mk.sumq) mk.tip (by simpa using mk.inside)
  have h := tendsto_id (x := 𝓝 (G,T))
  have vv := tendsto_coeff (V := Q) span tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds h.fst_nhds tendsto_const_nhds
  have dd := tendsto_coeff span tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds h.fst_nhds h.snd_nhds
  rw [eqv] at vv
  rw [eqd] at dd
  have ord := (vv.prodMk_nhds dd).eventually
    (marker_order mk.ha mk.hz mk.hw mk.ht mk.hl mk.hm hb)
  have frame := (tendsto_const_nhds (x := E)).prodMk_nhds
    ((tendsto_const_nhds (x := M)).prodMk_nhds ((tendsto_const_nhds (x := F)).prodMk_nhds h.fst_nhds))
  filter_upwards [frame.eventually (eventually_span span),ord] with p sp o r hr eg et
  let v := coeff E M F p.1 Q
  let d := coeff E M F p.1 p.2
  have nv : Normal v := coeff_normal _ _ _ _ _
  have nd : Normal d := coeff_normal _ _ _ _ _
  have pv : point E M F p.1 v = Q := point_coeff sp
  have pd : point E M F p.1 d = p.2 := point_coeff sp
  have ev : v.1 = r * v.2.1 := by
    have val := value_of_point (A := E) (U := M) (W := F) (Z := p.1) H s nv
    rw [pv,hq,he,hf,eg] at val
    apply mul_right_cancel₀ (sub_ne_zero.mpr hm)
    linarith
  have ed : d.1 = r * (d.2.1 - b) := by
    have val := value_of_point (A := E) (U := M) (W := F) (Z := p.1) H s nd
    rw [pd,he,hf,eg,et] at val
    apply mul_right_cancel₀ (sub_ne_zero.mpr hm)
    linarith
  obtain ⟨u,direct,swapped⟩ := o r hr ev ed
  exact ⟨fun lt => coefficient_trefoil sp nv nd (direct lt) pv.symm pd.symm,
    fun gt => swap_trefoil sp pv.symm pd.symm nv nd u.ne' (swapped gt)⟩

/-- Second five-contact test. If G and T admit both signs, the whole
arc from E through Q to F must be planar unless there is an intrexagon. -/
theorem five_marker_second (K : Knot) {e q f g t : ℝ}
    (heq : e < q) (hqf : q < f) (hfg : f < g) (hgt : g < t) (width : t < e+1)
    (H : Space →ₗ[ℝ] ℝ) (s : ℝ) (n : Space)
    (he : H (K.curve e) = s) (hq : H (K.curve q) = s) (hf : H (K.curve f) = s)
    (hg : H (K.curve g) = s) (ht : H (K.curve t) = s)
    (base : Submodule.span ℝ {n,K.curve f-K.curve e,K.curve g-K.curve e} = ⊤)
    (mk : Marker (K.curve e) (K.curve q) (K.curve f) (K.curve g) (K.curve t))
    (gp : ∃ᶠ x in 𝓝 g, s < H (K.curve x)) (gm : ∃ᶠ x in 𝓝 g, H (K.curve x) < s)
    (tp : ∃ᶠ x in 𝓝 t, s < H (K.curve x)) (tm : ∃ᶠ x in 𝓝 t, H (K.curve x) < s) :
    HasTrefoilHexagon K ∨ ∀ m ∈ Set.Icc e f, H (K.curve m) = s := by
  by_cases all : ∀ m ∈ Set.Icc e f, H (K.curve m) = s
  · exact Or.inr all
  left
  push Not at all
  obtain ⟨m,⟨em,mf⟩,hm⟩ := all
  have sp := frame_of_height base he hf hg hm
  have unit := sub_ne_zero.mpr hm
  rcases lt_trichotomy m q with lt|eq|gt
  · have strict := lt_of_le_of_ne em (by rintro rfl; exact hm he)
    apply Realization.two_height K strict lt hqf hfg hgt width H s hg ht gp gm tp tm unit
      (half_pos mk.hz)
    exact (marker_resolve mk sp he hq hf hm (half_pos mk.hz)).mono
      fun _ ok r hr eg et => (ok r hr eg et).1 (half_lt_self mk.hz)
  · exact (hm (eq.symm ▸ hq)).elim
  · have strict := lt_of_le_of_ne mf (by rintro rfl; exact hm hf)
    apply Realization.two_height K heq gt strict hfg hgt width H s hg ht gp gm tp tm unit
      (mul_pos zero_lt_two mk.hz)
    exact (marker_resolve mk sp he hq hf hm (mul_pos zero_lt_two mk.hz)).mono
      fun _ ok r hr eg et => (ok r hr eg et).2 (by linarith [mk.hz])

end
end Tame.Triangle
