module

public import FullProjection
public import GridSupport

@[expose] public section

/-!
# Both height signs at all six contacts of a regular tuple

For a contact i, keep a different frame point k fixed and vary another
frame point j. The height at i is a nonzero multiple of the height at j.
Its factor has locally constant sign. Regularity of the *full* tuple lets
us preserve this condition and a neighborhood of i while varying j.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section
variable {τ w : ℝ} {K : Knot} {S : Set (FullBase τ)} {x : FullBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem RegularTuple.vary (reg : RegularTuple w S x) (j k : Fin 4) (jk : j ≠ k)
    {P : FullBase τ → Prop} (ev : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (clock w x.1 j), ∃ y ∈ S, P y ∧
      clock w y.1 j = t ∧ clock w y.1 k = clock w x.1 k := by
  let z : FramePair := ⟨(j,k),jk⟩
  have cont : Continuous (fun t : ℝ => (t,clock w x.1 k)) :=
    continuous_id.prodMk continuous_const
  have nh : (pairClock w z ∘ Prod.fst) '' ({y | P y} ∩ S) ∈
      𝓝 (clock w x.1 j,clock w x.1 k) := mem_interior_iff_mem_nhds.mp (reg z _ ev)
  filter_upwards [cont.continuousAt.preimage_mem_nhds (x := clock w x.1 j) nh] with t ht
  obtain ⟨y,⟨hy,ys⟩,eq⟩ := ht
  exact ⟨y,ys,hy,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem time_continuous (hw : 0 < w) (hs : w < 1/2) (i : Fin 6) :
    Continuous (fun y : FullBase τ => orderedTimes hw hs y.1 y.2.1 y.2.2 i) := by
  have a : Continuous (fun y : FullBase τ => start y.1 false) :=
    (start_continuous false).comp continuous_fst
  have b : Continuous (fun y : FullBase τ => start y.1 true) :=
    (start_continuous true).comp continuous_fst
  fin_cases i
  · exact a
  · exact a.add ((gap_continuous w false).comp continuous_fst)
  · exact a.add continuous_snd.fst.subtype_val
  · exact b
  · exact b.add ((gap_continuous w true).comp continuous_fst)
  · exact a.add continuous_snd.snd.subtype_val

theorem FullFamily.no_support (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (hn : H ≠ 0) (plane : ∀ j, H (vertices K w x.1 j) = d) (i : Fin 6) :
    ¬ ∀ᶠ t in 𝓝 (orderedTimes hw hs x.1 x.2.1 x.2.2 i), d ≤ H (K.curve t) := by
  intro support
  let t (y : FullBase τ) := orderedTimes hw hs y.1 y.2.1 y.2.2
  let A (y : FullBase τ) := K.curve (t y i)
  let V (j : Fin 4) (y : FullBase τ) := vertices K w y.1 j
  have va (j) (y) : V j y = K.curve (t y (frameIndex j)) :=
    (six_frame K hw hs y.1 y.2.1 y.2.2 j).symm
  have diff (m n : Fin 6) (lt : m < n) : K.curve (t x m) ≠ K.curve (t x n) := by
    obtain ⟨ord,width,_⟩ := R.complete x hx
    exact knot_distinct K (ord lt)
      ((ord.monotone (show n ≤ 5 from Fin.le_last _)).trans_lt
        (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le m)) _)))
  have inj : Function.Injective (fun r => K.curve (t x r)) := by
    intro a b eq
    rcases lt_trichotomy a b with h|h|h
    · exact (diff a b h eq).elim
    · exact h
    exact (diff b a h eq.symm).elim
  obtain ⟨j,k,jk,ik⟩ : ∃ j k : Fin 4, j ≠ k ∧ i ≠ frameIndex k :=
    (show ∀ u : Fin 6, ∃ j k : Fin 4, j ≠ k ∧ u ≠ frameIndex k by decide) i
  have vne : V j x ≠ V k x := by
    rw [va,va]
    exact inj.ne ((show Function.Injective frameIndex by decide).ne jk)
  have ane : A x ≠ V k x := by rw [va]; exact inj.ne ik
  have col (y) (hy : y ∈ S) (dj : V j y ≠ V k y) :
      ∃ r : ℝ, r • (V j y - V k y) = A y - V k y := by
    have on := (R.complete y hy).2.2.2.1
    have mem (q) : V q y ∈ through K (wz K hw hs y.1) := by rw [va]; exact on _
    have hit : A y ∈ through K (wz K hw hs y.1) := on i
    rw [through,← chord_line (mem k) (mem j) dj.symm] at hit
    exact Submodule.mem_span_singleton.mp hit
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr vne)
  let u (y) := p (A y - V k y)
  let v (y) := p (V j y - V k y)
  have vn : v x ≠ 0 := by unfold v; rw [hp]; exact one_ne_zero
  have un : u x ≠ 0 := by
    obtain ⟨r,hr⟩ := col x hx vne
    unfold u
    rw [← hr,map_smul,hp,smul_eq_mul,mul_one]
    rintro rfl
    rw [zero_smul] at hr
    exact ane (sub_eq_zero.mp hr.symm)
  have cv (m) : Continuous (V m) := (continuous_apply m).comp
    ((vertices_continuous K w).comp continuous_fst)
  have cu : Continuous u := p.continuous_of_finiteDimensional.comp
    ((K.continuous.comp (time_continuous hw hs i)).sub (cv k))
  have cd : Continuous v := p.continuous_of_finiteDimensional.comp ((cv j).sub (cv k))
  let r (y) := u y / v y
  have cr : ContinuousAt r x := cu.continuousAt.div cd.continuousAt vn
  have move {P : FullBase τ → Prop} (ev : ∀ᶠ y in 𝓝 x, P y) :
      ∀ᶠ s in 𝓝 (clock w x.1 j), ∃ y, P y ∧ 0 ≤ r y * (H (K.curve s) - d) := by
    have h : ∀ᶠ y in 𝓝 x, d ≤ H (A y) :=
      (time_continuous hw hs i).continuousAt.tendsto.eventually support
    filter_upwards [reg.vary j k jk (ev.and (h.and (cd.continuousAt.eventually_ne vn)))]
      with s hs'
    obtain ⟨y,hy,⟨py,le,ny⟩,eqj,eqk⟩ := hs'
    have dj : V j y ≠ V k y := fun e => ny (by simp [v,e])
    obtain ⟨a,ha⟩ := col y hy dj
    have re : r y = a := by
      unfold r u v
      rw [← ha,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ ny]
    have sk : H (V k y) = d := by
      unfold V
      rw [← clock_vertices,eqk,clock_vertices,plane]
    have sj : K.curve s = V j y := by rw [← eqj,clock_vertices]
    refine ⟨y,py,?_⟩
    rw [re,sj,← sk,← map_sub,← smul_eq_mul,← map_smul,ha,map_sub,sk]
    exact sub_nonneg.mpr le
  obtain ⟨low,high⟩ := R.project.both_signs (mem_image_of_mem Prod.fst hx) reg.project
    H d hn plane j
  rcases (show r x ≠ 0 from div_ne_zero un vn).lt_or_gt with neg|pos
  · apply high
    filter_upwards [move (cr.tendsto.eventually_lt_const neg)] with s hh
    obtain ⟨y,hy,le⟩ := hh
    exact not_lt.mpr (sub_nonpos.mp (nonpos_of_mul_nonneg_right le hy))
  · apply low
    filter_upwards [move (cr.tendsto.eventually_const_lt pos)] with s hh
    obtain ⟨y,hy,le⟩ := hh
    exact not_lt.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right le hy))

theorem FullFamily.both_signs (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (hn : H ≠ 0) (plane : ∀ j, H (vertices K w x.1 j) = d) (i : Fin 6) :
    let t := orderedTimes hw hs x.1 x.2.1 x.2.2 i
    (∃ᶠ u in 𝓝 t, H (K.curve u) < d) ∧ (∃ᶠ u in 𝓝 t, d < H (K.curve u)) := by
  constructor
  · intro h
    exact R.no_support hx reg H d hn plane i (h.mono fun _ ht => not_lt.mp ht)
  · intro h
    apply R.no_support hx reg (-H) (-d) (neg_ne_zero.mpr hn)
      (fun j => by simp [plane]) i
    exact h.mono fun _ ht => neg_le_neg (not_lt.mp ht)

end
end Tame.Ray.Box
