module

public import KernelData

@[expose] public section

/-!
# Local supports at regular collinear frames

For an embedded knot the four frame vertices in a completed frame are
distinct. If a plane through their line supports a neighborhood of
one frame contact, pairwise openness forces every frame contact to be
interior to that plane. The arguments only vary frame coordinates.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

private theorem opposite_ratios {s : Fin 4 → ℝ} (inj : Function.Injective s) (i : Fin 4) :
    ∃ j k l, j ≠ k ∧ j ≠ l ∧
      0 < (s i - s k) / (s j - s k) ∧ (s i - s l) / (s j - s l) < 0 := by
  let a := i.succAbove 0
  let b := i.succAbove 1
  let c := i.succAbove 2
  have ab : s a ≠ s b := inj.ne (Fin.succAbove_right_injective.ne (by decide))
  have bc : s b ≠ s c := inj.ne (Fin.succAbove_right_injective.ne (by decide))
  have ac : s a ≠ s c := inj.ne (Fin.succAbove_right_injective.ne (by decide))
  have ia : s i ≠ s a := inj.ne (i.succAbove_ne 0).symm
  have ib : s i ≠ s b := inj.ne (i.succAbove_ne 1).symm
  have ic : s i ≠ s c := inj.ne (i.succAbove_ne 2).symm
  obtain ⟨u,v,w,uv,vw,iu,iv,iw⟩ :
      ∃ u v w, s u < s v ∧ s v < s w ∧ s i ≠ s u ∧ s i ≠ s v ∧ s i ≠ s w := by
    rcases ab.lt_or_gt with lt|gt
    · rcases bc.lt_or_gt with lt'|gt'
      · exact ⟨a,b,c,lt,lt',ia,ib,ic⟩
      rcases ac.lt_or_gt with l|g
      · exact ⟨a,c,b,l,gt',ia,ic,ib⟩
      exact ⟨c,a,b,g,lt,ic,ia,ib⟩
    rcases ac.lt_or_gt with lt'|gt'
    · exact ⟨b,a,c,gt,lt',ib,ia,ic⟩
    rcases bc.lt_or_gt with l|g
    · exact ⟨b,c,a,l,gt',ib,ic,ia⟩
    exact ⟨c,b,a,g,gt,ic,ib,ia⟩
  have un : u ≠ v := fun h => uv.ne (congrArg s h)
  have vn : v ≠ w := fun h => vw.ne (congrArg s h)
  have wn : u ≠ w := fun h => (uv.trans vw).ne (congrArg s h)
  rcases iu.lt_or_gt with lo|g
  · exact ⟨v,w,u,vn,un.symm,
      div_pos_of_neg_of_neg (sub_neg.mpr (lo.trans (uv.trans vw))) (sub_neg.mpr vw),
      div_neg_of_neg_of_pos (sub_neg.mpr lo) (sub_pos.mpr uv)⟩
  rcases iv.lt_or_gt with mid|high
  · exact ⟨w,u,v,wn.symm,vn.symm,
      div_pos (sub_pos.mpr g) (sub_pos.mpr (uv.trans vw)),
      div_neg_of_neg_of_pos (sub_neg.mpr mid) (sub_pos.mpr vw)⟩
  rcases iw.lt_or_gt with mid'|hi
  · exact ⟨u,w,v,wn,un,
      div_pos_of_neg_of_neg (sub_neg.mpr mid') (sub_neg.mpr (uv.trans vw)),
      div_neg_of_pos_of_neg (sub_pos.mpr high) (sub_neg.mpr uv)⟩
  exact ⟨v,u,w,un.symm,vn,
    div_pos (sub_pos.mpr g) (sub_pos.mpr uv),
    div_neg_of_pos_of_neg (sub_pos.mpr hi) (sub_neg.mpr vw)⟩

private theorem signed_height {i j k A n : Space}
    (hi : i ∈ axisLine A n) (hj : j ∈ axisLine A n) (hk : k ∈ axisLine A n)
    (p H : Space →ₗ[ℝ] ℝ) (ne : p j ≠ p k) :
    H i - H k = ((p i - p k) / (p j - p k)) * (H j - H k) := by
  have jk : k ≠ j := fun e => ne (congrArg p e.symm)
  rw [← chord_line hk hj jk] at hi
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp hi
  have eq (f : Space →ₗ[ℝ] ℝ) : f i - f k = r * (f j - f k) := by
    rw [← map_sub,← e,map_smul,smul_eq_mul,map_sub]
  rw [eq H,eq p,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]

variable {τ w : ℝ} {K : Knot} {S : Set (FrameBase τ)} {x : FrameBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem RegularAt.vary (reg : RegularAt w S x) (j k : Fin 4) (jk : j ≠ k)
    {P : FrameBase τ → Prop} (ev : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (clock w x j), ∃ y ∈ S, P y ∧ clock w y j = t ∧ clock w y k = clock w x k := by
  let z : FramePair := ⟨(j,k),jk⟩
  have cont : Continuous (fun t : ℝ => (t,clock w x k)) :=
    continuous_id.prodMk continuous_const
  have nh : pairClock w z '' ({y | P y} ∩ S) ∈ 𝓝 (clock w x j,clock w x k) :=
    mem_interior_iff_mem_nhds.mp (reg z _ ev)
  filter_upwards [cont.continuousAt.preimage_mem_nhds (x := clock w x j) nh] with t ht
  obtain ⟨y,⟨hy,ys⟩,eq⟩ := ht
  exact ⟨y,ys,hy,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

private theorem station_map (hx : Completed K hw hs x) :
    ∃ p : Space →ₗ[ℝ] ℝ, Function.Injective (fun j => p (vertices K w x j)) := by
  obtain ⟨a,b,ord,width,_,pts⟩ := hx
  let t := Split.orderedTimes hw hs x a b
  have hj (j : Fin 4) : vertices K w x j = K.curve (t (Split.frameIndex j)) :=
    (Split.six_frame K hw hs x a b j).symm
  have diff (i j : Fin 6) (lt : i < j) : K.curve (t i) ≠ K.curve (t j) := by
    apply knot_distinct K (ord lt)
    exact lt_of_le_of_lt (ord.monotone (show j ≤ 5 from Fin.le_last j))
      (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) _))
  have inj : Function.Injective (vertices K w x) := by
    intro i j eq
    rw [hj,hj] at eq
    have fi : Function.Injective Split.frameIndex := by
      intro u v; fin_cases u <;> fin_cases v <;> decide
    apply fi
    rcases lt_trichotomy (Split.frameIndex i) (Split.frameIndex j) with h|h|h
    · exact (diff _ _ h eq).elim
    · exact h
    exact (diff _ _ h eq.symm).elim
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ (chord_ne K hw hs x)
  have inc (i : Fin 4) : vertices K w x i ∈
      axisLine (K.curve (start x true)) (chord K w x) := by
    rw [← wz_line K hw hs,hj]; exact pts _
  refine ⟨p,?_⟩
  intro i j h
  apply inj
  let M := Submodule.span ℝ {chord K w x}
  have span : vertices K w x i - vertices K w x j ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem (inc i) (inc j)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp span
  have zero := congrArg p hr
  change p (vertices K w x i) = p (vertices K w x j) at h
  simp [map_smul, hp,map_sub,h] at zero
  exact sub_eq_zero.mp (by rw [← hr,zero,zero_smul])


theorem RegularFamily.no_support (R : RegularFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularAt w S x) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (hn : H ≠ 0) (plane : ∀ j, H (vertices K w x j) = d) (i : Fin 4) :
    ¬ ∀ᶠ t in 𝓝 (clock w x i), d ≤ H (K.curve t) := by
  intro sup
  obtain ⟨p,inj⟩ := station_map (R.complete x hx)
  let a (j : Fin 4) (y : FrameBase τ) := p (vertices K w y j)
  let z (t : ℝ) := H (K.curve t) - d
  let r (i j k : Fin 4) (y : FrameBase τ) := (a i y - a k y) / (a j y - a k y)
  have ca (j) : Continuous (a j) := p.continuous_of_finiteDimensional.comp
    ((continuous_apply j).comp (vertices_continuous K w))
  have cr (i j k : Fin 4) (jk : j ≠ k) : ContinuousAt (r i j k) x :=
    ((ca i).sub (ca k)).continuousAt.div ((ca j).sub (ca k)).continuousAt
      (sub_ne_zero.mpr (inj.ne jk))
  have line (y) (hy : y ∈ S) j : vertices K w y j ∈ through K (wz K hw hs y) :=
    K.activeImage_subset (axisLine_closed _ _) (R.active y hy j)
  have move (u j k : Fin 4) (jk : j ≠ k) {P : FrameBase τ → Prop}
      (ev : ∀ᶠ y in 𝓝 x, P y) :
      ∀ᶠ t in 𝓝 (clock w x j), ∃ y, P y ∧ z (clock w y u) = r u j k y * z t := by
    have diff : ∀ᶠ y in 𝓝 x, a j y - a k y ≠ 0 :=
      ((ca j).sub (ca k)).continuousAt.eventually_ne (sub_ne_zero.mpr (inj.ne jk))
    filter_upwards [reg.vary j k jk (ev.and diff)] with t ht
    obtain ⟨y,hy,⟨py,ne⟩,eqj,eqk⟩ := ht
    have sk : H (vertices K w y k) = d := by
      rw [← clock_vertices,eqk,clock_vertices,plane]
    have sq := signed_height (line y hy u) (line y hy j) (line y hy k) p H
      (sub_ne_zero.mp ne)
    rw [sk] at sq
    refine ⟨y,py,?_⟩
    unfold z
    rw [← eqj,clock_vertices,clock_vertices]
    exact sq
  obtain ⟨j,k,l,jk,jl,pos,neg⟩ := opposite_ratios inj i
  have hz : ∀ᶠ y in 𝓝 x, 0 ≤ z (clock w y i) :=
    ((clock_continuous w i).continuousAt.tendsto.eventually sup).mono
      fun _ h => sub_nonneg.mpr h
  have hp : ∀ᶠ y in 𝓝 x, 0 < r i j k y :=
    (cr i j k jk).tendsto.eventually_const_lt pos
  have hm : ∀ᶠ y in 𝓝 x, r i j l y < 0 :=
    (cr i j l jl).tendsto.eventually_lt_const neg
  have zero : ∀ᶠ t in 𝓝 (clock w x j), z t = 0 := by
    filter_upwards [move i j k jk (hz.and hp),move i j l jl (hz.and hm)] with t h₁ h₂
    obtain ⟨y,⟨hy,py⟩,ey⟩ := h₁
    obtain ⟨u,⟨hu,mu⟩,eu⟩ := h₂
    rw [ey] at hy
    rw [eu] at hu
    exact le_antisymm (nonpos_of_mul_nonneg_right hu mu) (nonneg_of_mul_nonneg_right hy py)
  apply R.nonflat x hx
  refine ⟨H,d,hn,?_⟩
  intro m
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ t in 𝓝 (clock w x m), H (K.curve t) = d
  by_cases mj : m = j
  · subst m
    exact zero.mono fun _ h => sub_eq_zero.mp h
  obtain ⟨q,mq,jq⟩ : ∃ q, m ≠ q ∧ j ≠ q :=
    (show ∀ m j : Fin 4, ∃ q, m ≠ q ∧ j ≠ q by decide) m j
  have rn : ∀ᶠ y in 𝓝 x, r j m q y ≠ 0 :=
    (cr j m q mq).eventually_ne (div_ne_zero (sub_ne_zero.mpr (inj.ne jq))
      (sub_ne_zero.mpr (inj.ne mq)))
  have zz : ∀ᶠ y in 𝓝 x, z (clock w y j) = 0 :=
    (clock_continuous w j).continuousAt.tendsto.eventually zero
  filter_upwards [move j m q mq (zz.and rn)] with t h
  obtain ⟨y,⟨zy,ny⟩,eq⟩ := h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (eq.symm.trans zy)).resolve_left ny)

theorem RegularFamily.both_signs (R : RegularFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularAt w S x) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (hn : H ≠ 0) (plane : ∀ j, H (vertices K w x j) = d) (i : Fin 4) :
    (∃ᶠ t in 𝓝 (clock w x i), H (K.curve t) < d) ∧
    (∃ᶠ t in 𝓝 (clock w x i), d < H (K.curve t)) := by
  constructor
  · intro h
    exact R.no_support hx reg H d hn plane i (h.mono fun _ ht => not_lt.mp ht)
  · intro h
    apply R.no_support hx reg (-H) (-d) (neg_ne_zero.mpr hn)
      (fun j => by simp [plane]) i
    exact h.mono fun _ ht => neg_le_neg (not_lt.mp ht)

end
end Tame.Ray.Box
