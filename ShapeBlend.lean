module

public import Shape

@[expose] public section

/-! Interpolate the three model parameters only while the physical
error vanishes. On either side of that interval, taper the error while
leaving the corresponding model parameters fixed. -/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section

private def mixShape (x y : Shape) (t : Time) : Shape where
  p := (1-t.val)*x.p + t.val*y.p
  μ := (1-t.val)*x.μ + t.val*y.μ
  κ := ⟨(1-t.val)*x.κ.val + t.val*y.κ.val,
    convex_Icc (0:ℝ) 1 x.κ.property y.κ.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

private theorem mixShape_zero (x y : Shape) : mixShape x y 0 = x := by
  simp [mixShape]

private theorem mixShape_one (x y : Shape) : mixShape x y 1 = y := by
  simp [mixShape]

private theorem mixShape_safe {a : ℝ} {x y : Shape} (hx : x.Safe a) (hy : y.Safe a)
    (t : Time) : (mixShape x y t).Safe a := by
  obtain ⟨px,bx,mx,dx,kx,cx⟩ := hx
  obtain ⟨py,by',my,dy,ky,cy⟩ := hy
  have hb := sub_nonneg.mpr t.property.2
  have ht := t.property.1
  have ha : 1-t.val+t.val = 1 := sub_add_cancel _ _
  refine ⟨convex_Ioo 0 a px py hb ht ha,convex_Iio (1/2:ℝ) bx by' hb ht ha,
    convex_Ioi (0:ℝ) mx my hb ht ha,?_,convex_Ioo 0 a kx ky hb ht ha,
    convex_Iio (1/2:ℝ) cx cy hb ht ha⟩
  have d : 0 < (1-t.val)*(x.p-2*x.μ) + t.val*(y.p-2*y.μ) :=
    convex_Ioi (0:ℝ) (sub_pos.mpr dx) (sub_pos.mpr dy) hb ht ha
  simp only [mixShape]
  linarith only [d]

private def phase (u : ℝ) : Time :=
  ⟨max 0 (min 1 (3*u-1)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
private def leftWeight (u : ℝ) := max 0 (1-3*u)
private def rightWeight (u : ℝ) := max 0 (3*u-2)

private theorem phase_early {u : ℝ} (h : 3*u ≤ 1) :
    phase u = 0 ∧ rightWeight u = 0 := by
  refine ⟨Subtype.ext ?_,max_eq_left (by linarith)⟩
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

private theorem phase_late {u : ℝ} (h : 2 ≤ 3*u) :
    phase u = 1 ∧ leftWeight u = 0 := by
  refine ⟨Subtype.ext ?_,max_eq_left (by linarith)⟩
  change max (0:ℝ) (min 1 (3*u-1)) = 1
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

private def taper {τ : ℝ} (f : Schedule τ) (q : Shape) (G : Errors τ)
    (cg : ∀ i, Continuous (G i).uncurry)
    (sg : ∀ i d u, G i (topEdge d,u) = G i (bottom d,u)) (g : C(PairLevel,ℝ)) :
    Schedule τ where
  q l := mixShape (f.q l) q (phase (g l))
  E l := leftWeight (g l) • f.E l + rightWeight (g l) • G
  cp := by
    have c := f.cp
    simp only [mixShape,phase]
    fun_prop
  cm := by
    have c := f.cm
    simp only [mixShape,phase]
    fun_prop
  ck := by
    have c := f.ck.subtype_val
    apply Continuous.subtype_mk
    simp only [phase]
    fun_prop
  cont i := by
    have left : Continuous (fun z : PairLevel × FrameBase τ × ℝ => leftWeight (g z.1)) := by
      unfold leftWeight
      fun_prop
    have right : Continuous (fun z : PairLevel × FrameBase τ × ℝ => rightWeight (g z.1)) := by
      unfold rightWeight
      fun_prop
    exact (left.smul (f.cont i)).add (right.smul ((cg i).comp continuous_snd))
  seam l i d u := by
    simp only [Pi.add_apply,Pi.smul_apply,f.seam,sg]

theorem blend_shapes {τ a : ℝ} (T : ℕ → PairLevel) (inj : Function.Injective T)
    (s : Finset ℕ) (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a) (E : ℕ → Errors τ)
    (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u)) :
    ∃ f : Schedule τ, (∀ n ∈ s, f.q (T n) = q n ∧ f.E (T n) = E n) ∧
      ∀ l, (f.q l).Safe a ∧ (f.E l = 0 ∨ ∃ n, f.q l = q n ∧
        ∃ t ∈ Icc (0:ℝ) 1, ∀ i x r, f.E l i x r = t • E n i x r) := by
  induction s using Finset.induction_on with
  | empty =>
    let f : Schedule τ := ⟨fun _ => q 0,fun _ => 0,continuous_const,continuous_const,
      continuous_const,fun _ => continuous_const,fun _ _ _ _ => rfl⟩
    exact ⟨f,by simp,fun _ => ⟨safe 0,Or.inl rfl⟩⟩
  | @insert b s hb ih =>
    obtain ⟨f,matchF,bound⟩ := ih
    have dis : Disjoint (T '' (s : Set ℕ)) {T b} := by
      apply disjoint_left.mpr
      rintro _ ⟨n,hn,rfl⟩ he
      exact hb (inj (mem_singleton_iff.mp he) ▸ hn)
    obtain ⟨g,g₀,g₁,lim⟩ := exists_continuous_zero_one_of_isClosed
      ((s.finite_toSet.image T).isClosed) isClosed_singleton dis
    refine ⟨taper f (q b) (E b) (ce b) (se b) g,?_,?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · have one : g (T n) = 1 := g₁ rfl
        have h := phase_late (u := 1) (by norm_num)
        have r : rightWeight 1 = 1 := by norm_num [rightWeight]
        simp [taper,one,h.1,h.2,r,mixShape_one]
      have zero : g (T n) = 0 := g₀ ⟨n,hn,rfl⟩
      have h := phase_early (u := 0) (by norm_num)
      have w : leftWeight 0 = 1 := by norm_num [leftWeight]
      simpa only [taper,zero,h.1,h.2,w,mixShape_zero,zero_smul,one_smul,add_zero] using matchF n hn
    intro l
    obtain ⟨sf,ef⟩ := bound l
    refine ⟨mixShape_safe sf (safe b) (phase (g l)),?_⟩
    simp only [taper]
    by_cases early : 3*g l ≤ 1
    · obtain ⟨p,r⟩ := phase_early early
      rw [p,mixShape_zero,r,zero_smul,add_zero]
      rcases ef with h | ⟨n,qn,t,ht,h⟩
      · exact Or.inl (by rw [h,smul_zero])
      have hw : leftWeight (g l) ∈ Icc (0:ℝ) 1 :=
        ⟨le_max_left _ _,max_le zero_le_one (by linarith [(lim l).1])⟩
      refine Or.inr ⟨n,qn,leftWeight (g l)*t,
        ⟨mul_nonneg hw.1 ht.1,(mul_le_of_le_one_right hw.1 ht.2).trans hw.2⟩,?_⟩
      intro i x r
      simp only [Pi.smul_apply,h,smul_smul]
    by_cases late : 2 ≤ 3*g l
    · obtain ⟨p,w⟩ := phase_late late
      rw [p,mixShape_one,w,zero_smul,zero_add]
      have hr : rightWeight (g l) ∈ Icc (0:ℝ) 1 :=
        ⟨le_max_left _ _,max_le zero_le_one (by linarith [(lim l).2])⟩
      exact Or.inr ⟨b,rfl,rightWeight (g l),hr,fun _ _ _ => rfl⟩
    have w : leftWeight (g l) = 0 := max_eq_left (by linarith)
    have r : rightWeight (g l) = 0 := max_eq_left (by linarith)
    exact Or.inl (by rw [w,r,zero_smul,zero_smul,add_zero])

end
end Tame.Ray.Box
