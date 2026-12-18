module
public import Statement

/-!
# Lipschitz continuity of affine data on a finite polygon

For each pair of segments consider both differences as affine functions
on a parameter square. If the first never vanishes, compactness bounds
the quotient of the norms. At a zero both maps vanish. In each quadrant
with this point as origin the homogeneous problem reduces to a single
parameter. The argument allows touching, overlapping and degenerate
segments.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section
namespace PolygonLip

theorem bounded {X : Type} [TopologicalSpace X] {S : Set X} (k : IsCompact S)
    {f g : X → R3} (cf : Continuous f) (cg : Continuous g)
    (nz : ∀ x ∈ S, f x ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ‖g x‖ ≤ L * ‖f x‖ := by
  have c : ContinuousOn (fun x => ‖g x‖ / ‖f x‖) S :=
    cg.norm.continuousOn.div cf.norm.continuousOn (fun x hx => norm_ne_zero_iff.mpr (nz x hx))
  obtain ⟨L,h⟩ := k.bddAbove_image c
  refine ⟨max L 0,le_max_right _ _,fun x hx => ?_⟩
  apply (div_le_iff₀ (norm_pos_iff.mpr (nz x hx))).mp
  exact (h (mem_image_of_mem _ hx)).trans (le_max_left _ _)

def mix (x y : R3) (t : ℝ) := (1-t) • x + t • y

theorem mix_cont (x y : R3) : Continuous (mix x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem centered {x y : R3} {s : ℝ} (zero : mix x y s = 0) (t : ℝ) :
    mix x y t = (t-s) • (y-x) := by
  calc
    _ = mix x y t - mix x y s := by rw [zero,sub_zero]
    _ = _ := by unfold mix; module

theorem line {x y a b : R3}
    (sub : ∀ t ∈ Icc (0:ℝ) 1, mix x y t = 0 → mix a b t = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖mix a b t‖ ≤ L * ‖mix x y t‖ := by
  by_cases no : ∀ t ∈ Icc (0:ℝ) 1, mix x y t ≠ 0
  · exact bounded isCompact_Icc (mix_cont x y) (mix_cont a b) no
  push Not at no
  obtain ⟨s,hs,z⟩ := no
  by_cases eq : y-x = 0
  · refine ⟨0,le_rfl,fun t ht => ?_⟩
    have e : mix x y t = 0 := by rw [centered z,eq,smul_zero]
    rw [sub t ht e,norm_zero,zero_mul]
  have k := norm_pos_iff.mpr eq
  refine ⟨‖b-a‖ / ‖y-x‖,div_nonneg (norm_nonneg _) k.le,fun t _ => ?_⟩
  rw [centered (sub s hs z),centered z,norm_smul,norm_smul,
    mul_left_comm,div_mul_cancel₀ _ k.ne']

theorem cone {x y a b : R3}
    (sub : ∀ t ∈ Icc (0:ℝ) 1, mix x y t = 0 → mix a b t = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ‖u • a + v • b‖ ≤ L * ‖u • x + v • y‖ := by
  obtain ⟨L,hL,h⟩ := line sub
  refine ⟨L,hL,fun u v hu hv => ?_⟩
  rcases (add_nonneg hu hv).eq_or_lt with e|s
  · rw [show u = 0 by linarith,show v = 0 by linarith]
    simp
  let t := v/(u+v)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv s.le,(div_le_one s).mpr (le_add_of_nonneg_left hu)⟩
  have eq (w z : R3) : u • w + v • z = (u+v) • mix w z t := by
    have m : (u+v)*t = v := mul_div_cancel₀ v s.ne'
    rw [mix,smul_add,smul_smul,smul_smul,m,mul_sub,mul_one,m,add_sub_cancel_right]
  rw [eq a b,eq x y,norm_smul_of_nonneg s.le,norm_smul_of_nonneg s.le,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (h t ht) s.le

def tip (b : Bool) : ℝ := if b then 1 else 0

theorem tip_mem (b : Bool) : tip b ∈ Icc (0:ℝ) 1 := by
  cases b <;> simp [tip]

theorem along {x s : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ b : Bool, ∃ r : ℝ, 0 ≤ r ∧ x-s = r*(tip b-s) := by
  rcases lt_trichotomy x s with h|h|h
  · have p := hx.1.trans_lt h
    refine ⟨false,(x-s)/(0-s),div_nonneg_of_nonpos (by linarith) (by linarith),?_⟩
    exact (div_mul_cancel₀ _ (by linarith : (0:ℝ)-s ≠ 0)).symm
  · exact ⟨false,0,le_rfl,by rw [h,sub_self,zero_mul]⟩
  · have p := h.trans_le hx.2
    refine ⟨true,(x-s)/(1-s),div_nonneg (by linarith) (by linarith),?_⟩
    exact (div_mul_cancel₀ _ (by linarith : (1:ℝ)-s ≠ 0)).symm

theorem stays {x a t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : x + t*(a-x) ∈ Icc (0:ℝ) 1 := by
  have h := convex_Icc (0:ℝ) 1 hx ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul,show (1-t)*x+t*a = x+t*(a-x) by ring] using h


/-- If two affine parametrizations meet, their differences from the
common point depend linearly on the parameter increments. -/
theorem two_center {x y a b : R3} {s t : ℝ}
    (zero : mix x y s = mix a b t) (u v : ℝ) :
    mix x y u - mix a b v = (u-s) • (y-x) + (v-t) • (a-b) := by
  calc
    _ = mix x y u - mix x y s - (mix a b v - mix a b t) := by
      rw [zero]; abel
    _ = _ := by unfold mix; module

def way (x y : R3) (s : ℝ) (k : Bool) := (tip k-s) • (y-x)

theorem rays {x y a b : R3} {s t : ℝ} (zero : mix x y s = mix a b t)
    {u v r w : ℝ} {i j : Bool} (hu : u-s = r*(tip i-s)) (hv : v-t = w*(tip j-t)) :
    mix x y u - mix a b v = r • way x y s i + w • way b a t j := by
  rw [two_center zero,hu,hv,mul_smul,mul_smul]; rfl

theorem ray_mix {x y a b : R3} {s t : ℝ} (zero : mix x y s = mix a b t)
    (i j : Bool) (r : ℝ) :
    mix x y (s+(1-r)*(tip i-s)) - mix a b (t+r*(tip j-t)) =
      mix (way x y s i) (way b a t j) r :=
  rays zero (add_sub_cancel_left _ _) (add_sub_cancel_left _ _)

theorem pair (x y a b u v c d : R3)
    (respect : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, mix x y s = mix a b t →
      mix u v s = mix c d t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖mix u v s - mix c d t‖ ≤ L * ‖mix x y s - mix a b t‖ := by
  by_cases no : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, mix x y s ≠ mix a b t
  · obtain ⟨L,hL,h⟩ := bounded
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
      (((mix_cont x y).comp continuous_fst).sub ((mix_cont a b).comp continuous_snd))
      (((mix_cont u v).comp continuous_fst).sub ((mix_cont c d).comp continuous_snd))
      (fun w hw => sub_ne_zero.mpr (no _ hw.1 _ hw.2))
    exact ⟨L,hL,fun s hs t ht => h (s,t) ⟨hs,ht⟩⟩
  push Not at no
  obtain ⟨s,hs,t,ht,z⟩ := no
  have e := respect s hs t ht z
  have each (k : Bool × Bool) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ l r : ℝ, 0 ≤ l → 0 ≤ r →
      ‖l • way u v s k.1 + r • way d c t k.2‖ ≤
        L * ‖l • way x y s k.1 + r • way b a t k.2‖ := by
    apply cone
    intro r hr h
    have h' := stays hs (tip_mem k.1) (show 1-r ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩)
    have t' := stays ht (tip_mem k.2) hr
    rw [← ray_mix z,sub_eq_zero] at h
    rw [← ray_mix e,sub_eq_zero]
    exact respect _ h' _ t' h
  choose L l h using each
  obtain ⟨C,upper⟩ := (finite_range L).bddAbove
  refine ⟨C,(l (false,false)).trans (upper (mem_range_self _)),fun s' hs' t' ht' => ?_⟩
  obtain ⟨i,l',hl,es⟩ := along (s := s) hs'
  obtain ⟨j,r',hr,et⟩ := along (s := t) ht'
  rw [rays e es et,rays z es et]
  exact (h (i,j) l' r' hl hr).trans
    (mul_le_mul_of_nonneg_right (upper (mem_range_self _)) (norm_nonneg _))

end PolygonLip
open PolygonLip

/-- Uniform control for all pairs of parameters in any two pieces. The
compatibility condition also handles repeated vertices and overlaps. -/
theorem polygon_lip_pairs {ι : Type} [Finite ι] (a b u v : ι → R3)
    (respect : ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      mix (a i) (b i) s = mix (a j) (b j) t → mix (u i) (v i) s = mix (u j) (v j) t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖mix (u i) (v i) s - mix (u j) (v j) t‖ ≤
        L * ‖mix (a i) (b i) s - mix (a j) (b j) t‖ := by
  choose L _ h using fun k : ι × ι => pair (a k.1) (b k.1) (a k.2) (b k.2)
    (u k.1) (v k.1) (u k.2) (v k.2) (respect k.1 k.2)
  obtain ⟨C,upper⟩ := (finite_range L).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun i j s hs t ht => ?_⟩
  exact (h (i,j) s hs t ht).trans (mul_le_mul_of_nonneg_right
    ((upper (mem_range_self _)).trans (le_max_left _ _)) (norm_nonneg _))

/-- A function affine along finitely many segments is Lipschitz on
their union. No assumption about how the segments meet is required. -/
theorem polygon_lip {S : Set R3} (f : R3 → R3) {ι : Type} [Finite ι] (a b : ι → R3)
    (cover : S = ⋃ i, segment ℝ (a i) (b i))
    (aff : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f ((1-t) • a i + t • b i) = (1-t) • f (a i) + t • f (b i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ L*‖x-y‖ := by
  have eq (i) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      f (mix (a i) (b i) t) = mix ((f ∘ a) i) ((f ∘ b) i) t := aff i t ht.1 ht.2
  obtain ⟨L,hL,h⟩ := polygon_lip_pairs a b (f ∘ a) (f ∘ b) (fun i j s hs t ht e =>
    (eq i s hs).symm.trans ((congrArg f e).trans (eq j t ht)))
  have params {x} (hx : x ∈ S) : ∃ i, ∃ t ∈ Icc (0:ℝ) 1, mix (a i) (b i) t = x := by
    rw [cover,mem_iUnion] at hx
    obtain ⟨i,hi⟩ := hx
    rw [segment_eq_image] at hi
    exact ⟨i,hi⟩
  refine ⟨L,hL,fun x hx y hy => ?_⟩
  obtain ⟨i,s,hs,rfl⟩ := params hx
  obtain ⟨j,t,ht,rfl⟩ := params hy
  rw [eq i s hs,eq j t ht]
  exact h i j s hs t ht

end
end WeakSakuma
end
