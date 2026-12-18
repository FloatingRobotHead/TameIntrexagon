module
public import ClipBlend

/-!
# Injectivity of clipped interpolation

A difference in the axial coordinate perturbs the chord by a uniformly
bounded term times the strip width. Each transverse difference contributes
a convex combination of the two corresponding endpoint directions. The
coefficients for these two combinations need not agree.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

private theorem cut_width {t r : ℝ} (h : r ≤ t) (u : ℝ) :
    -(t-r) ≤ cut t u - cut r u ∧ cut t u - cut r u ≤ t-r := by
  unfold cut
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

private theorem cut_height {u w : ℝ} (h : w ≤ u) (t : ℝ) :
    0 ≤ cut t u - cut t w ∧ cut t u - cut t w ≤ u-w := by
  unfold cut
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

private theorem cut_width_slope (t r u : ℝ) :
    ∃ a ∈ Icc (-1:ℝ) 1, cut t u - cut r u = (t-r)*a := by
  have aux (a b : ℝ) (ab : b < a) :
      ∃ c ∈ Icc (-1:ℝ) 1, cut a u - cut b u = (a-b)*c := by
    have p := sub_pos.mpr ab
    have e := cut_width ab.le u
    exact ⟨_,⟨(le_div_iff₀ p).mpr (by linarith),(div_le_iff₀ p).mpr (by linarith)⟩,
      (mul_div_cancel₀ _ p.ne').symm⟩
  rcases lt_trichotomy r t with h|h|h
  · exact aux t r h
  · exact ⟨0,⟨by norm_num,by norm_num⟩,by rw [h]; ring⟩
  obtain ⟨c,m,e⟩ := aux r t h
  exact ⟨c,m,by linarith⟩

private theorem cut_height_slope (t u w : ℝ) :
    ∃ a ∈ Icc (0:ℝ) 1, cut t u - cut t w = (u-w)*a := by
  have aux (a b : ℝ) (ab : b < a) :
      ∃ c ∈ Icc (0:ℝ) 1, cut t a - cut t b = (a-b)*c := by
    have p := sub_pos.mpr ab
    have e := cut_height ab.le t
    exact ⟨_,⟨(le_div_iff₀ p).mpr (by linarith),(div_le_iff₀ p).mpr (by linarith)⟩,
      (mul_div_cancel₀ _ p.ne').symm⟩
  rcases lt_trichotomy w u with h|h|h
  · exact aux u w h
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by rw [h]; ring⟩
  obtain ⟨c,m,e⟩ := aux w u h
  exact ⟨c,m,by linarith⟩

private theorem blend_diff (t r u w : ℝ) (A B : R3) :
    ∃ a ∈ Icc (-1:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1,
    blend t u A B - blend r w A B =
      (t-r) • a • (B-A) + (u-w) • ((1-s) • A + s • B) := by
  obtain ⟨a,ma,ha⟩ := cut_width_slope t r u
  obtain ⟨s,ms,hs⟩ := cut_height_slope r u w
  refine ⟨a,ma,s,ms,?_⟩
  unfold blend
  rw [show cut t u = cut r w + (t-r)*a + (u-w)*s by linarith]
  module

private theorem indep {D A B : R3} {t u v : ℝ} (nz : vol D A B ≠ 0)
    (eq : t • D + u • A + v • B = 0) : t = 0 ∧ u = 0 ∧ v = 0 := by
  have h (E F : R3) : t * vol D E F + u * vol A E F + v * vol B E F = 0 := by
    calc
      _ = vol (t • D + u • A + v • B) E F := by simp [vol]; ring
      _ = 0 := by rw [eq]; simp [vol]
  have self (E F : R3) : vol E E F = 0 := by simp [vol]; ring
  have self' (E F : R3) : vol F E F = 0 := by simp [vol]; ring
  have rot (E F G : R3) : vol F G E = vol E F G := by simp [vol]; ring
  have a := h A B
  have b := h B D
  have c := h D A
  simp only [self,self',mul_zero,add_zero,zero_add] at a b c
  rw [rot D A B] at b
  rw [rot A B D,rot D A B] at c
  exact ⟨(mul_eq_zero.mp a).resolve_right nz,(mul_eq_zero.mp b).resolve_right nz,
    (mul_eq_zero.mp c).resolve_right nz⟩

private theorem compact_uniform {E : Type} [TopologicalSpace E] {K : Set E}
    (hk : IsCompact K) {O : Set (ℝ × E)} (op : IsOpen O) (ok : ∀ p ∈ K, ((0:ℝ),p) ∈ O) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ K, (δ,p) ∈ O := by
  have sub : {(0:ℝ)} ×ˢ K ⊆ O := by
    rintro ⟨a,p⟩ ⟨ha,hp⟩
    obtain rfl : a = 0 := ha
    exact ok p hp
  obtain ⟨U,V,o,_,m,n,good⟩ := generalized_tube_lemma isCompact_singleton hk op sub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (m rfl))] with δ hδ p hp
  exact good (show (δ,p) ∈ U ×ˢ V from ⟨hδ,n hp⟩)

private def tilt (C D A B P Q : R3) (δ a b : ℝ) :=
  D-C + δ • (a • (B-A)) + δ • (b • (Q-P))

private theorem tilt_nz (C D A B P Q : R3) (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (tilt C D A B P Q δ a b) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0 := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let F := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    vol (tilt C D A B P Q p.1 p.2.1 p.2.2.1)
      ((1-p.2.2.2.1) • A + p.2.2.2.1 • B) ((1-p.2.2.2.2) • P + p.2.2.2.2 • Q)
  have hk : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cf : Continuous F := vol_cont (by unfold tilt; fun_prop) (by fun_prop) (by fun_prop)
  have op : IsOpen {p | F p ≠ 0} := isOpen_ne_fun cf continuous_const
  have ok : ∀ p ∈ K, ((0:ℝ),p) ∈ {p | F p ≠ 0} := by
    rintro ⟨a,b,s,t⟩ ⟨_,_,hs,ht⟩
    simpa [F,tilt] using nz s hs t ht
  filter_upwards [compact_uniform hk op ok] with δ hδ a ha b hb s hs t ht
  exact hδ (a,b,s,t) ⟨ha,hb,hs,ht⟩

theorem joinMap_inj (C D A B P Q : R3)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t r u v w z : ℝ,
      joinMap δ C D A B P Q t u v = joinMap δ C D A B P Q r w z →
        t = r ∧ u = w ∧ v = z := by
  filter_upwards [tilt_nz C D A B P Q nz,self_mem_nhdsWithin] with δ hδ hpos t r u v w z eq
  have pos : 0 < δ := hpos
  obtain ⟨a,ha,s,hs,e⟩ := blend_diff t r u w A B
  obtain ⟨b,hb,p,hp,f⟩ := blend_diff t r v z P Q
  have zero :
      (t-r) • tilt C D A B P Q δ a b + (δ*(u-w)) • ((1-s) • A + s • B) +
        (δ*(v-z)) • ((1-p) • P + p • Q) = 0 := by
    calc
      _ = (t-r) • (D-C) + δ • (blend t u A B - blend r w A B) +
          δ • (blend t v P Q - blend r z P Q) := by
          rw [e,f]
          unfold tilt
          module
      _ = joinMap δ C D A B P Q t u v - joinMap δ C D A B P Q r w z := by
          unfold joinMap
          module
      _ = 0 := sub_eq_zero.mpr eq
  obtain ⟨l,m,n⟩ := indep (hδ a ha b hb s hs p hp) zero
  exact ⟨sub_eq_zero.mp l,sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left pos.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp n).resolve_left pos.ne')⟩

private theorem start_blend (t u : ℝ) (A B : R3) :
    ∃ a ∈ Icc (-1:ℝ) 1, blend t u A B = u • A + t • a • (B-A) := by
  obtain ⟨a,ha,e⟩ := cut_width_slope t 0 u
  have z : cut 0 u = 0 := by
    unfold cut
    rw [neg_zero,max_eq_left (min_le_right _ _)]
  rw [z,sub_zero,sub_zero] at e
  refine ⟨a,ha,?_⟩
  unfold blend
  rw [e]
  module

private theorem end_blend (t u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (A B : R3) :
    ∃ a ∈ Icc (-1:ℝ) 1, blend (1-t) u B A = u • A + t • a • (B-A) := by
  obtain ⟨a,ha,e⟩ := cut_width_slope 1 (1-t) u
  have z : cut 1 u = u := by
    unfold cut
    rw [min_eq_left hu.2,max_eq_right hu.1]
  rw [z,sub_sub_cancel] at e
  refine ⟨a,ha,?_⟩
  unfold blend
  rw [show cut (1-t) u = u - t*a by linarith]
  module

private theorem tilt_positive (C D A B P Q : R3) (nz : vol (D-C) A P ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      0 < vol (tilt C D A B P Q δ a b) A P * vol (D-C) A P := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  let F (p : ℝ × ℝ × ℝ) := vol (tilt C D A B P Q p.1 p.2.1 p.2.2) A P * vol (D-C) A P
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cf : Continuous F :=
    (vol_cont (by unfold tilt; fun_prop) continuous_const continuous_const).mul continuous_const
  have op : IsOpen {p | 0 < F p} := isOpen_lt continuous_const cf
  have ok : ∀ p ∈ K, ((0:ℝ),p) ∈ {p | 0 < F p} := by
    intro p _
    simpa [F,tilt,sq] using sq_pos_of_ne_zero nz
  filter_upwards [compact_uniform hk op ok] with δ hδ a ha b hb
  exact hδ (a,b) ⟨ha,hb⟩

/-- Both possible parametrizations of an outgoing segment remain strictly
on its prescribed side of the endpoint cross-section. -/
theorem joinMap_sign (C D A B P Q : R3) (nz : vol (D-C) A P ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
      ∀ y, (y = joinMap δ C D A B P Q t u v ∨ y = joinMap δ D C B A Q P (1-t) u v) →
      0 < t → 0 < vol (y-C) A P * vol (D-C) A P := by
  filter_upwards [tilt_positive C D A B P Q nz] with δ hδ t _ u hu v hv y hy ht
  have ex : ∃ a ∈ Icc (-1:ℝ) 1, ∃ b ∈ Icc (-1:ℝ) 1,
      y-C = t • tilt C D A B P Q δ a b + (δ*u) • A + (δ*v) • P := by
    rcases hy with rfl | rfl
    · obtain ⟨a,ha,ea⟩ := start_blend t u A B
      obtain ⟨b,hb,eb⟩ := start_blend t v P Q
      refine ⟨a,ha,b,hb,?_⟩
      unfold joinMap tilt
      rw [ea,eb]
      module
    · obtain ⟨a,ha,ea⟩ := end_blend t u hu A B
      obtain ⟨b,hb,eb⟩ := end_blend t v hv P Q
      refine ⟨a,ha,b,hb,?_⟩
      unfold joinMap tilt
      rw [ea,eb]
      module
  obtain ⟨a,ha,b,hb,e⟩ := ex
  have lin (X : R3) (r s : ℝ) : vol (t • X + r • A + s • P) A P = t * vol X A P := by
    simp [vol]
    ring
  rw [e,lin,mul_assoc]
  exact mul_pos ht (hδ a ha b hb)

end
end WeakSakuma.Position
end
