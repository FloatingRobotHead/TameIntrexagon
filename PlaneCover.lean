module
public import PlaneTest

/-!
# The PL tube boundary lies in a finite collection of affine planes

One coordinate of a point on a square rim is fixed at one of the two
extreme values. Its chart image consequently lies in a translate of a
space spanned by two vectors, still valid for degenerate formulas.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Radial
noncomputable section

theorem PlaneTest.contains (c a b : R3) :
    ∃ p : PlaneTest, ∀ u v : ℝ, p.eval (c + u • a + v • b) = 0 := by
  let d : Bool → R3 := fun i => if i then a else b
  let V := Submodule.span ℝ (range d)
  have proper : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have h := finrank_le_of_span_eq_top (R := ℝ) (v := d) eq
    rw [Fintype.card_bool] at h
    have dim := r3_dim
    omega
  obtain ⟨L,ne,ker⟩ := V.exists_le_ker_of_lt_top proper
  have la : L a = 0 := ker (Submodule.subset_span (show a ∈ range d from ⟨true,rfl⟩))
  have lb : L b = 0 := ker (Submodule.subset_span (show b ∈ range d from ⟨false,rfl⟩))
  refine ⟨⟨L,ne,L c⟩,fun u v => ?_⟩
  simp [eval,la,lb]

theorem PlaneTest.four (c l a b : R3) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ y : Plane, ‖y‖ = 1 → ∀ t : ℝ,
      ∃ p ∈ S, p.eval (c + t • l + y.1 • a + y.2 • b) = 0 := by
  obtain ⟨p₁,h₁⟩ := PlaneTest.contains (c+a) l b
  obtain ⟨p₂,h₂⟩ := PlaneTest.contains (c-a) l b
  obtain ⟨p₃,h₃⟩ := PlaneTest.contains (c+b) l a
  obtain ⟨p₄,h₄⟩ := PlaneTest.contains (c-b) l a
  refine ⟨{p₁,p₂,p₃,p₄},by simp,fun y hy t => ?_⟩
  have sides : y.1 = 1 ∨ y.1 = -1 ∨ y.2 = 1 ∨ y.2 = -1 := by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_eq_max_neg] at hy
    grind
  rcases sides with h|h|h|h
  · refine ⟨p₁,by simp,?_⟩
    rw [h,show c + t • l + (1:ℝ) • a + y.2 • b = c+a+t • l+y.2 • b by module]
    exact h₁ _ _
  · refine ⟨p₂,by simp,?_⟩
    rw [h,show c + t • l + (-1:ℝ) • a + y.2 • b = c-a+t • l+y.2 • b by module]
    exact h₂ _ _
  · refine ⟨p₃,by simp,?_⟩
    rw [h,show c + t • l + y.1 • a + (1:ℝ) • b = c+b+t • l+y.1 • a by module]
    exact h₃ _ _
  refine ⟨p₄,by simp,?_⟩
  rw [h,show c + t • l + y.1 • a + (-1:ℝ) • b = c-b+t • l+y.1 • a by module]
  exact h₄ _ _

theorem ChartFormulas.common {F : Domain → R3} (pl : ChartFormulas F) :
    ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → R3),
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 →
        ∃ i, F (modOne t,y) = c i + t • l i + y.1 • a i + y.2 • b i := by
  obtain ⟨A,fA,c₁,l₁,a₁,b₁,h₁⟩ := pl.1
  obtain ⟨B,fB,c₂,l₂,a₂,b₂,h₂⟩ := pl.2.1
  obtain ⟨C,fC,c₃,l₃,a₃,b₃,h₃⟩ := pl.2.2
  refine ⟨A × B × C,inferInstance,fun i => (c₁ i.1,c₂ i.2.1,c₃ i.2.2),
    fun i => (l₁ i.1,l₂ i.2.1,l₃ i.2.2),fun i => (a₁ i.1,a₂ i.2.1,a₃ i.2.2),
    fun i => (b₁ i.1,b₂ i.2.1,b₃ i.2.2),fun t h t' y m => ?_⟩
  obtain ⟨i,r⟩ := h₁ t h t' y m
  obtain ⟨j,s⟩ := h₂ t h t' y m
  obtain ⟨k,w⟩ := h₃ t h t' y m
  refine ⟨(i,j,k),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change _ = c₁ i + t*l₁ i + y.1*a₁ i + y.2*b₁ i
    rw [mul_comm t,mul_comm y.1,mul_comm y.2]
    exact r
  · change _ = c₂ j + t*l₂ j + y.1*a₂ j + y.2*b₂ j
    rw [mul_comm t,mul_comm y.1,mul_comm y.2]
    exact s
  change _ = c₃ k + t*l₃ k + y.1*a₃ k + y.2*b₃ k
  rw [mul_comm t,mul_comm y.1,mul_comm y.2]
  exact w

theorem rim_planes {F : Domain → R3} (pl : ChartFormulas F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ s : T, ∀ y : Plane, ‖y‖ = 1 →
      ∃ p ∈ S, p.eval (F (s,y)) = 0 := by
  obtain ⟨ι,fi,c,l,a,b,forms⟩ := pl.common
  choose B fin h using (fun i => PlaneTest.four (c i) (l i) (a i) (b i))
  refine ⟨⋃ i, B i,finite_iUnion fin,fun s y hy => ?_⟩
  obtain ⟨u,v⟩ := squareParam_surj (square s)
  obtain ⟨hu,he⟩ := v
  have eq : modOne u = s := rim_inj ((square_apply hu).trans he)
  obtain ⟨i,hf⟩ := forms u hu.1 hu.2 y hy.le
  obtain ⟨p,hp,e⟩ := h i y hy u
  exact ⟨p,mem_iUnion.mpr ⟨i,hp⟩,by rw [← eq,hf]; exact e⟩

theorem boundary_planes {F : Domain → R3} (pl : ChartFormulas F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ x ∈ F '' Tube, x ∉ F '' OpenTube →
      ∃ p ∈ S, p.eval x = 0 := by
  obtain ⟨S,fin,h⟩ := rim_planes pl
  refine ⟨S,fin,?_⟩
  rintro _ ⟨⟨s,y⟩,hy,rfl⟩ no
  have one : ‖y‖ = 1 := le_antisymm hy (le_of_not_gt fun lt => no ⟨(s,y),lt,rfl⟩)
  exact h s y one

end
end WeakSakuma
end
