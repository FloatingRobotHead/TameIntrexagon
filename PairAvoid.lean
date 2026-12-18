module

public import Tame.ThinFrames

@[expose] public section

/-! Two independent weights. The first misses a countable set of compact
cuts. The second misses what remains of each compact piece on the first
level. Everything descends across the annulus seam. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def Cuttable (S : Set B) : Prop :=
  ∃ F : ℕ → Set B, (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i)) ∧
    ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T

variable (K : Knot) {τ w : ℝ}

def clock (w : ℝ) (x : FrameBase τ) : Fin 4 → ℝ :=
  ![start x false,start x false + gap w x false,start x true,start x true + gap w x true]

theorem clock_continuous (w : ℝ) (j : Fin 4) :
    Continuous (fun x : FrameBase τ => clock w x j) := by
  fin_cases j
  · exact start_continuous false
  · exact (start_continuous false).add (gap_continuous w false)
  · exact start_continuous true
  · exact (start_continuous true).add (gap_continuous w true)

theorem clock_vertices (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    K.curve (clock w x j) = vertices K w x j := by fin_cases j <;> rfl

theorem clock_injective (hs : w < 1/2) : Function.Injective (clock (τ := τ) w) := by
  intro x y eq
  have a : x.1.1.val = y.1.1.val := congrFun eq 0
  have b : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val := congrFun eq 2
  have c : x.1.1.val + gap w x false = y.1.1.val + gap w y false := congrFun eq 1
  have d : x.1.1.val+x.1.2.val+gap w x true = y.1.1.val+y.1.2.val+gap w y true := congrFun eq 3
  refine Prod.ext (Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))) ?_
  funext i
  have e : gap w x i = gap w y i := by cases i <;> linarith
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel e))

private def halfBase (τ : ℝ) (i : Bool) : Set (FrameBase τ) :=
  if i then {x | x.1.1.val ≤ 1/2} else {x | 1/2 ≤ x.1.1.val}

private theorem closedHalf (τ : ℝ) (i : Bool) : IsClosed (halfBase τ i) := by
  cases i
  · exact isClosed_le continuous_const continuous_fst.fst.subtype_val
  · exact isClosed_le continuous_fst.fst.subtype_val continuous_const

private theorem uniqueHalf (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) (i : Bool) :
    InjOn (vertices K w) (halfBase τ i) := by
  intro x hx y hy h
  have aux {a b : ℝ} (ab : a < b+1) (ba : b < a+1) (e : K.curve a = K.curve b) : a = b := by
    rcases lt_trichotomy a b with l|l|l
    · exact (knot_distinct K l ba e).elim
    · exact l
    exact (knot_distinct K l ab e.symm).elim
  have aa : x.1.1.val = y.1.1.val := by
    apply aux _ _ (show K.curve x.1.1.val = K.curve y.1.1.val from congrFun h 0)
    all_goals
      cases i <;> simp only [halfBase, Bool.false_eq_true,if_false,if_true,mem_setOf_eq] at hx hy <;>
        linarith [x.1.1.property.1,x.1.1.property.2,y.1.1.property.1,y.1.1.property.2]
  have bb : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val := by
    apply aux _ _ (show K.curve (x.1.1.val + x.1.2.val) = K.curve (y.1.1.val+y.1.2.val)
      from congrFun h 2)
    all_goals linarith [x.1.2.property.1,x.1.2.property.2,y.1.2.property.1,y.1.2.property.2]
  apply clock_injective hs
  funext j
  apply aux _ _ ((clock_vertices K w x j).trans ((congrFun h j).trans (clock_vertices K w y j).symm))
  all_goals
    fin_cases j <;> dsimp [clock,start] <;>
      linarith [(gap_mem hs x true).1,(gap_mem hs x true).2,(gap_mem hs x false).1,
        (gap_mem hs x false).2,(gap_mem hs y true).1,(gap_mem hs y true).2,
        (gap_mem hs y false).1,(gap_mem hs y false).2]

variable {ι : Type*} [Countable ι]

theorem miss_frames (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (i : Bool) {L : ℝ} (hL : 0 < L) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ IsTotallyDisconnected (S j)) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x i * C x = L → ∀ j, x ∉ S j := by
  let B := range (vertices K (τ := τ) w)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range (vertices_continuous K w))
  let π : C(FrameBase τ,B) :=
    ⟨rangeFactorization (vertices K w),(vertices_continuous K w).subtype_mk _⟩
  let g : C(FrameBase τ,ℝ) := ⟨fun x => growth K hw hs x i,growth_continuous K hw hs i⟩
  have fact : Function.FactorsThrough g π :=
    fun x y h => growth_eq_of_vertices K hw hs (x := x) (y := y) (congrArg Subtype.val h) i
  have quot : IsQuotientMap π := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) π.continuous
  let E (j : ι × Bool) := S j.1 ∩ halfBase τ j.2
  have ce (j) : IsCompact (E j) := (small j.1).1.inter_right (closedHalf τ j.2)
  have de (j) : IsTotallyDisconnected (π '' E j) := by
    letI : CompactSpace (E j) := isCompact_iff_compactSpace.mp (ce j)
    let f : E j → B := fun x => π x.val
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (uniqueHalf K ht hw hs j.2 x.property.2 y.property.2 (congrArg Subtype.val e))
    have cf : Continuous f := π.continuous.comp continuous_subtype_val
    have im : π '' E j = range f := by
      ext z
      exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
    rw [im,(cf.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
      totallyDisconnectedSpace_subtype_iff]
    exact fun _ sub => (small j.1).2 _ (sub.trans inter_subset_left)
  obtain ⟨f,hf,avoid⟩ := avoid_levels (quot.lift g fact) (quot.lift g fact).continuous hL
    (fun j => π '' E j) (fun j => (ce j).image π.continuous) de
  refine ⟨f ∘ π, f.continuous.comp π.continuous,?_,fun x => hf _,?_⟩
  · intro d u
    exact congrArg f (show π (topEdge d,u) = π (bottom d,u) from
      Subtype.ext (vertices_seam K w d u))
  intro x eq j hx
  have ex : ∃ k, x ∈ halfBase τ k := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨k,hk⟩ := ex
  exact avoid (j,k) (π x) ⟨x,⟨hx,hk⟩,rfl⟩
    ((congrArg (fun z => z * f (π x)) (DFunLike.congr_fun (quot.lift_comp g fact) x)).trans eq)

theorem avoid_pair (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {L : ℝ} (hL : 0 < L) (S : ι → Set (FrameBase τ))
    (small : ∀ j, IsCompact (S j) ∧ Cuttable (S j)) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L) → ∀ j, x ∉ S j := by
  choose F smallF thin using fun j => (small j).2
  obtain ⟨f,cf,sf,bf,off⟩ := miss_frames K ht hw hs false hL
    (fun p : ι × ℕ => F p.1 p.2) (fun p => smallF _ _)
  let E (j) := S j ∩ {x | growth K hw hs x false * f x = L}
  have good (j) : IsCompact (E j) ∧ IsTotallyDisconnected (E j) := by
    refine ⟨(small j).1.inter_right (isClosed_eq ((growth_continuous K hw hs false).mul cf)
      continuous_const),thin j (E j) inter_subset_left ?_⟩
    exact fun n x h => off x h.2 (j,n)
  obtain ⟨g,cg,sg,bg,avoid⟩ := miss_frames K ht hw hs true hL E good
  refine ⟨fun i => if i then g else f,?_,?_,?_,fun x eq j h => avoid x (eq true) j ⟨h,eq false⟩⟩
  · intro i; cases i; exact cf; exact cg
  · intro i; cases i; exact sf; exact sg
  · intro i; cases i; exact bf; exact bg

end
end Tame.Ray.Box
