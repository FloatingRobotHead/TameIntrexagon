module
public import PLFace

/-!
# An arc extension affine in angle on the complementary path

The prescribed bottom edge may have arbitrary speed. Extend its real
lift by an affine function on the remaining three quarters of the
period. The square coordinate formulas on that part come from finitely
many choices of input side, output side and integer period.
-/
@[expose] public section
namespace WeakSakuma.Terminal.HalfSquare
open Set Topology Function
noncomputable section

private theorem increasing_out {a : I → ℝ} (ca : Continuous a) (ma : StrictMono a)
    (inj : Injective (modOne ∘ a)) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = modOne (a t)) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  have gap : a 1 < a 0 + 1 := by
    by_contra! big
    obtain ⟨t,e⟩ := intermediate_value_univ 0 1 ca (show a 0 + 1 ∈ Icc (a 0) (a 1) from
      ⟨by linarith,big⟩)
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    have ht : t = 0 := inj (by simp [e,modOne_add,one])
    rw [ht] at e
    linarith
  let c := (a 0 + 1 - a 1)/3
  have pos : 0 < c := by unfold c; linarith
  let F := fun x : ℝ => a (quarter x) + max (4*x-1) 0 * c
  have cf : Continuous F := (ca.comp quarter_cont).add (by fun_prop)
  have left (t : I) : F (t.val/4) = a t := by
    unfold F
    rw [quarter_val,max_eq_right (by linarith [t.property.2]),zero_mul,add_zero]
  have ends : F 1 = F 0 + 1 := by
    have e : F 0 = a 0 := by simpa using left 0
    have q : quarter 1 = 1 := by apply Subtype.ext; norm_num [quarter]
    rw [e]
    unfold F c
    rw [q,max_eq_left (by norm_num)]
    ring
  have mono : StrictMonoOn F (Icc 0 1) := by
    intro x hx y hy lt
    have xl := hx.1
    have xq : (quarter x).val = min (4*x) 1 :=
      max_eq_left (le_min (by linarith) zero_le_one)
    have yq : (quarter y).val = min (4*y) 1 :=
      max_eq_left (le_min (by linarith) zero_le_one)
    unfold F
    by_cases l : 4*x < 1
    · apply add_lt_add_of_lt_of_le
      · apply ma
        change (quarter x).val < (quarter y).val
        rw [xq,yq,min_eq_left l.le]
        exact lt_min (by linarith) l
      exact mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) pos.le
    apply add_lt_add_of_le_of_lt
    · apply ma.monotone
      change (quarter x).val ≤ (quarter y).val
      rw [xq,yq]
      exact min_le_min (by linarith) le_rfl
    apply mul_lt_mul_of_pos_right _ pos
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  obtain ⟨g,hg⟩ := one_turn cf mono ends
  refine ⟨g,fun t => ?_,a 1-c,4*c,?_⟩
  · rw [hg _ ⟨by linarith [t.property.1],by linarith [t.property.2]⟩,left]
  rintro x ⟨hx,hx'⟩
  have q : quarter x = 1 := by
    apply Subtype.ext
    change max (min (4*x) 1) 0 = 1
    rw [min_eq_right (by linarith),max_eq_left (by norm_num)]
  rw [hg x ⟨by linarith,hx'⟩]
  unfold F
  rw [q,max_eq_left (by linarith)]
  congr 1
  ring

private theorem arc_out {u : I → T} (cu : Continuous u) (iu : Injective u) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = u t) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  obtain ⟨a,ca,ha⟩ := circle_path_lift u cu
  change ∀ t, modOne (a t) = u t at ha
  have inj : Injective (modOne ∘ a) := (show modOne ∘ a = u from funext ha).symm ▸ iu
  rcases ca.strictMono_of_inj (fun _ _ h => inj (congrArg modOne h)) with m|m
  · obtain ⟨g,e,h⟩ := increasing_out ca m inj
    exact ⟨g,fun t => (e t).trans (ha t),h⟩
  have neg (x : ℝ) : modOne (-x) = -modOne x := AddCircle.coe_neg _
  have mi : StrictMono (fun t => -a t) := fun _ _ e => neg_lt_neg (m e)
  have ni : Injective (modOne ∘ (fun t => -a t)) := by
    intro s t e
    apply inj
    simpa only [comp_apply,neg,neg_inj] using e
  obtain ⟨g,e,A,B,h⟩ := increasing_out ca.neg mi ni
  refine ⟨g.trans (Homeomorph.neg T),fun t => ?_,-A,-B,?_⟩
  · change -g (modOne (t.val/4)) = u t
    rw [e]
    change -modOne (-a t) = u t
    rw [neg,neg_neg,ha]
  intro x hx
  change -g (modOne x) = _
  rw [h x hx,← neg]
  congr 1
  ring

private def outsideParam : Option Bool → Plane → ℝ
  | none => fun p => 3/8 + (1/8)*p.2
  | some false => fun p => 5/8 + (-1/8)*p.1
  | some true => fun p => 7/8 + (-1/8)*p.2

private theorem outside_formula (S : Set Plane) (j : Option Bool) :
    FiniteAffine S (outsideParam j) := by
  rcases j with _|(_|_)
  · exact (FiniteAffine.const S _).add ((FiniteAffine.snd S).smul _)
  · exact (FiniteAffine.const S _).add ((FiniteAffine.fst S).smul _)
  exact (FiniteAffine.const S _).add ((FiniteAffine.snd S).smul _)

private theorem outside_angle {x : ℝ} (h : x ∈ Ioo (1/4:ℝ) 1) :
    ∃ i, outsideParam i (start (modOne x)).val = x := by
  have lo := h.1
  have hi := h.2
  change ∃ i, outsideParam i (rim (modOne (1/2) + modOne x)) = x
  rw [← modOne_add]
  have ang {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : rim (modOne z) = squareParam z := square_apply hz
  by_cases left : x ≤ 1/2
  · refine ⟨none,?_⟩
    rw [ang ⟨by linarith,by linarith⟩]
    unfold squareParam
    split_ifs <;> simp only [outsideParam] <;> linarith
  have one : modOne 1 = 0 := by simpa using modOne_integer 1
  rw [show 1/2+x = x-1/2+1 by ring,modOne_add,one,add_zero,
    ang ⟨by linarith,by linarith⟩]
  by_cases mid : x ≤ 3/4
  · refine ⟨some false,?_⟩
    unfold squareParam
    split_ifs <;> simp only [outsideParam] <;> linarith
  refine ⟨some true,?_⟩
  unfold squareParam
  split_ifs <;> simp only [outsideParam] <;> linarith

private theorem rim_affine_pieces (A B : ℝ) :
    ∃ (J : Type) (_ : Finite J) (u v : J → Plane), ∀ x ∈ Ioo (1/4:ℝ) 1,
      ∃ i, rim (modOne (A+B*x)) = u i + x • v i := by
  obtain ⟨U,V,h⟩ := squareParam_pieces
  let K := ↥(Icc ⌊A - |B|⌋ ⌊A + |B|⌋)
  refine ⟨K × Bool × Bool,inferInstance,
    fun i => U i.2 + (A - i.1.val) • V i.2,fun i => B • V i.2,?_⟩
  rintro x ⟨lo,hi⟩
  have bound : |B*x| ≤ |B| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < x)]
    exact mul_le_of_le_one_right (abs_nonneg _) hi.le
  obtain ⟨l,r⟩ := abs_le.mp bound
  let n : K := ⟨⌊A+B*x⌋,Int.floor_mono (by linarith),Int.floor_mono (by linarith)⟩
  let t := A+B*x - (n.val:ℝ)
  have ht : t ∈ Icc (0:ℝ) 1 := by
    change A+B*x - ↑⌊A+B*x⌋ ∈ Icc (0:ℝ) 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (A+B*x)]⟩
  obtain ⟨i,e⟩ := h t
  refine ⟨(n,i),?_⟩
  rw [show A+B*x = t + (n.val:ℝ) from (sub_add_cancel _ _).symm,modOne_add,modOne_integer,
    add_zero,show rim (modOne t) = squareParam t from square_apply ht,e]
  change U i + t • V i = U i + (A - n.val) • V i + x • B • V i
  unfold t
  module

/-- Extend an arbitrary parametrized arc from the bottom side of a square.
The two remaining coordinate functions on the rest of the rim have finite
affine formulas. -/
theorem pl_arc_extension {u : Side → Rim} (eu : IsEmbedding u) :
    ∃ e : Rim ≃ₜ Rim, (∀ s : Side, e (bottom s) = u s) ∧
      ∀ k : Plane → Plane, (∀ x : Rim, k x.val = (e x).val) →
        FiniteAffine (range rim \ range (fun s : Side => (bottom s).val)) (fun x => (k x).1) ∧
        FiniteAffine (range rim \ range (fun s : Side => (bottom s).val)) (fun x => (k x).2) := by
  obtain ⟨g,hg,A,B,m⟩ := arc_out
    (square.symm.continuous.comp (eu.continuous.comp side_cont))
    (square.symm.injective.comp (eu.injective.comp side_bij.1))
  let e := (start.symm.trans g).trans square
  refine ⟨e,?_,?_⟩
  · intro s
    obtain ⟨t,rfl⟩ := side_bij.2 s
    change square (g (start.symm (bottom (side t)))) = u (side t)
    rw [← start_side,start.symm_apply_apply,hg]
    exact square.apply_symm_apply _
  intro k hk
  obtain ⟨J,fin,U,V,aff⟩ := rim_affine_pieces A B
  let S := range rim \ range (fun s : Side => (bottom s).val)
  have piece (x) (hx : x ∈ S) : ∃ i : J × Option Bool,
      k x = U i.1 + outsideParam i.2 x • V i.1 := by
    obtain ⟨s,rfl⟩ := hx.1
    obtain ⟨t,ht,eq⟩ := AddCircle.eq_coe_Ico (start.symm (square s))
    have h : start (modOne t) = square s := (congrArg start eq).trans (start.apply_symm_apply _)
    have high : 1/4 < t := by
      by_contra! small
      let a : I := ⟨4*t,by constructor <;> linarith [ht.1]⟩
      have at' : a.val/4 = t := by change 4*t/4=t; ring
      apply hx.2
      refine ⟨side a,?_⟩
      change (bottom (side a)).val = rim s
      rw [← start_side,at',h]
      rfl
    have ht' : t ∈ Ioo (1/4:ℝ) 1 := ⟨high,ht.2⟩
    obtain ⟨i,hi⟩ := aff t ht'
    obtain ⟨j,hj⟩ := outside_angle ht'
    refine ⟨(i,j),?_⟩
    change k (square s).val = U i + outsideParam j (square s).val • V i
    rw [hk,← h,hj]
    change rim (g (start.symm (start (modOne t)))) = _
    rw [start.symm_apply_apply,m t ht',hi]
  have scalar (π : Plane → ℝ) (lin : ∀ x y t, π (x + t • y) = π x + t * π y) :
      FiniteAffine S (fun x => π (k x)) := by
    refine FiniteAffine.select (fun i : J × Option Bool => fun x =>
      π (U i.1) + π (V i.1) * outsideParam i.2 x)
      (fun i => (FiniteAffine.const S _).add ((outside_formula S i.2).smul _)) ?_
    intro x hx
    obtain ⟨i,hi⟩ := piece x hx
    exact ⟨i,by rw [hi,lin,mul_comm]⟩
  exact ⟨scalar Prod.fst (fun _ _ _ => rfl),scalar Prod.snd (fun _ _ _ => rfl)⟩

end
end WeakSakuma.Terminal.HalfSquare
end
