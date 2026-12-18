module
public import Polygonal
public import SmallMove
public import PolygonLip

/-!
# Sliding a corner across an empty triangle

The coefficient of the moving vertex is single-valued even when the
two sides have become collinear at the midpoint of the opposite edge.
At each time this coefficient gives an affine velocity on every edge.
A local isotopy over a short interval therefore follows from a Lipschitz
extension, and connectedness of the parameter interval suffices to join
the motions.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

namespace Corner

def lerp (a b : R3) (s : ℝ) := (1-s) • a + s • b
def mid (a b : R3) := lerp a b (1/2)
def endpt (a b : R3) (i : Bool) := if i then b else a
def tip (a x b : R3) (t : I) := lerp x (mid a b) t.val
def side (a x b : R3) (t : I) (i : Bool) (s : ℝ) :=
  lerp (endpt a b i) (tip a x b t) s
def pair (a x b : R3) (t : I) :=
  segment ℝ a (tip a x b t) ∪ segment ℝ (tip a x b t) b

@[simp] theorem lerp_zero (a b : R3) : lerp a b 0 = a := by simp [lerp]
@[simp] theorem lerp_one (a b : R3) : lerp a b 1 = b := by simp [lerp]

theorem lerp_mem (a b : R3) {s : ℝ} (hs : s ∈ I) : lerp a b s ∈ segment ℝ a b :=
  ⟨1-s,s,sub_nonneg.mpr hs.2,hs.1,by ring,rfl⟩

theorem pair_iff {a x b z : R3} {t : I} :
    z ∈ pair a x b t ↔ ∃ i : Bool, ∃ s : ℝ, s ∈ I ∧ side a x b t i s = z := by
  unfold pair
  rw [segment_symm ℝ (tip a x b t) b,segment_eq_image,segment_eq_image]
  constructor
  · rintro (m|m)
    · exact ⟨false,m⟩
    exact ⟨true,m⟩
  rintro ⟨i,h⟩
  cases i
  · exact Or.inl h
  exact Or.inr h

theorem mid_union (a b : R3) :
    segment ℝ a (mid a b) ∪ segment ℝ (mid a b) b = segment ℝ a b := by
  have hm : mid a b ∈ segment ℝ a b := lerp_mem a b (by constructor <;> norm_num)
  apply Set.Subset.antisymm
  · have c := convex_segment (𝕜 := ℝ) a b
    exact union_subset (c.segment_subset (left_mem_segment _ _ _) hm)
      (c.segment_subset hm (right_mem_segment _ _ _))
  intro z hz
  rw [segment_eq_image] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  rcases le_total s (1/2) with l|l
  · left
    rw [segment_eq_image]
    refine ⟨2*s,⟨by linarith [hs.1],by linarith⟩,?_⟩
    unfold mid lerp
    module
  right
  rw [segment_eq_image]
  refine ⟨2*s-1,⟨by linarith,by linarith [hs.2]⟩,?_⟩
  unfold mid lerp
  module

variable {a x b : R3} {R : Set R3}

theorem in_triangle (a x b : R3) (t : I) (i : Bool) {s : ℝ} (hs : s ∈ I) :
    side a x b t i s ∈ convexHull ℝ ({a,x,b} : Set R3) := by
  have c := convex_convexHull ℝ ({a,x,b} : Set R3)
  have h := subset_convexHull ℝ ({a,x,b} : Set R3)
  have m : mid a b ∈ convexHull ℝ ({a,x,b} : Set R3) :=
    c.segment_subset (h (show a ∈ _ from by simp)) (h (show b ∈ _ from by simp))
      (lerp_mem a b (by constructor <;> norm_num))
  have u : tip a x b t ∈ convexHull ℝ ({a,x,b} : Set R3) :=
    c.segment_subset (h (show x ∈ _ from by simp)) m (lerp_mem _ _ t.property)
  exact c.segment_subset (h (show endpt a b i ∈ _ from by cases i <;> simp [endpt]))
    u (lerp_mem _ _ hs)

def beta (i : Bool) (s t : ℝ) : ℝ :=
  (if i then 1-s else 0) + s*t/2

theorem coords (a x b : R3) (t : I) (i : Bool) (s : ℝ) :
    side a x b t i s = a + beta i s t.val • (b-a) + (s*(1-t.val)) • (x-a) := by
  cases i <;> simp only [side,endpt,tip,mid,lerp,beta,if_true,Bool.false_eq_true,if_false] <;> module

theorem unique
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0)
    {t : I} {i j : Bool} {s r : ℝ} (hs : s ∈ I) (hr : r ∈ I)
    (eq : side a x b t i s = side a x b t j r) : s = r := by
  rw [coords,coords] at eq
  have e : (beta i s t.val-beta j r t.val) • (b-a) +
      (s*(1-t.val)-r*(1-t.val)) • (x-a) = (0:R3) := by
    rw [sub_smul,sub_smul]
    exact (show _ = (a + beta i s t.val • (b-a) + (s*(1-t.val)) • (x-a)) -
      (a + beta j r t.val • (b-a) + (r*(1-t.val)) • (x-a)) by abel).trans (sub_eq_zero.mpr eq)
  obtain ⟨h₁,h₂⟩ := ind _ _ e
  by_cases et : t.val = 1
  · rw [et] at h₁
    cases i <;> cases j <;> norm_num [beta] at h₁ <;> linarith [hs.2,hr.2]
  exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm et)) (sub_eq_zero.mp h₂)

/-- A shared value of the parameter extends the edge coordinate to
a function on space. Its values away from the polygon will not be used. -/
theorem coordinate
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0)
    (clear : ∀ z ∈ R, z ∈ convexHull ℝ ({a,x,b} : Set R3) → z = a ∨ z = b)
    (t : I) :
    ∃ u : R3 → ℝ, (∀ z ∈ R, u z = 0) ∧
      ∀ i s, s ∈ I → u (side a x b t i s) = s := by
  classical
  let u (z : R3) := if h : z ∈ pair a x b t then
    (pair_iff.mp h).choose_spec.choose else 0
  have side_eq (i : Bool) (s : ℝ) (hs : s ∈ I) : u (side a x b t i s) = s := by
    have k := pair_iff.mpr (show ∃ j : Bool, ∃ r : ℝ, r ∈ I ∧ side a x b t j r =
      side a x b t i s from ⟨i,s,hs,rfl⟩)
    have e := (pair_iff.mp k).choose_spec.choose_spec
    unfold u
    rw [dif_pos k]
    exact unique ind e.1 hs e.2
  refine ⟨u,fun z hz => ?_,side_eq⟩
  by_cases k : z ∈ pair a x b t
  · obtain ⟨i,s,hs,h⟩ := pair_iff.mp k
    have m := in_triangle a x b t i hs
    rw [h] at m
    rcases clear z hz m with rfl|rfl
    · simpa only [side,lerp_zero,endpt,if_false,Bool.false_eq_true] using
        side_eq false 0 (by constructor <;> norm_num)
    simpa only [side,lerp_zero,endpt,if_true] using side_eq true 0 (by constructor <;> norm_num)
  exact dif_neg k

theorem velocities
    (hr : Polygonal R)
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0)
    (clear : ∀ z ∈ R, z ∈ convexHull ℝ ({a,x,b} : Set R3) → z = a ∨ z = b)
    (t : I) :
    ∃ (v : R3 → R3) (L : ℝ), 0 ≤ L ∧
      (∀ p ∈ R ∪ pair a x b t, ∀ q ∈ R ∪ pair a x b t, ‖v p - v q‖ ≤ L * ‖p - q‖) ∧
      (∀ p ∈ R, v p = 0) ∧
      ∀ i s, s ∈ I → v (side a x b t i s) = s • (mid a b - x) := by
  obtain ⟨u,zero,par⟩ := coordinate ind clear t
  let v := fun z => u z • (mid a b - x)
  have stat (z) (h : z ∈ R) : v z = 0 := by simp [v,zero z h]
  have move (i) (s) (hs : s ∈ I) : v (side a x b t i s) = s • (mid a b - x) := by
    simp only [v,par i s hs]
  have base (i) : v (endpt a b i) = 0 := by
    simpa only [side,lerp_zero,zero_smul] using move i 0 (by constructor <;> norm_num)
  have head : v (tip a x b t) = mid a b - x := by
    simpa only [side,lerp_one,one_smul] using move false 1 (by constructor <;> norm_num)
  obtain ⟨ι,_,p,q,c⟩ := hr
  let l := Sum.elim p (endpt a b)
  let r := Sum.elim q (fun _ : Bool => tip a x b t)
  have cover : R ∪ pair a x b t = ⋃ i, segment ℝ (l i) (r i) := by
    rw [iUnion_sum]
    refine congrArg₂ (· ∪ ·) c ?_
    ext z
    rw [pair_iff,mem_iUnion]
    exact exists_congr (fun i => by
      rw [segment_eq_image]
      rfl)
  suffices ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ R ∪ pair a x b t, ∀ w ∈ R ∪ pair a x b t,
      ‖v z - v w‖ ≤ L * ‖z - w‖ by
    obtain ⟨L,hL,lip⟩ := this
    exact ⟨v,L,hL,lip,stat,move⟩
  apply polygon_lip v l r cover
  rintro (i|i) s s0 s1
  · have sub : segment ℝ (p i) (q i) ⊆ R := by rw [c]; exact subset_iUnion (fun j => segment ℝ (p j) (q j)) i
    change v (lerp (p i) (q i) s) = (1-s) • v (p i) + s • v (q i)
    rw [stat _ (sub (lerp_mem _ _ ⟨s0,s1⟩)),stat _ (sub (left_mem_segment _ _ _)),
      stat _ (sub (right_mem_segment _ _ _)),smul_zero,smul_zero,zero_add]
  change v (side a x b t i s) = (1-s) • v (endpt a b i) + s • v (tip a x b t)
  rw [move _ _ ⟨s0,s1⟩,base,head,smul_zero,zero_add]

theorem short_motion (S : Set R3) (v : R3 → R3) (L : ℝ) (hL : 0 ≤ L)
    (lip : ∀ p ∈ S, ∀ q ∈ S, ‖v p - v q‖ ≤ L * ‖p - q‖)
    (r : ℝ) (small : ‖r‖ * L < 1) :
    AmbientIsotopic S ((fun z => z + r • v z) '' S) := by
  let f := fun z : S => z.val
  let g := fun z : S => z.val + r • v z.val
  have fS : range f = S := Subtype.range_val
  have gS : range g = (fun z => z + r • v z) '' S := by
    change range ((fun z => z + r • v z) ∘ f) = _
    rw [range_comp,fS]
  suffices AmbientIsotopic (range f) (range g) by rwa [fS,gS] at this
  apply small_move f g (‖r‖*L) (mul_nonneg (norm_nonneg _) hL) small
  intro p q
  simp only [g,f,add_sub_cancel_left,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lip _ p.property _ q.property) (norm_nonneg _)

theorem nearby
    (hr : Polygonal R)
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0)
    (clear : ∀ z ∈ R, z ∈ convexHull ℝ ({a,x,b} : Set R3) → z = a ∨ z = b)
    (t : I) : ∀ᶠ w : I in 𝓝 t, AmbientIsotopic (R ∪ pair a x b t) (R ∪ pair a x b w) := by
  obtain ⟨v,L,hL,lip,zero,move⟩ := velocities hr ind clear t
  have c : Continuous (fun w : I => ‖w.val - t.val‖ * L) :=
    (continuous_subtype_val.sub continuous_const).norm.mul continuous_const
  apply (c.continuousAt.eventually_lt continuousAt_const
    (show ‖t.val - t.val‖ * L < 1 from by simp)).mono
  intro w hw
  let F := fun z : R3 => z + (w.val-t.val) • v z
  have stat : F '' R = R := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [F,zero y hy,smul_zero,add_zero] using hy
    intro hz
    exact ⟨z,hz,by simp only [F,zero z hz,smul_zero,add_zero]⟩
  have flow (i s) (hs : s ∈ I) : F (side a x b t i s) = side a x b w i s := by
    unfold F
    rw [move i s hs]
    unfold side tip lerp
    module
  have shift : F '' pair a x b t = pair a x b w := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,s,hs,rfl⟩ := pair_iff.mp hy
      exact pair_iff.mpr ⟨i,s,hs,(flow i s hs).symm⟩
    intro hz
    obtain ⟨i,s,hs,rfl⟩ := pair_iff.mp hz
    exact ⟨_,pair_iff.mpr ⟨i,s,hs,rfl⟩,flow i s hs⟩
  have m : AmbientIsotopic (R ∪ pair a x b t) (F '' (R ∪ pair a x b t)) :=
    short_motion _ v L hL lip _ hw
  rwa [image_union,stat,shift] at m

end Corner

/-- Slide the corner x through its triangle onto the midpoint of ab,
keeping every point of the rest of the polygon fixed. -/
theorem corner_slide {R : Set R3} {a x b : R3}
    (hr : Polygonal R)
    (ind : ∀ s t : ℝ, s • (b-a) + t • (x-a) = 0 → s = 0 ∧ t = 0)
    (clear : ∀ z ∈ R, z ∈ convexHull ℝ ({a,x,b} : Set R3) → z = a ∨ z = b) :
    AmbientIsotopic (R ∪ (segment ℝ a x ∪ segment ℝ x b)) (R ∪ segment ℝ a b) := by
  have m := AmbientIsotopic.of_local (fun t => R ∪ Corner.pair a x b t)
    (Corner.nearby hr ind clear) 0 1
  have h0 : Corner.tip a x b 0 = x := Corner.lerp_zero _ _
  have h1 : Corner.tip a x b 1 = Corner.mid a b := Corner.lerp_one _ _
  simpa only [Corner.pair,h0,h1,Corner.mid_union] using m

end
end WeakSakuma
end
