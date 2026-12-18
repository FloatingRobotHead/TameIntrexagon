module

public import OrderExtension
public import PairCoordinates
public import Tame.TriangleTest
public import Tame.Affine

@[expose] public section
namespace Tame.Direct
open Set PairArc Triangle
noncomputable section
def L (A B : Space) := edge A B '' Icc (0:ℝ) 1
def T (A B C : Space) : Set Space :=
  {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ p = a • A + b • B + c • C}
def Easy (S : Set Space) := ∃ F : Space ≃ₜ Space, F '' S = roundCircle
def Basis4 (A B C D : Space) := Submodule.span ℝ {B-A,C-A,D-A} = ⊤

lemma compactL (A B : Space) : IsCompact (L A B) :=
  isCompact_Icc.image (by unfold edge; fun_prop)

lemma LE (F : Space ≃ᵃ[ℝ] Space) (A B : Space) :
    F '' L A B = L (F A) (F B) := by
  rw [L,L,image_image]
  apply image_congr
  intro t _
  rw [affine_formula F (edge A B t),affine_formula F A,affine_formula F B]
  simp only [edge,map_add,map_smul]
  module

lemma slide {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (u v : X → E) (cu : Continuous u) (cv : Continuous v)
    (eq : ∀ a, (u a).2 = (v a).2)
    (ord : ∀ a b, (u a).2 = (u b).2 → ((u a).1 ≤ (u b).1 ↔ (v a).1 ≤ (v b).1)) :
    ∃ F : E ≃ₜ E, F '' range u = range v := by
  obtain ⟨F,cF,mF,eF⟩ := mono_extension u _ cu cv.fst (fun a b e => (ord a b e).mp)
  obtain ⟨G,cG,mG,eG⟩ := mono_extension v _ cv cu.fst (fun a b e =>
    (ord a b (by rw [eq,eq,e])).mpr)
  have a := add_mono_motion F cF mF (range u)
  have b := add_mono_motion G cG mG (range v)
  rw [← range_comp] at a b
  have h : (fun p : E => (p.1+F p,p.2)) ∘ u = (fun p : E => (p.1+G p,p.2)) ∘ v := by
    funext i
    simp only [Function.comp_apply,eF,eG,eq,add_comm]
  rw [h] at a
  obtain ⟨H,_,_,_,out⟩ := a.trans b.symm
  exact ⟨H 1,out⟩

def roof (t : ℝ) := min (2*t) (2-2*t)
def ridge (t : Time) : E := (roof t,t.val)
def base (t : Time) : E := (0,t.val)

lemma dropRoof (S : Set E) (c : IsCompact S)
    (free : ∀ t : Time, ∀ h : ℝ, 0 ≤ h → h ≤ roof t → (h,(t.val:ℂ)) ∈ S → roof t = 0) :
    ∃ F : E ≃ₜ E, F '' (range ridge ∪ S) = range base ∪ S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp c
  let u : Time ⊕ S → E := Sum.elim ridge Subtype.val
  let v : Time ⊕ S → E := Sum.elim base Subtype.val
  have cu : Continuous u := continuous_sum_dom.mpr ⟨by change Continuous ridge; unfold ridge roof; fun_prop,continuous_subtype_val⟩
  have cv : Continuous v := continuous_sum_dom.mpr ⟨by change Continuous base; unfold base; fun_prop,continuous_subtype_val⟩
  have eq (x) : (u x).2 = (v x).2 := by cases x <;> rfl
  have bounds (t : Time) (x : S) (e : (t.val:ℂ) = x.val.2) :
      roof t = 0 ∨ x.val.1 < 0 ∨ roof t < x.val.1 := by
    by_cases neg : x.val.1 < 0
    · exact Or.inr (Or.inl neg)
    by_cases hi : roof t < x.val.1
    · exact Or.inr (Or.inr hi)
    exact Or.inl (free t _ (le_of_not_gt neg) (le_of_not_gt hi) (by rw [e]; exact x.property))
  have nn (t : Time) : 0 ≤ roof t := le_min (by linarith [t.property.1]) (by linarith [t.property.2])
  have ord (x y) (e : (u x).2 = (u y).2) : (u x).1 ≤ (u y).1 ↔ (v x).1 ≤ (v y).1 := by
    rcases x with t|x <;> rcases y with r|y
    · have tr : t = r := Subtype.ext (Complex.ofReal_injective e)
      subst r; simp
    · change roof t ≤ y.val.1 ↔ 0 ≤ y.val.1
      rcases bounds t y e with h|h|h <;> constructor <;> intro <;> linarith [nn t]
    · change x.val.1 ≤ roof r ↔ x.val.1 ≤ 0
      rcases bounds r x e.symm with h|h|h <;> constructor <;> intro <;> linarith [nn r]
    · rfl
  simpa only [u,v,Set.Sum.elim_range,Subtype.range_coe] using slide u v cu cv eq ord

def X : Space := !₂[0,0,0]
def Y : Space := !₂[1,1/2,0]
def Z : Space := !₂[0,1,0]
def chart (A B C D : Space) : Space →ᵃ[ℝ] Space :=
  AffineMap.const ℝ Space A +
   ((EuclideanSpace.projₗ 0).smulRight ((B-A) - (1/2 : ℝ) • (C-A)) +
    (EuclideanSpace.projₗ 1).smulRight (C-A) +
    (EuclideanSpace.projₗ 2).smulRight (D-A) : Space →ₗ[ℝ] Space).toAffineMap
lemma chart_apply (A B C D p : Space) : chart A B C D p =
    A + (p 0 • ((B-A) - (1/2 : ℝ) • (C-A)) + p 1 • (C-A) + p 2 • (D-A)) := rfl
lemma chartEquiv {A B C D : Space} (b : Basis4 A B C D) :
    ∃ F : Space ≃ᵃ[ℝ] Space, F X = A ∧ F Y = B ∧ F Z = C ∧ F !₂[0,0,1] = D := by
  let F := chart A B C D
  have sur : Function.Surjective F.linear := by
    intro x
    have mem : x ∈ Submodule.span ℝ {B-A,C-A,D-A} := b.symm ▸ Submodule.mem_top
    obtain ⟨p,y,hy,e⟩ := Submodule.mem_span_insert.mp mem
    obtain ⟨q,r,eq⟩ := Submodule.mem_span_pair.mp hy
    refine ⟨!₂[p,q+p/2,r],?_⟩
    change 0 + (p • ((B-A) - (1/2:ℝ) • (C-A)) + (q+p/2) • (C-A) + r • (D-A)) = x
    rw [e,← eq]; module
  have bij := (AffineMap.linear_bijective_iff F).mp (show Function.Bijective F.linear from
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩)
  refine ⟨AffineEquiv.ofBijective bij,?_⟩
  change F X = A ∧ F Y = B ∧ F Z = C ∧ F !₂[0,0,1] = D
  simp [F,chart_apply,X,Y,Z,Matrix.cons_val]
end
end Tame.Direct
