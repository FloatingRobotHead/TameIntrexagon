module

public import Ear
public import PairLoop
public import PolygonKnot

@[expose] public section
namespace Tame.Direct
open Set PairArc
noncomputable section
def hom (F : Space ≃ᵃ[ℝ] Space) : Space ≃ₜ Space :=
  ⟨F.toEquiv,F.continuous_of_finiteDimensional,F.symm.continuous_of_finiteDimensional⟩

lemma roof_image : coordinates.symm '' range ridge = L X Y ∪ L Y Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    rcases le_total (2*t.val) (2-2*t.val) with e|e
    · left
      refine ⟨2*t.val,⟨by linarith [t.property.1],by linarith⟩,?_⟩
      ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
    right
    refine ⟨2*t.val-1,⟨by linarith,by linarith [t.property.2]⟩,?_⟩
    ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring
  rintro (⟨s,⟨l,h⟩,rfl⟩|⟨s,⟨l,h⟩,rfl⟩)
  · refine ⟨_,⟨⟨s/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
    have e : 2*(s/2) ≤ 2-2*(s/2) := by linarith
    ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
  refine ⟨_,⟨⟨(1+s)/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
  have e : 2-2*((1+s)/2) ≤ 2*((1+s)/2) := by linarith
  ext i; fin_cases i <;> simp [coordinates,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring

lemma base_image : coordinates.symm '' range base = L X Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨_,t.property,?_⟩
    ext i; fin_cases i <;> simp [coordinates,base,X,Z,edge,Matrix.cons_val]
  rintro ⟨s,h,rfl⟩
  refine ⟨_,⟨⟨s,h⟩,rfl⟩,?_⟩
  ext i; fin_cases i <;> simp [coordinates,base,X,Z,edge,Matrix.cons_val]

lemma ear {A B C D : Space} (b : Basis4 A B C D) (S : Set Space) (c : IsCompact S)
    (free : ∀ p ∈ S, p ∈ T A B C → p=A ∨ p=C)
    (done : Easy (L A C ∪ S)) : Easy ((L A B ∪ L B C) ∪ S) := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  let H := coordinates.symm.trans (hom F)
  have one : H '' range ridge = L (F X) (F Y) ∪ L (F Y) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,roof_image,image_union,LE,LE]
  have two : H '' range base = L (F X) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,base_image,LE]
  have fr (t : Time) (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ roof t)
      (mem : (h,(t.val:ℂ)) ∈ H.symm '' S) : roof t = 0 := by
    obtain ⟨p,hp,ep⟩ := mem
    have eq := (H.symm_apply_eq.mp ep)
    have a := (le_min_iff.mp hi).1
    have d := (le_min_iff.mp hi).2
    have ht : p ∈ T (F X) (F Y) (F Z) := by
      refine ⟨1-t.val-h/2,h,t.val-h/2,by linarith,lo,by linarith,by ring,?_⟩
      rw [eq]
      change F !₂[h,t.val,0] = _
      have e : (!₂[h,t.val,0] : Space) = (1-t.val-h/2) • X + h • Y + (t.val-h/2) • Z := by
        ext i; fin_cases i <;> simp [X,Y,Z,Matrix.cons_val] <;> ring
      rw [e,affine_formula F,affine_formula F X,affine_formula F Y,affine_formula F Z]
      simp only [map_add,map_smul]; module
    rw [eq] at hp ht
    rcases free _ hp ht with e|e
    · have z : t.val = 0 := congrArg (fun q : Space => q 1) (F.injective e)
      norm_num [roof,z]
    have z : t.val = 1 := congrArg (fun q : Space => q 1) (F.injective e)
    norm_num [roof,z]
  obtain ⟨G,g⟩ := dropRoof _ (c.image H.symm.continuous) fr
  obtain ⟨K,k⟩ := done
  refine ⟨H.symm.trans (G.trans (H.trans K)),?_⟩
  change (K ∘ H ∘ G ∘ H.symm) '' _ = _
  rw [← one,image_comp,image_comp,image_comp,image_union,show H.symm '' (H '' range ridge) = range ridge from H.toEquiv.symm_image_image _,g,image_union,two,show H '' (H.symm '' S) = S from H.toEquiv.image_symm_image _,k]
private def triangle : Fin 3 → Space := ![!₂[0,0,0], !₂[0,1,0], !₂[0,0,1]]

private theorem triangle_embedding : Function.Injective (polygonMap triangle) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have a := congrArg (fun v : Space => v 1) e
  have b := congrArg (fun v : Space => v 2) e
  have h := s.property
  have g := t.property
  simp only [mem_Ico] at h g
  fin_cases i <;> fin_cases j
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]

private theorem triangle_unknot : IsUnknot (range (polygonMap triangle)) := by
  obtain ⟨K,e,_⟩ := polygon_knot (n := 0) triangle triangle_embedding
  have zero : ∀ t, K.curve t 0 = 0 := by
    intro t
    obtain ⟨⟨i,s⟩,h⟩ := (show K.curve t ∈ range (polygonMap triangle) by rw [← e]; exact mem_range_self t)
    rw [← h]
    have flat : ∀ j, triangle j 0 = 0 := by intro j; fin_cases j <;> rfl
    simp [polygonMap,edge,flat]
  rw [← e]
  apply PairArc.projected_loop _ K.continuous K.periodic
  intro x hx y hy eq
  apply K.embedded hx hy
  ext i
  fin_cases i
  · exact (zero x).trans (zero y).symm
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

lemma tri {A B C D : Space} (b : Basis4 A B C D) : Easy (L A B ∪ L B C ∪ L C A) := by
  have b' : Basis4 (triangle 0) (triangle 1) (triangle 2) !₂[1,0,0] := by
    apply Triangle.span_of_det₃_ne
    change ((0:ℝ)-0)*((0-0)*(0-0)-(1-0)*(0-0))-(1-0)*((0-0)*(0-0)-(1-0)*(1-0))+(0-0)*((0-0)*(0-0)-(0-0)*(1-0)) ≠ 0
    norm_num
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  obtain ⟨G,g,h,j,_⟩ := chartEquiv b'
  obtain ⟨K,_,_,_,k⟩ := triangle_unknot
  have eq : range (polygonMap triangle) = L (triangle 0) (triangle 1) ∪ L (triangle 1) (triangle 2) ∪ L (triangle 2) (triangle 0) := by
    rw [polygon_trace]
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,e⟩
      fin_cases i
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr e)
      exact Or.inr e
    rintro ((e|e)|e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  refine ⟨(hom F.symm).trans ((hom G).trans (K 1)),?_⟩
  change (K 1 ∘ G ∘ F.symm) '' _ = _
  rw [image_comp,image_comp,← k,eq]
  simp only [image_union,LE,AffineEquiv.symm_apply_apply,g,h,j]
  rfl
end
end Tame.Direct
