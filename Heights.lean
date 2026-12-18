module

public import Ear
public import GeneralPosition

@[expose] public section
namespace Tame.Direct
open Set Triangle Filter Topology
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ
lemma heights {A B C D : Space} (sp : Basis4 A B C D) (a b c d : ℝ) :
    ∃ (H : Form) (s : ℝ), H A-s=a ∧ H B-s=b ∧ H C-s=c ∧ H D-s=d := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv sp
  let G : Form := (b-(a+c)/2) • EuclideanSpace.projₗ 0 + (c-a) • EuclideanSpace.projₗ 1 +
    (d-a) • EuclideanSpace.projₗ 2
  have e (x : Space) : (G.comp F.symm.linear.toLinearMap) (F x) - (-G (F.symm 0)-a) = G x + a := by
    have q := affine_formula F.symm (F x)
    rw [F.symm_apply_apply] at q
    have w := congrArg G q
    rw [map_add] at w
    change G (F.symm.linear (F x)) - _ = _
    linarith
  refine ⟨G.comp F.symm.linear.toLinearMap,-G (F.symm 0)-a,?_⟩
  iterate 4 rw [e]
  change (b-(a+c)/2)*0+(c-a)*0+(d-a)*0+a=a ∧
    (b-(a+c)/2)*1+(c-a)*(1/2)+(d-a)*0+a=b ∧
    (b-(a+c)/2)*0+(c-a)*1+(d-a)*0+a=c ∧
    (b-(a+c)/2)*0+(c-a)*0+(d-a)*1+a=d
  constructor <;> [ring;constructor <;> [ring;constructor <;> ring]]

lemma Lrev (A B : Space) : L A B = L B A := by
  have sub (P Q : Space) : L P Q ⊆ L Q P := by
    rintro _ ⟨s,⟨l,h⟩,rfl⟩
    exact ⟨1-s,⟨by linarith,by linarith⟩,by simp [edge,add_comm]⟩
  exact Subset.antisymm (sub _ _) (sub _ _)

lemma edgeH (H : Form) (s : ℝ) (A B : Space) (t : ℝ) :
    H (edge A B t)-s = (1-t)*(H A-s)+t*(H B-s) := by
  simp only [edge,map_add,map_smul,smul_eq_mul]; ring
lemma triH (H : Form) (s : ℝ) (A B C : Space) {a b c : ℝ} (e : a+b+c=1) :
    H (a • A + b • B + c • C)-s = a*(H A-s)+b*(H B-s)+c*(H C-s) := by
  simp only [map_add,map_smul,smul_eq_mul]; linear_combination s*e

lemma flat {A B C p : Space} {H : Form} {s : ℝ}
    (a : H A-s=0) (b : H B-s=0) (c : H C-s=0) (t : p ∈ T A B C) : H p-s=0 := by
  obtain ⟨_,_,_,_,_,_,n,rfl⟩ := t
  rw [triH H s _ _ _ n,a,b,c]; ring

lemma incident {A B C D p : Space} (sp : Basis4 A B C D) (t : p ∈ T A B C)
    (e : p ∈ L C D ∨ p ∈ L D A) : p=A ∨ p=C := by
  obtain ⟨H,s,a,b,c,d⟩ := heights sp 0 0 0 1
  have f := flat a b c t
  rcases e with ⟨r,_,rfl⟩|⟨r,_,rfl⟩
  · rw [edgeH,c,d] at f
    right; rw [show r = 0 by linarith,edge_zero]
  rw [edgeH,a,d] at f
  left; rw [show r = 1 by linarith,edge_one]

def Hit (A B C D E : Space) := ∃ p ∈ L D E, p ∈ T A B C
abbrev V6 := Fin 6 → Space
def GP (v : V6) := ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) →
    Basis4 (v i) (v j) (v k) (v l)
open WeakSakuma WeakSakuma.Position in
lemma denseGP {v : V6} {P : V6 → Prop} (h : ∀ᶠ w in 𝓝 v, P w) : ∃ w, P w ∧ GP w := by
  let f : (Fin 6 → R3) → V6 := fun p i => !₂[(p i).1,(p i).2.1,(p i).2.2]
  have cf : Continuous f := by
    apply continuous_pi; intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro j
    fin_cases j
    · exact (continuous_apply i).fst
    · exact (continuous_apply i).snd.fst
    exact (continuous_apply i).snd.snd
  let p : Fin 6 → R3 := fun i => (v i 0,v i 1,v i 2)
  have fp : f p = v := by funext i; ext j; fin_cases j <;> rfl
  obtain ⟨S,sub,op,mem⟩ := mem_nhds_iff.mp h
  obtain ⟨q,m,_,g⟩ := simultaneous univ (op.preimage cf) (p:=p) (by exact show f p ∈ S by rwa [fp])
  refine ⟨f q,sub m,?_⟩
  rintro i j k l ⟨a,b,c,d,e,r⟩
  have t := g ⟨j,k,l,i,i,i,mem_univ _,mem_univ _,mem_univ _,d,e,r,⟨a,b,c⟩,⟨a,b,c⟩,⟨a,b,c⟩⟩
  apply span_of_det₃_ne
  change vol (q j-q i) (q k-q i) (q l-q i) ≠ 0 at t
  convert t using 2
  simp [det₃,vol,f,Matrix.cons_val_two]
  <;> ring
end
end Tame.Direct
