module
public import MarkedPlane
public import PolyImage

/-!
# An exterior arrangement respecting an integer slope

Use the first coordinate on a square to unwind a single circuit. The
slope has finitely many affine formulas on that square, so its range
is the polygonal image of a diameter.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

namespace SlopeSquare
def along (x : Plane) := (x.1+1)/2
def v (m : ℤ) (x : Plane) := rim (m • modOne (along x))
def strip (F : Domain → R3) (m : ℤ) (x : Plane) := slope F m (modOne (along x))

theorem along_mem {x : Plane} (hx : x ∈ slab) : along x ∈ Icc (0:ℝ) 1 := by
  simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at hx
  unfold along
  constructor <;> linarith [hx.1.1,hx.1.2]

theorem along_form : FiniteAffine slab along := by
  apply (FiniteAffine.affine slab (1/2) (1/2) 0).congr
  intro x _
  unfold along
  ring

theorem v_form (m : ℤ) (π : Plane → ℝ)
    (a : ∀ x y t, π (x + t • y) = π x + t * π y) :
    FiniteAffine slab (fun x => π (v m x)) := by
  obtain ⟨ι,fin,u,w,h⟩ := rim_pieces m
  refine FiniteAffine.select (fun i x => π (u i) + π (w i) * along x)
    (fun i => (FiniteAffine.const slab _).add (along_form.smul _)) ?_
  intro x hx
  obtain ⟨i,e⟩ := h (along x) (along_mem hx).1 (along_mem hx).2
  exact ⟨i,by unfold v; rw [e,a,mul_comm]⟩

theorem chart_form (m : ℤ) {g : Domain → ℝ} (cg : ChartCoordinate g) :
    FiniteAffine slab (fun x => g (modOne (along x),v m x)) := by
  have x := v_form m Prod.fst (fun _ _ _ => rfl)
  have y := v_form m Prod.snd (fun _ _ _ => rfl)
  obtain ⟨ι,fin,c,l,a,b,h⟩ := cg
  refine FiniteAffine.select (fun i z => c i + l i * along z + a i * (v m z).1 +
    b i * (v m z).2) (fun i => ?_) (fun z hz => ?_)
  · exact (((FiniteAffine.const slab _).add (along_form.smul _)).add (x.smul _)).add (y.smul _)
  exact h _ (along_mem hz).1 (along_mem hz).2 _ (rim_norm _).le

theorem strip_polyhedral {F : Domain → R3} (cf : Continuous F) (pl : ChartFormulas F) (m : ℤ) :
    PolyhedralMap (strip F m) := by
  have f : Formulas slab (strip F m) :=
    ⟨chart_form m pl.1,chart_form m pl.2.1,chart_form m pl.2.2⟩
  have c : Continuous (slope F m) :=
    cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_const_smul m)))
  have a : Continuous along := by unfold along; fun_prop
  exact f.polyhedral (c.comp (modOne_cont.comp a)).continuousOn

theorem strip_range (F : Domain → R3) (m : ℤ) :
    strip F m '' segment ℝ (-1,0) (1,0) = range (slope F m) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨modOne (along x),rfl⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨u,hu,he⟩ := squareParam_surj (square s)
  have eq : modOne u = s := rim_inj ((square_apply hu).trans he)
  rw [segment_eq_image]
  refine ⟨_,⟨u,hu,rfl⟩,?_⟩
  unfold strip
  apply congrArg (slope F m)
  have e : along ((1-u) • ((-1,0):Plane) + u • ((1,0):Plane)) = u := by
    change ((1-u)*(-1) + u*1 + 1) / 2 = u
    ring
  exact (congrArg modOne e).trans eq

end SlopeSquare

theorem slope_polygonal {F : Domain → R3} (cf : Continuous F) (pl : ChartFormulas F) (m : ℤ) :
    Polygonal (range (slope F m)) := by
  rw [← SlopeSquare.strip_range]
  exact (SlopeSquare.strip_polyhedral cf pl m).segment (by simp [slab,Prod.norm_def])
    (by simp [slab,Prod.norm_def])

theorem marked_arrangement {F : Domain → R3} (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F) (R : ℝ) (m : ℤ) :
    ∃ (J : Type) (_ : Fintype J) (A : Arrangement J), A.region = exterior F R ∧
      (∀ x ∈ A.region, x ∉ inside F R → ∀ y, A.label x ⊆ A.label y → y ∉ inside F R) ∧
      ∀ x ∈ range (slope F m), ∀ y, A.label x ⊆ A.label y → y ∈ range (slope F m) :=
  polygon_arrangement cf hi ho pl R (slope_polygonal cf pl m)

end
end WeakSakuma
end
