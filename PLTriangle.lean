module
public import PLFace

/-!
# A triangular face and its two possible seams

The square-to-simplex map has two affine pieces. The path traversing
the two legs switches at their common vertex. In both constructions
the finite formulas are preserved under composition.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Topology Metric HalfSquare
noncomputable section

private theorem simplex_small (w : Simplex) : w.val ∈ slab := by
  obtain ⟨a,b,c⟩ := w.property
  simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem tri_small : MapsTo triCoord slab slab := by
  intro x hx
  let p : Box := ⟨x,by rw [mem_closedBall,dist_zero_right]; exact hx⟩
  exact simplex_small (tri p)

private theorem tri_form {f : Simplex → R3} (p : SimplexForm f) :
    BoxForm (f ∘ tri) := by
  obtain ⟨d,h,e⟩ := p
  have a := FiniteAffine.fst slab
  have b := FiniteAffine.snd slab
  have form {g : Plane → ℝ} (u : FiniteAffine slab g) :
      FiniteAffine slab (fun x => (2*g x + 1 - min x.1 x.2)/4) := by
    apply ((((u.smul 2).add (FiniteAffine.const slab 1)).sub (a.min b)).smul (1/4)).congr
    intro x _
    ring
  exact ⟨d ∘ triCoord,form_comp h tri_small (form a) (form b),fun x => e (tri x)⟩

theorem Simplicial.Chart.pl_face {V X : Type} [TopologicalSpace X] [T2Space X]
    {q : X → R3} {mark : X → Set V} {a b c : V}
    (t : Simplicial.Chart mark a b c) (p : SimplexForm (q ∘ t.f)) :
    PLFace q (mark ⁻¹' Simplicial.face a b c) (mark ⁻¹' Simplicial.rimCells a b c) := by
  have e := (t.emb.continuous.comp tri_cont).isClosedEmbedding
    (t.emb.injective.comp tri_left.injective)
  refine ⟨t.f ∘ tri,e,(tri_right.surjective.range_comp t.f).trans t.image,?_,tri_form p⟩
  rw [← t.preimage Simplicial.rim_sub t.rim]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨tri (edge x),(tri_edge _).mpr (by
      change ‖x.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using x.property),rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,rfl⟩ := tri_right.surjective w
  have m : x.val ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact (tri_edge _).mp hw
  exact ⟨⟨x.val,m⟩,rfl⟩

theorem SimplexForm.path {f : Simplex → R3} (p : SimplexForm f) (legs : Bool) :
    SideForm (f ∘ Simplicial.path legs) := by
  obtain ⟨d,h,e⟩ := p
  let k (x : Plane) := if legs then (max x.1 0,max (-x.1) 0) else
    ((1+x.1)/2,(1-x.1)/2)
  have sub : MapsTo k slab slab := by
    intro x hx
    have r : x.1 ∈ Icc (-1:ℝ) 1 := by
      simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx
      exact abs_le.mp hx.1
    exact simplex_small (Simplicial.path legs ⟨x.1,r⟩)
  refine ⟨d ∘ k,form_comp h sub ?_ ?_,fun x => e (Simplicial.path legs x)⟩
  · cases legs
    · apply (FiniteAffine.affine slab (1/2) (1/2) 0).congr
      intro x _
      dsimp [k]
      ring
    exact (FiniteAffine.fst slab).max (FiniteAffine.const slab 0)
  cases legs
  · apply (FiniteAffine.affine slab (1/2) (-1/2) 0).congr
    intro x _
    dsimp [k]
    ring
  exact (FiniteAffine.fst slab).neg.max (FiniteAffine.const slab 0)

end
end WeakSakuma.Terminal
end
