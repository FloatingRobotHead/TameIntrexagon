module
public import PeakModel
public import VertexInj

/-!
# Projected formulas and boundary of a cone on the vertex link

A base formula c + u A + v B gives the cone formula
q + t (c - q) + (t u) A + (t v) B, where q is the projected vertex.
Away from the tip, each ray lies on the boundary exactly when its base does.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal HalfSquare unitInterval
open scoped Classical
noncomputable section

private theorem cone_form (q : R3) (g : Box → R3) (form : BoxForm g)
    (k : Peak → R3) (ray : ∀ x t, k (conePoint x t) = (1 - t.val) • q + t.val • g x) : Finite3 k := by
  obtain ⟨d,⟨⟨L,hL,c,a,b,h⟩,⟨M,hM,c',a',b',h'⟩,⟨N,hN,c'',a'',b'',h''⟩⟩,eq⟩ := form
  refine ⟨L × M × N,inferInstance,fun _ => q,fun i => (c i.1,c' i.2.1,c'' i.2.2) - q,
    fun i => (a i.1,a' i.2.1,a'' i.2.2),fun i => (b i.1,b' i.2.1,b'' i.2.2),?_⟩
  intro p
  obtain ⟨x,t,rfl⟩ := cone_surj p
  have hx : x.val ∈ slab := by
    simpa only [slab,mem_setOf_eq,Metric.mem_closedBall,dist_zero_right] using x.property
  obtain ⟨i,hi⟩ := h _ hx
  obtain ⟨j,hj⟩ := h' _ hx
  obtain ⟨l,hl⟩ := h'' _ hx
  have val : g x = (c i,c' j,c'' l) + x.val.1 • (a i,a' j,a'' l) +
      x.val.2 • (b i,b' j,b'' l) := by
    rw [← eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (d x.val).1 = c i + x.val.1 * a i + x.val.2 * b i
      rw [mul_comm x.val.1,mul_comm x.val.2]
      exact hi
    · change (d x.val).2.1 = c' j + x.val.1 * a' j + x.val.2 * b' j
      rw [mul_comm x.val.1,mul_comm x.val.2]
      exact hj
    · change (d x.val).2.2 = c'' l + x.val.1 * a'' l + x.val.2 * b'' l
      rw [mul_comm x.val.1,mul_comm x.val.2]
      exact hl
  refine ⟨(i,j,l),?_⟩
  rw [ray,val]
  simp only [conePoint,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {m : ℤ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

private theorem ray_boundary (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (hv : v ∈ W) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) :
    D.starRay v x h t ∈ H.interiorSetᶜ ↔ t.val = 0 ∨ x ∈ H.interiorSetᶜ := by
  have test (y : H.B.X) : y ∈ H.interiorSetᶜ ↔ ∀ i, (D.e.symm y).val i ≠ 0 → i ∈ W := by
    simpa only [D.e.apply_symm_apply] using bd (D.e.symm y)
  rw [test,test]
  constructor
  · intro r
    by_cases ht : t.val = 0
    · exact Or.inl ht
    right
    intro i hi
    by_cases iv : i = v
    · exact iv.symm ▸ hv
    apply r
    simpa only [D.starRay_coord,if_neg iv,mul_zero,zero_add] using mul_ne_zero ht hi
  intro r i hi
  by_cases iv : i = v
  · exact iv.symm ▸ hv
  rw [D.starRay_coord,if_neg iv,mul_zero,zero_add] at hi
  rcases r with ht|hx
  · exact False.elim (hi (by rw [ht,zero_mul]))
  exact hx i (right_ne_zero_of_mul hi)

theorem peak_face (cf : Continuous F) (ad : P.Adapted m) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (b : Box → ↥(D.opposite v)) (eb : IsClosedEmbedding b)
    (rim : range (b ∘ edge) = {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ})
    (form : BoxForm (D.linkProjection v ∘ b)) (j : Peak → H.B.X)
    (cone : ∀ x t, j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t) :
    Finite3 ((P.e ∘ H.r.q) ∘ j) ∧ ∀ p, j p ∈ H.interiorSetᶜ ↔ p.val.1 = ‖p.val.2‖ := by
  constructor
  · apply cone_form (P.e (H.r.q (D.starTip v))) _ form
    intro x t
    simp only [comp_apply,cone,D.starRay_projection cf ad,linkProjection]
  have base (x : Box) : (b x).val ∈ H.interiorSetᶜ ↔ ‖x.val‖ = 1 := by
    change b x ∈ {y : ↥(D.opposite v) | y.val ∈ H.interiorSetᶜ} ↔ _
    rw [← rim]
    constructor
    · rintro ⟨z,hz⟩
      have e : edge z = x := eb.injective hz
      rw [← e]
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    intro h
    exact ⟨⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using h⟩,rfl⟩
  intro p
  obtain ⟨x,t,rfl⟩ := cone_surj p
  rw [cone,D.ray_boundary v bd hv,base]
  change t.val = 0 ∨ ‖x.val‖ = 1 ↔ t.val = ‖t.val • x.val‖
  rw [norm_smul_of_nonneg t.property.1]
  constructor
  · rintro (h|h)
    · rw [h,zero_mul]
    rw [h,mul_one]
  intro h
  by_cases ht : t.val = 0
  · exact Or.inl ht
  exact Or.inr (mul_left_cancel₀ ht (h.symm.trans (mul_one _).symm))

end
end WeakSakuma.Presentation.Rise.Triangulation
end
