module

public import ManyHits
public import BasePlane

@[expose] public section

/-! # A planar curve cannot satisfy the uniform secant condition

A constant translation transverse to the plane moves every secant into
a disjoint parallel plane. Its norm can be chosen equal to the tolerance.
-/
namespace Tame.Ray.Box
open Set

theorem ManyHits.not_planar {K : Knot} (h : ManyHits K Empty) {P : Set Space}
    (hp : IsPlane P) (sub : range K.curve ⊆ P) : False := by
  obtain ⟨H,d,ne,rfl⟩ := hp
  have plane (t : ℝ) : H (K.curve t) = d := sub (mem_range_self t)
  obtain ⟨n,hn⟩ := surjective_of_nonzero_of_finrank_eq_one (K := ℝ) (by simp) ne 1
  have nz : n ≠ 0 := by
    intro e
    simp [e] at hn
  obtain ⟨_,_,_,τ,σ,ht,_,hs,all⟩ := h
  let δ := σ / ‖n‖
  have pos : 0 < δ := div_pos hs (norm_pos_iff.mpr nz)
  let R (p : Base τ × (Empty → Time)) (r : ℝ) := secant K p.1 r + δ • n
  have cR : Continuous R.uncurry :=
    ((secant_continuous K ht).comp (continuous_fst.fst.prodMk continuous_snd)).add
      continuous_const
  have per (t : Icc τ (1-τ)) (u : Empty → Time) : R (topEdge t,u) = R (bottom t,u) := by
    funext r
    simp only [R,secant_periodic K t]
  have close (p : Base τ × (Empty → Time)) (r : ℝ) (_ : r ∈ Icc 0 (lastStation K)) :
      dist (R p r) (secant K p.1 r) ≤ σ := by
    unfold R
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg pos.le]
    exact (div_mul_cancel₀ σ (norm_ne_zero_iff.mpr nz)).le
  obtain ⟨p,a,_,r,_,_,_,_,_,_,hit,_⟩ :=
    all R cR per close (fun _ _ => 0) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun i => nomatch i) (fun i => nomatch i)
  have eq := congrArg H hit
  simp only [R,secant,direction,first,second,travel,map_add,map_smul,map_sub,
    plane,hn,smul_eq_mul,sub_self,mul_zero,mul_one,add_zero] at eq
  exact pos.ne' (add_left_cancel (eq.trans (add_zero d).symm))

theorem UniformManyHits.not_planar {K : Knot} (h : UniformManyHits K) {P : Set Space}
    (hp : IsPlane P) (sub : range K.curve ⊆ P) : False :=
  (h.hits Empty).not_planar hp sub

end Tame.Ray.Box
