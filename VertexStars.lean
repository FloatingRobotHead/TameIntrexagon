module
public import Statement

/-!
# Exactness on the vertex stars of a terminal triangulation

A positive barycentric coordinate defines an open star. Every point
of that star can be joined within it to the corresponding vertex, by
the straight path inside the point's face. Unused vertices yield empty
stars and require no extra hypothesis.
-/

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function StarGraph unitInterval
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X)

theorem star_open (i : V) : IsOpen {x : X | 0 < (e.symm x).val i} :=
  isOpen_lt continuous_const ((continuous_apply i).comp e.symm.continuous.subtype_val)

theorem star_exists (x : X) : ∃ i : V, x ∈ {y : X | 0 < (e.symm y).val i} := by
  by_contra h
  have nonpos (i : V) : (e.symm x).val i ≤ 0 := le_of_not_gt fun p => h ⟨i,p⟩
  have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nonpos i)
  rw [K.total _ (e.symm x).property] at le
  exact one_pos.not_ge le

theorem star_preconnected (i : V) : IsPreconnected {x : X | 0 < (e.symm x).val i} := by
  classical
  apply e.symm.isInducing.isPreconnected_image.mp
  have eq : e.symm '' {x : X | 0 < (e.symm x).val i} = {p : ↥K.points | 0 < p.val i} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    intro hp
    refine ⟨e p,?_,e.symm_apply_apply p⟩
    change 0 < (e.symm (e p)).val i
    rwa [e.symm_apply_apply]
  rw [eq]
  let S := {p : ↥K.points | 0 < p.val i}
  change IsPreconnected S
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact h.symm ▸ isPreconnected_empty
  let u : V → ℝ := fun j => if j = i then 1 else 0
  have sub (y : ↥K.points) (hy : y ∈ S) (j : V) (hj : y.val j = 0) : u j = 0 :=
    if_neg (fun he : j = i => (show 0 < y.val i from hy).ne' (he ▸ hj))
  have hu : u ∈ K.points := K.face _ x.property _ (fun j => by unfold u; split <;> norm_num)
    (by simp [u]) (sub x hx)
  let v : ↥K.points := ⟨u,hu⟩
  have one : v.val i = 1 := if_pos rfl
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨v,show 0 < v.val i by rw [one]; exact one_pos,?_⟩
  intro y hy
  have k : ∀ j, y.val j = 0 → v.val j = 0 := sub y hy
  apply JoinedIn.symm
  refine ⟨⟨⟨line y v k,continuous_line (continuous_const (y := y)) (continuous_const (y := v))
    continuous_id (fun _ => k)⟩,line_zero _ _ k,line_one _ _ k⟩,fun t => ?_⟩
  change 0 < (1-t.val) * y.val i + t.val * v.val i
  rw [one,mul_one]
  rcases t.property.2.eq_or_lt with a|a
  · simp [a]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr a) hy) t.property.1

theorem star_cover [T2Space X] [ConnectedSpace X] (stop : ∀ p : ConnectedCover X, ¬ p.Two) :
    Terminal.CoversExact (fun i : V => {x : X | 0 < (e.symm x).val i}) :=
  fun k diag cycle => exact_of_no_two _ (K.star_open e) (K.star_preconnected e)
    (K.star_exists e) k diag cycle stop

end
end WeakSakuma.Tower.Complex
end
