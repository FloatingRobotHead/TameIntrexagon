module
public import EdgeView

/-!
# Transverse projection of an edge link

A point of the cone over the link gives a ray near the midpoint of the edge.
If two rays project to the same transverse vector, sliding one along the edge
makes them coincide. Uniqueness of barycentric coordinates then identifies
the two cone points.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Function Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

theorem restore_point [DecidableEq A.V] (i w : A.V) (a : ℝ) (p : A.V → ℝ) :
    A.point (restore w i a p) =
      A.center i + a • A.vec i w + (A.point p - (∑ j, p j) • A.center i) := by
  simp only [point,restore,vec,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  module

theorem restore_formula [DecidableEq A.V] (i w : A.V) (s t : ℝ) (p : A.V → ℝ) :
    A.point (restore w i (1/2+t*s) (t • p)) =
      A.mid i w + t • (s • A.vec i w + (A.point p - (∑ j, p j) • A.center i)) := by
  have T : A.point (t • p) = t • A.point p := by simp [point,Finset.smul_sum,mul_smul]
  have S : ∑ j, (t • p) j = t * (∑ j, p j) := by simp [Finset.mul_sum]
  rw [A.restore_point,T,S,mid]
  unfold vec
  module

private theorem swap_cone {i w : A.V} {p : A.V → ℝ} (hp : p ∈ cone A.K i w) :
    p ∈ cone A.K w i := by
  obtain ⟨e,f,n,y,h⟩ := hp
  exact ⟨f,e,n,y,fun v => (h v).trans (by tauto)⟩

theorem restore_near [DecidableEq A.V] {i w : A.V} (ne : i ≠ w) {p : A.V → ℝ}
    (hp : p ∈ cone A.K i w) (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, restore w i (1/2+t*s) (t • p) ∈ A.K.points ∧
      showsFace i w p (restore w i (1/2+t*s) (t • p)) := by
  have c : Continuous (fun t : ℝ => 1/2+t*s) := by fun_prop
  have d : Continuous (fun t : ℝ => 1-(1/2+t*s)-t*∑ j,p j) := by fun_prop
  have good : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1/2+t*s ∧ 0 < 1-(1/2+t*s)-t*∑ j,p j :=
    (continuousAt_const.eventually_lt c.continuousAt (by norm_num)).and
      (continuousAt_const.eventually_lt d.continuousAt (by norm_num))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,good.filter_mono nhdsWithin_le_nhds] with t ht g
  have hw : 0 < restore w i (1/2+t*s) (t • p) w := by
    simpa [restore,ne.symm,hp.2.1] using g.1
  have hi : 0 < restore w i (1/2+t*s) (t • p) i := by
    simpa [restore,ne,hp.1,Finset.mul_sum] using g.2
  refine ⟨restore_mem w i _ (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i)) hw hi, ?_⟩
  intro z
  by_cases u : z = i
  · subst z
    exact iff_of_false hi.ne' (by simp)
  by_cases v : z = w
  · subst z
    exact iff_of_false hw.ne' (by simp)
  simp [restore,u,v,ht.ne']

theorem dir_inj {i w : A.V} {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) :
    Set.InjOn (A.dir i q) (cone A.K i w) := by
  classical
  intro p hp r hr e
  unfold dir at e
  obtain ⟨s,hs⟩ := (ker (_ - _)).mp ((map_sub q _ _).trans (sub_eq_zero.mpr e))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨ep,_⟩,⟨er,_⟩⟩ :=
    (pos.and ((A.restore_near ne hp 0).and (A.restore_near ne hr s))).exists
  have same := A.inj ep er (by
    rw [A.restore_formula,A.restore_formula,zero_smul,zero_add,sub_eq_iff_eq_add.mp hs])
  have h₁ := forget_restore w i (1/2+t*0) (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i))
  have h₂ := forget_restore w i (1/2+t*s) (⟨t • r,cone_smul _ (A.swap_cone hr) t ht⟩ :
    ↥(cone A.K w i))
  exact smul_right_injective (A.V → ℝ) ht.ne'
    (h₁.symm.trans ((congrArg (forget w i) same).trans h₂))

end
end WeakSakuma.Arrangement
end
