module

public import ConeReduction

@[expose] public section

/-! At the outer scale the two contacts lie on the same limiting secant ray. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem limit_rays {E : PlaneEquation A.P} {a : ℝ} {b : ℕ → ℝ} (c : ∀ m, A.Cluster m 0 E a (b m))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {t : Fin 6 → ℝ} {u v : ℝ}
    (ct : Tendsto (fun j => (c (φ j)).t) atTop (𝓝 t))
    (cu : Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r false)) atTop (𝓝 u))
    (cv : Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r true)) atTop (𝓝 v)) :
    K.curve (t 2) = K.curve (t 0) + u • (K.curve (t 3) - K.curve (t 0)) ∧
    K.curve (t 5) = K.curve (t 0) + v • (K.curve (t 3) - K.curve (t 0)) := by
  let x (i : Fin 6) (j : ℕ) := K.curve ((c (φ j)).t i)
  have cx (i : Fin 6) : Tendsto (x i) atTop (𝓝 (K.curve (t i))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp ct i)
  have cp : Tendsto (fun j => A.p (φ j)) atTop (𝓝 0) :=
    A.p_zero.comp hφ.tendsto_atTop
  have cm : Tendsto (fun j => A.μ (φ j) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze cp ?_ ?_
    · exact fun j => (A.sizes (φ j) 0).2.2.1.le
    intro j
    obtain ⟨_,_,pos,lt,_⟩ := A.sizes (φ j) 0
    linarith
  have ray : Tendsto (fun j => (1 - A.p (φ j)) • x 3 j + A.p (φ j) • x 4 j - x 0 j)
      atTop (𝓝 (K.curve (t 3) - K.curve (t 0))) := by
    simpa only [sub_zero,one_smul,zero_smul,add_zero] using
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul (cx 3)).add
        (cp.smul (cx 4))).sub (cx 0)
  have err {b : ℕ → ℝ} {w : ℝ} (cb : Tendsto b atTop (𝓝 w)) :
      Tendsto (fun j => Model.ξ (A.μ (φ j) 0) (b j) • (x 4 j - x 3 j)) atTop (𝓝 0) := by
    have hξ : Tendsto (fun j => Model.ξ (A.μ (φ j) 0) (b j)) atTop (𝓝 0) := by
      have q : Continuous (fun z : ℝ × ℝ => Model.ξ z.1 z.2) := by unfold Model.ξ; fun_prop
      simpa [Model.ξ,Function.comp_def] using (q.tendsto (0,w)).comp (cm.prodMk_nhds cb)
    simpa only [zero_smul] using hξ.smul ((cx 4).sub (cx 3))
  constructor
  · have eq := tendsto_nhds_unique (cx 2)
      ((((cx 0).add (cu.smul ray)).add (err cu)).congr'
        (Eventually.of_forall fun j => (c (φ j)).red.symm))
    exact eq.trans (add_zero _)
  have eq := tendsto_nhds_unique (cx 5)
    ((((cx 0).add (cv.smul ray)).sub (err cv)).congr'
      (Eventually.of_forall fun j => (c (φ j)).blue.symm))
  exact eq.trans (sub_zero _)

end
end Tame.Ray.Box.ScaleArray
