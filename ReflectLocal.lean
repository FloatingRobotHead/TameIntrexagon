module

public import ReflectMix

@[expose] public section

/-!
# The local record comparison

Near a sparse real record a height reflection creates no additional
undisplaced records. Subsequent small displacements pass to the cone
with the prescribed signs and the original columns.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K) {P : Set Space}

def Preserves (K : Knot) (A : PlaneEquation P) (r : Corrections) : Prop :=
  ∀ i t, |A.H (K.curve t) - A.d + r i (K.curve t)| = |A.H (K.curve t) - A.d|

theorem Preserves.six {A : PlaneEquation P} {r : Corrections} (same : Preserves K A r)
    (z : TestPoint D.τ) (k : Fin 6) :
    |D.heights A r z k| = |A.H (K.curve (D.time z k)) - A.d| := by
  have hit (t : ℝ) :
      |A.H (K.curve t) - A.d + 0| = |A.H (K.curve t) - A.d| := by rw [add_zero]
  fin_cases k
  · exact hit (D.time z 0)
  · exact same 1 (D.time z 1)
  · exact same 3 (D.time z 2)
  · exact same 2 (D.time z 3)
  · exact same 0 (D.time z 4)
  exact hit (D.time z 5)

theorem shiftFrame_zero (A : PlaneEquation P) (r : Corrections) (z : TestPoint D.τ)
    (on : ∀ k, D.heights A r z k = 0 ∧ K.curve (D.time z k) ∈ P) :
    ∀ i s, D.shiftFrame A.n r i z.1 s = 0 := by
  have no (k : Fin 6) : addHeight r k (K.curve (D.time z k)) = 0 := by
    obtain ⟨zero,mem⟩ := on k
    rw [A.plane] at mem
    have hp : A.H (K.curve (D.time z k)) = A.d := mem
    simpa only [heights,hp,sub_self,zero_add] using zero
  have fixed : correctedFrame A.n r (vertices K D.w z.1) = vertices K D.w z.1 := by
    funext j
    have exact_zero : r j (vertices K D.w z.1 j) = 0 := by
      fin_cases j
      · exact no 4
      · exact no 1
      · exact no 3
      exact no 2
    simp only [correctedFrame,exact_zero,zero_smul,add_zero]
  intro i s
  simp only [shiftFrame,fixed,sub_self]

theorem adjusted_no_new (A : PlaneEquation P) {x : D.S}
    (real : D.Real x.val) (strict : D.strict x.val)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ r, Preserves K A r →
      D.AdjustedHits A.n r (fun _ _ => 0) 1 z → ∀ i s, D.shiftFrame A.n r i z.1 s = 0 := by
  filter_upwards [D.adjusted_mix A real strict,D.reflect_vanish A real on sp]
    with z incidence vanish r same hits
  have zero : mix (D.cols z) (D.heights A r z) = 0 := by
    simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using
      incidence r _ 1 one_pos hits
  exact D.shiftFrame_zero A r z (vanish _ (same.six D z) zero)

theorem restricted_of_adjusted (A : PlaneEquation P) {x : D.S}
    (real : D.Real x.val) (strict : D.strict x.val)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P)
    {σ : Heights} (admit : ∀ k,
      let h := fun t => A.H (K.curve t) - A.d
      let s := D.time x.val k
      upAt h s ∨ downAt h s → Allowed (upAt h s) (downAt h s) (σ k))
    {r : Corrections} (same : Preserves K A r)
    (sign : ∀ k, ∀ᶠ y in 𝓝 (K.curve (D.time x.val k)), y ∈ range K.curve →
      (σ k = 0 → addHeight r k y = 0) ∧ 0 ≤ σ k * (A.H y - A.d + addHeight r k y))
    {F : Field} (cf : ∀ i, Continuous (F i))
    {u : ℕ → ℝ} {z : ℕ → TestPoint D.τ}
    (pos : ∀ j, 0 < u j) (tz : Tendsto z atTop (𝓝 x.val))
    (hit : ∀ j, D.AdjustedHits A.n r F (u j) (z j)) :
    D.restrictedCone A x.val σ (D.target A.H F x.val) := by
  refine D.restricted_limit A real on sp admit (q := fun j => D.heights A r (z j))
    (Eventually.of_forall pos) tz ((D.target_cont_at A.H F cf x.property).tendsto.comp tz) ?_ ?_
  · rw [eventually_all]
    intro k
    filter_upwards [(((K.continuous.comp (D.time_cont k)).tendsto x.val).comp tz).eventually
      (sign k)] with j hj
    obtain ⟨free,side⟩ := hj (mem_range_self _)
    have hf : σ k = 0 → addHeight r k (K.curve (D.time (z j) k)) = 0 := free
    exact ⟨same.six D _ _,fun eq => by simp only [heights,hf eq,add_zero],side⟩
  exact (tz.eventually (D.adjusted_mix A real strict)).mono
    (fun j key => key r F (u j) (pos j) (hit j))

end
end Tame.Ray.Box.ConeTest
