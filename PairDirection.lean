module
public import DoubleBlocks

/-! # Feasible motions of two intersecting triangles

There are six barycentric weights, two mass equations and three equations
for coincident images. The kernel supplies a nonzero simultaneous motion.
At a point with positive barycentric weights, both directions are feasible.
At a point with one zero weight, the sign can be chosen at that weight.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Module Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V}

structure PairDirection (v : V → R3) (S T : Finset V)
    (d : (V → ℝ) × (V → ℝ)) : Prop where
  ne : d ≠ 0
  left : supported S d.1
  right : supported T d.2
  left_mass : ∑ i, d.1 i = 0
  right_mass : ∑ i, d.2 i = 0
  motion : combine v d.1 = combine v d.2

theorem pair_direction (v : V → R3) (hs : S.card = 3) (ht : T.card = 3) :
    ∃ d, PairDirection v S T d := by
  classical
  let extend (A : Finset V) : (↥A → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun i => if h : i ∈ A then LinearMap.proj (⟨i,h⟩ : ↥A) else 0
  have sub (A : Finset V) (u : ↥A → ℝ) : supported A (extend A u) :=
    fun i hi => by simp [extend,hi]
  have retract (A : Finset V) (u : ↥A → ℝ) (zero : extend A u = 0) : u = 0 := by
    funext i
    simpa [extend,i.property] using congrFun zero i.val
  let M : ((↥S → ℝ) × (↥T → ℝ)) →ₗ[ℝ] R3 × ℝ × ℝ := {
    toFun := fun u => (combine v (extend S u.1) - combine v (extend T u.2),
      ∑ i, extend S u.1 i, ∑ i, extend T u.2 i)
    map_add' := by
      intro a b
      simp [combine,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' := by
      intro a b
      simp [combine,mul_smul,Finset.smul_sum,Finset.mul_sum,smul_sub] }
  by_contra none
  have inj : Injective M := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u h
    have zero : (extend S u.1,extend T u.2) = (0,0) := by
      by_contra nz
      exact none ⟨_,nz,sub S u.1,sub T u.2,congrArg (fun x => x.2.1) h,
        congrArg (fun x => x.2.2) h,sub_eq_zero.mp (congrArg Prod.fst h)⟩
    exact Prod.ext (retract S _ (congrArg Prod.fst zero)) (retract T _ (congrArg Prod.snd zero))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  norm_num [finrank_prod,finrank_pi,R3,hs,ht] at le

variable {d x : (V → ℝ) × (V → ℝ)}

theorem PairDirection.neg (h : PairDirection v S T d) : PairDirection v S T (-d) := by
  have aux (y : V → ℝ) : combine v (-y) = - combine v y := by
    simp [combine, Finset.sum_neg_distrib]
  refine ⟨neg_ne_zero.mpr h.ne,fun i hi => ?_,fun i hi => ?_,?_,?_,?_⟩
  · simp [h.left i hi]
  · simp [h.right i hi]
  · simp [Finset.sum_neg_distrib,h.left_mass]
  · simp [Finset.sum_neg_distrib,h.right_mass]
  · change combine v (-d.1) = combine v (-d.2)
    rw [aux,aux,h.motion]

private theorem near_core {u z : V → ℝ} (pre : present K S) (hz : z ∈ K.core S)
    (sub : supported S u) (mass : ∑ i, u i = 0)
    (sign : ∀ i ∈ S, z i = 0 → 0 ≤ u i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • u ∈ K.core S := by
  have ge : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ z i + t * u i := by
    apply eventually_all.mpr
    intro i
    by_cases h : z i = 0
    · have k : 0 ≤ u i := by
        by_cases hi : i ∈ S
        · exact sign i hi h
        · exact (sub i hi).ge
      exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono
        (fun t ht => by rw [h,zero_add]; exact mul_nonneg ht.le k)
    have c : Continuous (fun t : ℝ => z i + t * u i) := by fun_prop
    have p : 0 < z i := lt_of_le_of_ne (K.nonneg _ hz.1 i) (Ne.symm h)
    have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < z i + t * u i :=
      c.continuousWithinAt (isOpen_Ioi.mem_nhds (by simpa using p))
    exact good.mono fun _ h => h.le
  obtain ⟨w,hw,full⟩ := pre
  apply ge.mono
  intro t ht
  have off : supported S (z + t • u) := fun i hi => by simp [hz.2 i hi,sub i hi]
  refine ⟨K.face _ hw _ ht ?_ (fun i hi => off i (fun mem => full i mem hi)),off⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,mass,K.total z hz.1]

theorem PairDirection.near (h : PairDirection v S T d) (pre : present K S)
    (pre' : present K T) (hx : x ∈ facePair K v S T)
    (left : ∀ i ∈ S, x.1 i = 0 → 0 ≤ d.1 i)
    (right : ∀ i ∈ T, x.2 i = 0 → 0 ≤ d.2 i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ facePair K v S T := by
  have a := near_core pre hx.1 h.left h.left_mass left
  have b := near_core pre' hx.2.1 h.right h.right_mass right
  apply (a.and b).mono
  intro t ht
  have mix (u w : V → ℝ) : combine v (u + t • w) = combine v u + t • combine v w := by
    simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
      Finset.sum_add_distrib,Finset.smul_sum]
  refine ⟨ht.1,ht.2,?_⟩
  change combine v (x.1 + t • d.1) = combine v (x.2 + t • d.2)
  rw [mix,mix,hx.2.2,h.motion]

end
end WeakSakuma.Position
end
