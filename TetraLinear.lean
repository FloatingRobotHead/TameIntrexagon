module
public import SakumaIII

/-!
# Linear coordinates transverse to a triangular face

When an affine realization of a tetrahedron is injective, the four
vertex images with a final coordinate of one form a basis in dimension
four. The inverse at mass zero lifts any displacement to a variation of
the barycentric coordinates supported on that tetrahedron.
-/
@[expose] public section
namespace WeakSakuma
open Function Set Topology Filter Module
noncomputable section
variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem triangle_normal (v : V → R3) (S : Set V) (h : S.ncard = 3) :
    ∃ L : R3 →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ i ∈ S, ∀ j ∈ S, L (v i) = L (v j) := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := ncard_eq_three.mp h
  obtain ⟨p,hp⟩ := PlaneTest.contains (v i) (v j - v i) (v k - v i)
  have label (a) (ha : a ∈ ({i,j,k} : Set V)) : p.L (v a) = p.c := by
    apply sub_eq_zero.mp
    change p.eval (v a) = 0
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · simpa using hp 0 0
    · simpa using hp 1 0
    simpa using hp 0 1
  exact ⟨p.L,p.ne,fun a ha b hb => (label a ha).trans (label b hb).symm⟩

private theorem zero_variation (K : Tower.Complex V) (v : V → R3) (y : ↥K.points)
    (inj : Set.InjOn (Position.affine (K := K) v)
      {p : ↥K.points | ∀ i, y.val i = 0 → p.val i = 0})
    (u : V → ℝ) (sub : ∀ i, y.val i = 0 → u i = 0)
    (pos : ∑ i, u i • v i = 0) (mass : ∑ i, u i = 0) : u = 0 := by
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ y.val i + t * u i := by
    apply eventually_all.mpr
    intro i
    by_cases h : y.val i = 0
    · exact Eventually.of_forall fun t => by simp [sub i h,h]
    have c : Continuous (fun t : ℝ => y.val i + t * u i) := by fun_prop
    have p : 0 < y.val i := lt_of_le_of_ne (K.nonneg _ y.property i) (Ne.symm h)
    have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < y.val i + t * u i :=
      c.continuousWithinAt (isOpen_Ioi.mem_nhds (by simpa using p))
    exact good.mono fun _ h => h.le
  obtain ⟨t,ge,lt⟩ := (near.and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  let z := fun i => y.val i + t * u i
  have small (i) (h : y.val i = 0) : z i = 0 := by simp [z,h,sub i h]
  have hz : z ∈ K.points := K.face _ y.property z ge (by
    simp [z,Finset.sum_add_distrib,← Finset.mul_sum,mass,K.total _ y.property]) small
  have eq : Position.affine v (⟨z,hz⟩ : ↥K.points) = Position.affine v y := by
    simp [Position.affine,z,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,pos]
  have same := inj (x₁ := ⟨z,hz⟩) (x₂ := y) small (fun _ h => h) eq
  funext i
  have di : y.val i + t * u i = y.val i := congrFun (congrArg Subtype.val same) i
  exact (mul_eq_zero.mp (add_eq_left.mp di)).resolve_left lt.ne'

theorem tetra_inverse (K : Tower.Complex V) (v : V → R3) (y : ↥K.points)
    (card : {i | y.val i ≠ 0}.ncard = 4)
    (inj : Set.InjOn (Position.affine (K := K) v)
      {p : ↥K.points | ∀ i, y.val i = 0 → p.val i = 0}) :
    ∃ B : R3 →ₗ[ℝ] (V → ℝ), (∀ z, ∑ i, B z i = 0) ∧
      (∀ z, ∑ i, B z i • v i = z) ∧ ∀ z i, y.val i = 0 → B z i = 0 := by
  classical
  let S := {i | y.val i ≠ 0}
  let extn : (↥S → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun i => if h : i ∈ S then LinearMap.proj (⟨i,h⟩ : ↥S) else 0
  have off (u : ↥S → ℝ) (i : V) (h : y.val i = 0) : extn u i = 0 := by
    simp [extn,S,h]
  let M : (↥S → ℝ) →ₗ[ℝ] R3 × ℝ := {
    toFun := fun u => (∑ i, extn u i • v i,∑ i, extn u i)
    map_add' := by
      intro a b
      simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro a b
      simp [mul_smul,Finset.smul_sum,Finset.mul_sum] }
  have mono : Injective M := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u h
    have eq := zero_variation K v y inj (extn u) (off u)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    funext i
    simpa [extn,i.property] using congrFun eq i.val
  have dim : finrank ℝ (↥S → ℝ) = finrank ℝ (R3 × ℝ) := by
    rw [finrank_pi,← Nat.card_eq_fintype_card,finrank_prod,finrank_self,
      show finrank ℝ R3 = 3 by norm_num [R3]]
    exact card
  let e := LinearEquiv.ofBijective M
    ⟨mono,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp mono⟩
  let B := extn.comp (e.symm.toLinearMap.comp (LinearMap.inl ℝ R3 ℝ))
  have res (z : R3) : (∑ i, B z i • v i,∑ i, B z i) = (z,0) := e.apply_symm_apply (z,0)
  exact ⟨B,fun z => congrArg Prod.snd (res z),fun z => congrArg Prod.fst (res z),
    fun z => off (e.symm (z,0))⟩

end
end WeakSakuma
end
