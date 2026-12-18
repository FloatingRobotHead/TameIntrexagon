module
public import Tangent

/-!
# A transverse direction on the flat sheet

At the edge of the bent sheet the two outgoing chords both lie on the
flat sheet. Each annihilates its own triangle normal and pairs nontrivially
with the other normal by general position. Weighting each chord by the
latter pairing gives a sum whose two pairings are positive squares.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {x y z : (V → ℝ) × (V → ℝ)} {u : Orientation V} {v : V → R3}

private theorem flat_chord {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {T : Finset V} (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    combine v (y.2 - x.2) = (y.1 j - x.1 j) • (v j - v i) + y.1 k • (v k - v i) := by
  have plane (p) (hp : p ∈ K.core {i,j,k}) :
      combine v p = v i + p j • (v j - v i) + p k • (v k - v i) := by
    have total : p i + (p j + p k) = 1 := by
      simpa [Tower.Complex.mass,ij,ik,jk] using K.mass_one _ hp
    have small : combine v p = ∑ a ∈ ({i,j,k} : Finset V), p a • v a :=
      (Finset.sum_subset (Finset.subset_univ _)
        (fun a _ h => by rw [hp.2 a h,zero_smul])).symm
    rw [small]
    simp only [Finset.sum_insert (show i ∉ ({j,k} : Finset V) by simp [ij,ik]),
      Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [jk]),Finset.sum_singleton,
      show p i = 1 - (p j + p k) by linarith]
    module
  have eq : combine v (y.2 - x.2) = combine v y.2 - combine v x.2 := by
    simp [combine,sub_smul,Finset.sum_sub_distrib]
  rw [eq,← hy.2.2,← hx.2.2,plane _ hy.1,plane _ hx.1,xk]
  module

private theorem plane_pairing (a b c : R3) (r s t : ℝ) :
    dot (r • cross3 a b) (s • a + t • c) = r * t * vol a b c := by
  simp [dot,cross3,vol]
  ring

private theorem flat_ray {i j k l : V} {T : Finset V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ok : admissible K W {i,j,k} T) (ok' : admissible K W {i,j,l} T)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) (xy : x ≠ y) :
    Tangent x.2 (y.2 - x.2) ∧
      dot (normalAt u v {i,j,k}) (combine v (y.2 - x.2)) = 0 ∧
      dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2)) ≠ 0 := by
  have hs : ({i,j,k} : Finset V).card = 3 := by simp [ij,ik,jk]
  have yk : y.1 k ≠ 0 := fun eq =>
    xy (pair_left_unique gen ok hs ht hx hy (by simp) xk eq)
  have flat : ∀ m ∈ T, x.2 m ≠ 0 := by
    rcases pair_zeros gen ok hs ht hx with ⟨h,_⟩|⟨_,h⟩|⟨h,_⟩
    · exact (h k (by simp) xk).elim
    · exact h
    exact (h k (by simp) xk).elim
  have base : i ≠ j ∧ i ≠ l ∧ i ≠ k := ⟨ij,il,ik⟩
  have det : vol (v j - v i) (v l - v i) (v k - v i) ≠ 0 :=
    gen ⟨j,l,k,i,i,i,ok.2.2.1 (by simp),ok'.2.2.1 (by simp),ok.2.2.1 (by simp),
      jl,jk,kl.symm,base,base,base⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hy.2.1.1,K.total _ hx.2.1.1,sub_self]
  · intro m hm
    have out : m ∉ T := fun h => flat _ h hm
    rw [Pi.sub_apply,hy.2.1.2 m out,hm,sub_zero]
  · rw [normalAt_eq u v ij ik jk,flat_chord ij ik jk hx hy xk,plane_pairing]
    have zero (a b : R3) : vol a b b = 0 := by unfold vol; ring
    rw [zero,mul_zero]
  · rw [normalAt_eq u v ij il jl,flat_chord ij ik jk hx hy xk,plane_pairing]
    exact mul_ne_zero (mul_ne_zero (inj.ne ij il jl ok'.1) yk) det

private theorem pair_sum (n : R3) (A B : V → ℝ) (a b : ℝ) :
    dot n (combine v (a • A + b • B)) =
      a * dot n (combine v A) + b * dot n (combine v B) := by
  have eq : combine v (a • A + b • B) = a • combine v A + b • combine v B := by
    simp [combine,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  rw [eq]
  simp [dot]
  ring

theorem flat_direction {i j k l a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) (ok' : admissible K W {i,j,l} {a,b,c})
    (hx : x ∈ facePair K v {i,j,k} {a,b,c}) (hy : y ∈ facePair K v {i,j,k} {a,b,c})
    (hx' : x ∈ facePair K v {i,j,l} {a,b,c}) (hz : z ∈ facePair K v {i,j,l} {a,b,c})
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ A : V → ℝ, Tangent x.2 A ∧ Positive u v {i,j,k} A ∧ Positive u v {i,j,l} A := by
  have ht : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  obtain ⟨ty,yk,yl⟩ := flat_ray inj gen ij ik jk il jl kl ok ok' ht hx hy xk xy
  obtain ⟨tz,zl,zk⟩ := flat_ray inj gen ij il jl ik jk kl.symm ok' ok ht hx' hz xl xz
  let r := dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2))
  let s := dot (normalAt u v {i,j,k}) (combine v (z.2 - x.2))
  refine ⟨r • (y.2 - x.2) + s • (z.2 - x.2),⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,ty.1,tz.1,mul_zero,add_zero]
  · intro m h
    simp only [Pi.add_apply,Pi.smul_apply,ty.2 m h,tz.2 m h,smul_zero,add_zero]
  · rw [Positive,pair_sum,yk,mul_zero,zero_add]
    exact mul_self_pos.mpr zk
  · rw [Positive,pair_sum,zl,mul_zero,add_zero]
    exact mul_self_pos.mpr yl

end
end WeakSakuma.Position
end
