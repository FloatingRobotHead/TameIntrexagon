module
public import PairSign
public import PairZeros

/-!
# The endpoint sign of an ordered double segment

The first triangle has an edge ij and a third vertex k. At a point
on that edge the sign of an outgoing transverse chord can be read
from the orientation weights, the direction of ij and the second triangle.
Only the positive weight of k and squared length of the chord vary
when changing the outgoing chord in this segment.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T : Finset V} {x y : (V → ℝ) × (V → ℝ)}

private theorem displacement [DecidableEq V] (v : V → R3) {i j k : V}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {p q : V → ℝ}
    (hp : p ∈ K.core {i,j,k}) (hq : q ∈ K.core {i,j,k}) :
    combine v q - combine v p = (q j - p j) • (v j - v i) + (q k - p k) • (v k - v i) := by
  have formula (z) (hz : z ∈ K.core {i,j,k}) :
      combine v z = v i + z j • (v j - v i) + z k • (v k - v i) := by
    have total : z i + (z j + z k) = 1 := by
      simpa [Tower.Complex.mass,ij,ik,jk] using K.mass_one _ hz
    have small : combine v z = ∑ a ∈ ({i,j,k} : Finset V), z a • v a :=
      (Finset.sum_subset (Finset.subset_univ _)
        (fun a _ h => by rw [hz.2 a h,zero_smul])).symm
    rw [small]
    simp only [Finset.sum_insert (show i ∉ ({j,k} : Finset V) by simp [ij,ik]),
      Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [jk]),Finset.sum_singleton,
      show z i = 1 - (z j + z k) by linarith]
    module
  rw [formula p hp,formula q hq]
  module

private theorem plane_zero (a b : R3) (s t : ℝ) :
    vol a b (s • a + t • b) = 0 := by
  simp [vol]
  ring

private theorem weight_vol (A B w : R3) (s t : ℝ) :
    vol (s • A) (t • B) ((w+w)) = 2 * s * t * vol A B w := by
  simp [vol]
  ring

theorem pairSign_identity [DecidableEq V] (u : Orientation V) (v : V → R3)
    {i j k a b c : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hx : x ∈ facePair K v {i,j,k} {a,b,c})
    (hy : y ∈ facePair K v {i,j,k} {a,b,c}) (xk : x.1 k = 0) :
    y.1 k * pairSign u v {i,j,k} {a,b,c} x y =
      2 * u.mag i j k * u.mag a b c *
        vol (v b - v a) (v c - v a) (v j - v i) * normSq (combine v y.1 - combine v x.1) := by
  let w := combine v y.1 - combine v x.1
  have d := displacement v ij ik jk hx.1 hy.1
  rw [xk,sub_zero] at d
  have flat : vol (v b - v a) (v c - v a) w = 0 := by
    unfold w
    rw [hx.2.2,hy.2.2,displacement v ab ac bc hx.2.1 hy.2.1]
    exact plane_zero _ _ _ _
  have move := cross3_motion (v j - v i) (v k - v i) (v b - v a) (v c - v a)
    (y.1 j - x.1 j) (y.1 k) (by rw [← d]; exact flat)
  rw [← d] at move
  have twice : (combine v y.1 + combine v y.2) - (combine v x.1 + combine v x.2) =
      (combine v y.1 - combine v x.1) + (combine v y.1 - combine v x.1) := by
    rw [← hx.2.2,← hy.2.2]; module
  rw [pairSign,normalAt_eq u v ij ik jk,normalAt_eq u v ab ac bc,twice,weight_vol,
    mul_left_comm,move]
  ring

private theorem combine_inj {v : V → R3} {p q : V → ℝ}
    (gen : Generic W v) (ok : admissible K W S T) (hs : S.card = 3) (ht : T.card = 3)
    (hp : p ∈ K.core S) (hq : q ∈ K.core S) (eq : combine v p = combine v q) : p = q := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp hs
  obtain ⟨_,_,ws,wt,dis,_,_⟩ := ok
  have far (l : V) (hl : l ∈ ({i,j,k} : Finset V)) :
      l ≠ a := fun e => Finset.disjoint_left.mp dis hl (e.symm ▸ ha)
  have base : i ≠ j ∧ i ≠ k ∧ i ≠ a := ⟨ij,ik,far _ (by simp)⟩
  have det : vol (v j - v i) (v k - v i) (v a - v i) ≠ 0 :=
    gen ⟨j,k,a,i,i,i,ws (by simp),ws (by simp),wt ha,jk,far _ (by simp),far _ (by simp),
      base,base,base⟩
  have zero : (0 : R3) = (p j - q j) • (v j - v i) + (p k - q k) • (v k - v i) -
      (0:ℝ) • (v a - v i) := by
    rw [zero_smul,sub_zero,← displacement v ij ik jk hq hp,eq,sub_self]
  obtain ⟨ej,ek,_⟩ := volume_coordinates zero det
  have pj : p j = q j := sub_eq_zero.mp (by simpa [vol] using ej.symm)
  have pk : p k = q k := sub_eq_zero.mp (by simpa [vol] using ek.symm)
  have pi : p i = q i := by
    have e := (K.mass_one _ hp).trans (K.mass_one _ hq).symm
    simpa [Tower.Complex.mass,ij,ik,jk,pj,pk] using e
  funext l
  by_cases h : l ∈ ({i,j,k} : Finset V)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact pi
    · exact pj
    exact pk
  rw [hp.2 l h,hq.2 l h]

theorem pair_motion_pos {v : V → R3} (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) (ne : x ≠ y) :
    0 < normSq (combine v y.1 - combine v x.1) := by
  apply normSq_pos
  intro z
  have eq := (sub_eq_zero.mp z).symm
  apply ne
  exact Prod.ext (combine_inj gen ok hs ht hx.1 hy.1 eq)
    (combine_inj gen ok.flip ht hs hx.2.1 hy.2.1 (by rw [← hx.2.2,← hy.2.2,eq]))

end
end WeakSakuma.Position
end
