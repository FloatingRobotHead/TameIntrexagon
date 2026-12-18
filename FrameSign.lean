module
public import Tangent

/-!
# Orientation of a transverse frame

The normals annihilate the chord and the respective tangent vectors.
Expanding the product of the two oriented volumes then leaves only
the two strictly positive transverse pairings and the squared chord length.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Tower
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {u : Orientation V} {v : V → R3} {S T : Finset V}

private theorem normal_cancel (u : Orientation V) (v : V → R3) {A : V → ℝ}
    (s : S.card = 3) (sum : ∑ i, A i = 0) (off : ∀ i ∉ S, A i = 0) :
    dot (normalAt u v S) (combine v A) = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp s
  have eq : combine v A = ∑ l ∈ ({i,j,k} : Finset V), A l • v l :=
    (Finset.sum_subset (Finset.subset_univ _) (fun l _ h => by rw [off l h,zero_smul])).symm
  have total : A i + (A j + A k) = 0 := by
    have small : (∑ l ∈ ({i,j,k} : Finset V), A l) = 0 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun l _ h => off l h)).trans sum
    simpa [ij,ik,jk] using small
  have disp : combine v A = A j • (v j - v i) + A k • (v k - v i) := by
    rw [eq]
    simp only [Finset.sum_insert (show i ∉ ({j,k} : Finset V) by simp [ij,ik]),
      Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [jk]),Finset.sum_singleton,
      show A i = -(A j + A k) by linarith]
    module
  have orth (a b : R3) (r p q : ℝ) :
      dot (r • cross3 a b) (p • a + q • b) = 0 := by
    simp [dot,cross3]
    ring
  rw [disp,normalAt_eq u v ij ik jk,orth]

private theorem normal_chord (u : Orientation V) (v : V → R3) {p q : V → ℝ}
    (s : S.card = 3) (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    dot (normalAt u v S) (combine v q - combine v p) = 0 := by
  have diff : combine v (q-p) = combine v q - combine v p := by
    simp [combine,sub_smul,Finset.sum_sub_distrib]
  rw [← diff]
  apply normal_cancel u v s
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hq.1,K.total _ hp.1,sub_self]
  · intro i hi
    rw [Pi.sub_apply,hq.2 i hi,hp.2 i hi,sub_self]

set_option maxHeartbeats 1800000 in
private theorem det_dot (D A B m n : R3) :
    vol D A B * vol m n D =
      dot m D * (dot n A * dot D B - dot n B * dot D A) -
      dot m A * (dot n D * dot D B - dot n B * normSq D) +
      dot m B * (dot n D * dot D A - dot n A * normSq D) := by
  unfold dot vol normSq
  ring

theorem frame_sign {x y z F : Coords V}
    (gen : Generic W v) (ok : admissible K W S T) (s : S.card = 3) (t : T.card = 3)
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T) (hz : z ∈ facePair K v S T)
    (fr : Frame u v S T z F) (ne : pairSign u v S T x y ≠ 0) :
    vol (combine v y.1 - combine v x.1) (combine v F.1) (combine v F.2) *
      pairSign u v S T x y < 0 := by
  let D := combine v y.1 - combine v x.1
  let m := normalAt u v S
  let n := normalAt u v T
  let A := combine v F.1
  let B := combine v F.2
  have md : dot m D = 0 := normal_chord u v s hx.1 hy.1
  have nd : dot n D = 0 := by
    unfold D
    rw [hx.2.2,hy.2.2]
    exact normal_chord u v t hx.2.1 hy.2.1
  have ma : dot m A = 0 :=
    normal_cancel u v s fr.1.1 (fun i hi => fr.1.2 i (hz.1.2 i hi))
  have nb : dot n B = 0 :=
    normal_cancel u v t fr.2.1.1 (fun i hi => fr.2.1.2 i (hz.2.1.2 i hi))
  have sign : pairSign u v S T x y = 2 * vol m n D := by
    have eq : (combine v y.1 + combine v y.2) - (combine v x.1 + combine v x.2) = D+D := by
      unfold D
      rw [← hx.2.2,← hy.2.2]
      module
    rw [pairSign,eq]
    change vol m n (D+D) = 2 * vol m n D
    simp [vol]
    ring
  have xy : x ≠ y := by
    intro e
    apply ne
    simp [e,pairSign,vol]
  have h := det_dot D A B m n
  simp only [md,nd,ma,nb,zero_mul,sub_zero,zero_add,zero_sub] at h
  change vol D A B * pairSign u v S T x y < 0
  rw [sign,mul_left_comm,h]
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg fr.2.2.2
    (neg_lt_zero.mpr (mul_pos fr.2.2.1 (pair_motion_pos gen ok s t hx hy xy))))

end
end WeakSakuma.Position
end
