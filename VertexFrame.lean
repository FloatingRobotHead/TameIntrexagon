module
public import Tangent
public import FlatDirection

/-!
# A common transverse frame at a double-curve vertex

On the bent sheet, take the edge vector multiplied by its signed
pairing with the opposite normal. Its new pairing is a positive square.
The other sheet uses a direction in the common positive half-planes
of the two adjacent normals.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

private theorem bent_direction {i j k a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) {p : V → ℝ} (hi : p i ≠ 0) (hj : p j ≠ 0) :
    ∃ A : V → ℝ, Tangent p A ∧ Positive u v {a,b,c} A := by
  have far (r s : V) (hr : r ∈ ({i,j,k} : Finset V)) (hs : s ∈ ({a,b,c} : Finset V)) :
      r ≠ s := fun e => Finset.disjoint_left.mp ok.2.2.2.2.1 hr (e.symm ▸ hs)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ j := ⟨ab,ac,(far j a (by simp) (by simp)).symm⟩
  have fi : i ≠ b ∧ i ≠ c ∧ i ≠ j :=
    ⟨far i b (by simp) (by simp),far i c (by simp) (by simp),ij⟩
  have det : vol (v b - v a) (v c - v a) (v j - v i) ≠ 0 :=
    gen ⟨b,c,j,a,a,i,ok.2.2.2.1 (by simp),ok.2.2.2.1 (by simp),ok.2.2.1 (by simp),bc,
      (far j b (by simp) (by simp)).symm,(far j c (by simp) (by simp)).symm,fa,fa,fi⟩
  let r := dot (normalAt u v {a,b,c}) (v j - v i)
  have rn : r ≠ 0 := by
    have eval (s : ℝ) (x y z : R3) : dot (s • cross3 x y) z = s * vol x y z := by
      simp only [dot,vol,cross3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    unfold r
    rw [normalAt_eq u v ab ac bc,eval]
    exact mul_ne_zero (inj.ne ab ac bc ok.2.1) det
  let A : V → ℝ := fun n => (if n = j then r else 0) - (if n = i then r else 0)
  have tan : Tangent p A := by
    refine ⟨by simp [A,Finset.sum_sub_distrib],?_⟩
    intro n hn
    have ni : n ≠ i := fun e => hi (e ▸ hn)
    have nj : n ≠ j := fun e => hj (e ▸ hn)
    simp [A,ni,nj]
  have move : combine v A = r • (v j - v i) := by
    simp [A,combine,sub_smul,ite_smul,Finset.sum_sub_distrib,smul_sub]
  refine ⟨A,tan,?_⟩
  have scale (x y : R3) : dot x (r • y) = r * dot x y := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  unfold Positive
  rw [move,scale]
  exact mul_self_pos.mpr rn

private theorem left_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F := by
  have no : ¬ S ⊆ S' := fun sub => diff (Finset.eq_of_subset_of_card_le sub (by omega))
  obtain ⟨k,hk,nk⟩ := Finset.not_subset.mp no
  have xk := hx'.1.2 k nk
  have support : (∀ i ∈ S, i ≠ k → x.1 i ≠ 0) ∧ (∀ i ∈ T, x.2 i ≠ 0) := by
    rcases pair_zeros gen ok hs ht hx with ⟨h,_⟩|⟨⟨m,_,_,other⟩,all⟩|⟨h,_⟩
    · exact (h k hk xk).elim
    · have eq : k = m := by_contra fun ne => other k hk ne xk
      subst m
      exact ⟨other,all⟩
    · exact (h k hk xk).elim
  have same : T = T' := Finset.eq_of_subset_of_card_le
    (fun i hi => by_contra fun n => support.2 i hi (hx'.2.1.2 i n)) (by omega)
  subst T'
  have card : (S.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk,hs]
  obtain ⟨i,j,ij,er⟩ := Finset.card_eq_two.mp card
  have ei := Finset.mem_erase.mp (show i ∈ S.erase k by rw [er]; simp)
  have ej := Finset.mem_erase.mp (show j ∈ S.erase k by rw [er]; simp)
  have ii : i ∈ S' := by_contra fun h => support.1 _ ei.2 ei.1 (hx'.1.2 _ h)
  have jj : j ∈ S' := by_contra fun h => support.1 _ ej.2 ej.1 (hx'.1.2 _ h)
  obtain ⟨l,hl,nl⟩ := Finset.not_subset.mp (show ¬ S' ⊆ S from
    fun sub => diff (Finset.eq_of_subset_of_card_le sub (by omega)).symm)
  have il : i ≠ l := fun h => nl (h ▸ ei.2)
  have jl : j ≠ l := fun h => nl (h ▸ ej.2)
  have kl : k ≠ l := fun h => nl (h ▸ hk)
  have aS : S = {i,j,k} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ei.2,ej.2,hk]
    simp [hs,ij,ei.1,ej.1]
  have bS : S' = {i,j,l} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ii,jj,hl]
    simp [hs',ij,il,jl]
  subst S
  subst S'
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨A,ta,pa⟩ := bent_direction inj gen ij ab ac bc ok
    (support.1 _ ei.2 ei.1) (support.1 _ ej.2 ej.1)
  obtain ⟨B,tb,pb,pb'⟩ := flat_direction inj gen ij ei.1 ej.1 il jl kl ab ac bc ok ok'
    hx hy hx' hz xy xz
  exact ⟨(A,B),⟨ta,tb,pa,pb⟩,⟨ta,tb,pa,pb'⟩⟩

theorem vertex_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : (S,T) ≠ (S',T'))
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F := by
  by_cases l : S = S'
  · have r : T ≠ T' := fun e => diff (Prod.ext l e)
    obtain ⟨F,a,b⟩ := left_frame inj gen ok.flip ok'.flip ht hs ht' hs' r (flip_pair hx) (flip_pair hy)
      (flip_pair hx') (flip_pair hz) (fun e => xy (Prod.swap_injective e))
      (fun e => xz (Prod.swap_injective e))
    exact ⟨F.swap,⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩,⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩⟩
  exact left_frame inj gen ok ok' hs ht hs' ht' l hx hy hx' hz xy xz

end
end WeakSakuma.Position
end
