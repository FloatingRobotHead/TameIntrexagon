module
public import SignIdentity
public import Coherent

/-!
# Opposite outgoing signs at a vertex of the double locus

Two different ordered triangle pairs can meet only when one triangle
changes across an edge. The orientation weights of the two triangles on that edge
are opposite. All other factors of the endpoint sign formula are common
or strictly positive.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

private theorem negative_product {s t a b A B c d m n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (areas : A * B < 0) (hc : c ≠ 0) (hd : d ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (left : a * s = 2 * A * c * d * m) (right : b * t = 2 * B * c * d * n) :
    s * t < 0 := by
  have neg : (a * b) * (s * t) < 0 := by
    calc
      _ = (a * s) * (b * t) := by ring
      _ = A * B * ((2 * c * d)^2 * (m * n)) := by rw [left,right]; ring
      _ < 0 := mul_neg_of_neg_of_pos areas (mul_pos
        (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd)) (mul_pos hm hn))
  exact neg_of_mul_neg_right neg (mul_pos ha hb).le

private theorem through_edge {i j k l a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) (ok' : admissible K W {i,j,l} {a,b,c})
    (hx : x ∈ facePair K v {i,j,k} {a,b,c}) (hy : y ∈ facePair K v {i,j,k} {a,b,c})
    (hx' : x ∈ facePair K v {i,j,l} {a,b,c}) (hz : z ∈ facePair K v {i,j,l} {a,b,c})
    (xy : x ≠ y) (xz : x ≠ z) :
    pairSign u v {i,j,k} {a,b,c} x y * pairSign u v {i,j,l} {a,b,c} x z < 0 := by
  have hs : ({i,j,k} : Finset V).card = 3 := by simp [ij,ik,jk]
  have hs' : ({i,j,l} : Finset V).card = 3 := by simp [ij,il,jl]
  have ht : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  have yk : 0 < y.1 k := lt_of_le_of_ne (K.nonneg _ hy.1.1 k) (fun e =>
    xy (pair_left_unique gen ok hs ht hx hy (by simp) xk e.symm))
  have zl : 0 < z.1 l := lt_of_le_of_ne (K.nonneg _ hz.1.1 l) (fun e =>
    xz (pair_left_unique gen ok' hs' ht hx' hz (by simp) xl e.symm))
  have far (r s : V) (hr : r ∈ ({i,j,k} : Finset V)) (hs : s ∈ ({a,b,c} : Finset V)) :
      r ≠ s := fun e => Finset.disjoint_left.mp ok.2.2.2.2.1 hr (e.symm ▸ hs)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ j := ⟨ab,ac,(far j a (by simp) (by simp)).symm⟩
  have fi : i ≠ b ∧ i ≠ c ∧ i ≠ j :=
    ⟨far i b (by simp) (by simp),far i c (by simp) (by simp),ij⟩
  have det : vol (v b - v a) (v c - v a) (v j - v i) ≠ 0 :=
    gen ⟨b,c,j,a,a,i,ok.2.2.2.1 (by simp),ok.2.2.2.1 (by simp),ok.2.2.1 (by simp),bc,
      (far j b (by simp) (by simp)).symm,(far j c (by simp) (by simp)).symm,fa,fa,fi⟩
  exact negative_product yk zl (inj.adj ij ik jk il jl kl ok.1 ok'.1)
    (inj.ne ab ac bc ok.2.1) det (pair_motion_pos gen ok hs ht hx hy xy)
    (pair_motion_pos gen ok' hs' ht hx' hz xz)
    (pairSign_identity u v ij ik jk ab ac bc hx hy xk)
    (pairSign_identity u v ij il jl ab ac bc hx' hz xl)

private theorem left_change (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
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
  exact through_edge inj gen ij ei.1 ej.1 il jl kl ab ac bc ok ok' hx hy hx' hz xy xz

theorem pairSign_turn (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : (S,T) ≠ (S',T'))
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  by_cases l : S = S'
  · have r : T ≠ T' := fun e => diff (Prod.ext l e)
    have h := left_change inj gen ok.flip ok'.flip ht hs ht' hs' r (flip_pair hx) (flip_pair hy)
      (flip_pair hx') (flip_pair hz) (fun e => xy (Prod.swap_injective e))
      (fun e => xz (Prod.swap_injective e))
    rwa [pairSign_swap,pairSign_swap,neg_mul_neg] at h
  exact left_change inj gen ok ok' hs ht hs' ht' l hx hy hx' hz xy xz

end
end WeakSakuma.Position
end
