module
public import PairDirection
public import PairZeros

/-! # Nondegeneracy of a transverse triangle pair

Full support permits displacement in both directions, which excludes a
segment endpoint. With one vanishing coordinate, a suitable sign of the
nonzero direction still gives another point of the intersection.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3}
    {K : Tower.Complex V} {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}

private theorem signed_direction (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T) :
    ∃ d, PairDirection v S T d ∧
      (∀ i ∈ S, x.1 i = 0 → 0 ≤ d.1 i) ∧ (∀ i ∈ T, x.2 i = 0 → 0 ≤ d.2 i) := by
  obtain ⟨d,dv⟩ := pair_direction v hs ht
  rcases pair_zeros gen ok hs ht hx with ⟨l,r⟩|⟨⟨i,_,_,other⟩,r⟩|⟨l,i,_,_,other⟩
  · exact ⟨d,dv,fun j hj h => (l j hj h).elim,fun j hj h => (r j hj h).elim⟩
  · obtain ⟨u,hu,n⟩ : ∃ u, PairDirection v S T u ∧ 0 ≤ u.1 i := by
      rcases le_total 0 (d.1 i) with h|h
      · exact ⟨d,dv,h⟩
      · exact ⟨-d,dv.neg,neg_nonneg.mpr h⟩
    refine ⟨u,hu,?_,fun j hj h => (r j hj h).elim⟩
    intro j hj h
    have eq : j = i := by_contra fun ne => other j hj ne h
    exact eq.symm ▸ n
  · obtain ⟨u,hu,n⟩ : ∃ u, PairDirection v S T u ∧ 0 ≤ u.2 i := by
      rcases le_total 0 (d.2 i) with h|h
      · exact ⟨d,dv,h⟩
      · exact ⟨-d,dv.neg,neg_nonneg.mpr h⟩
    refine ⟨u,hu,fun j hj h => (l j hj h).elim,?_⟩
    intro j hj h
    have eq : j = i := by_contra fun ne => other j hj ne h
    exact eq.symm ▸ n

theorem pair_nondegenerate (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T) :
    ∃ y ∈ facePair K v S T, y ≠ x := by
  obtain ⟨d,dv,l,r⟩ := signed_direction gen ok hs ht hx
  obtain ⟨t,ht,mem⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (dv.near ok.1 ok.2.1 hx l r)).exists
  exact ⟨_,mem,fun eq => (smul_ne_zero ht.ne' dv.ne) (add_eq_left.mp eq)⟩

private theorem no_opposites {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q w : E} (ne : w ≠ 0) (a : p + w ∈ segment ℝ p q)
    (b : p + -w ∈ segment ℝ p q) : False := by
  have param {z : E} (h : p + z ∈ segment ℝ p q) : ∃ c : ℝ, 0 ≤ c ∧ c • (q - p) = z := by
    obtain ⟨u,c,_,hc,total,eq⟩ := h
    refine ⟨c,hc,add_left_cancel (a := p) ?_⟩
    rw [← eq,show u = 1 - c by linarith]
    module
  obtain ⟨r,hr,er⟩ := param a
  obtain ⟨s,hs,es⟩ := param b
  have sum : (r+s) • (q-p) = 0 := by rw [add_smul,er,es,add_neg_cancel]
  rcases smul_eq_zero.mp sum with h|h
  · exact ne (by rw [← er,show r = 0 by linarith,zero_smul])
  · exact ne (by rw [← er,h,smul_zero])

theorem pair_not_endpoint (_gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (fx : ∀ i ∈ S, x.1 i ≠ 0) (fy : ∀ i ∈ T, x.2 i ≠ 0)
    (eq : facePair K v S T = segment ℝ a b) :
    x ≠ a ∧ x ≠ b := by
  obtain ⟨d,dv⟩ := pair_direction v hs ht
  have moves (u) (du : PairDirection v S T u) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ facePair K v S T :=
    du.near ok.1 ok.2.1 hx (fun i hi h => (fx i hi h).elim) (fun i hi h => (fy i hi h).elim)
  obtain ⟨t,pos,l,r⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((moves d dv).and (moves (-d) dv.neg))).exists
  have ne := smul_ne_zero pos.ne' dv.ne
  rw [smul_neg] at r
  constructor
  · rintro rfl
    rw [eq] at l r
    exact no_opposites ne l r
  · rintro rfl
    rw [eq,segment_symm] at l r
    exact no_opposites ne l r

theorem pair_endpoints (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (eq : facePair K v S T = segment ℝ a b) :
    (x = a ∨ x = b) ↔ (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0) := by
  constructor
  · intro endpoint
    rcases pair_zeros gen ok hs ht hx with ⟨l,r⟩|⟨⟨i,hi,z,_⟩,_⟩|⟨_,i,hi,z,_⟩
    · exact (not_or.mpr (pair_not_endpoint gen ok hs ht hx l r eq) endpoint).elim
    · exact .inl ⟨i,hi,z⟩
    · exact .inr ⟨i,hi,z⟩
  intro zero
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ℝ a b
  have hb : b ∈ facePair K v S T := by rw [eq]; exact right_mem_segment ℝ a b
  obtain ⟨u,w,hu,hw,total,mix⟩ := (show x ∈ segment ℝ a b by rwa [← eq])
  by_cases nz : u = 0
  · right
    rw [← mix,nz,zero_smul,zero_add,show w = 1 by linarith,one_smul]
  have vanish {p q : ℝ} (hq : 0 ≤ q) (e : u * p + w * q = 0) (hp : 0 ≤ p) : p = 0 := by
    have z : u * p = 0 := le_antisymm (by linarith [mul_nonneg hw hq]) (mul_nonneg hu hp)
    exact (mul_eq_zero.mp z).resolve_left nz
  left
  rcases zero with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · apply pair_left_unique gen ok hs ht hx ha hi z
    exact vanish (K.nonneg _ hb.1.1 i) (by change (u • a + w • b).1 i = 0; rw [mix,z])
      (K.nonneg _ ha.1.1 i)
  · apply pair_right_unique gen ok hs ht hx ha hi z
    exact vanish (K.nonneg _ hb.2.1.1 i) (by change (u • a + w • b).2 i = 0; rw [mix,z])
      (K.nonneg _ ha.2.1.1 i)

end
end WeakSakuma.Position
end
