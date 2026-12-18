module
public import DoubleBlocks

/-!
# Endpoints of a transverse triangle intersection

If one barycentric coordinate drops to zero, the resulting edge
meets the opposite face at an interior point of both. The determinant
of the three directions simultaneously gives uniqueness of the pair
of source points. Thus the loss of a coordinate occurs at just one
point of the pair, with all five remaining coordinates positive.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x y : (V → ℝ) × (V → ℝ)}

theorem admissible.flip (ok : admissible K W S T) : admissible K W T S := by
  obtain ⟨s,t,a,b,d,c,e⟩ := ok
  exact ⟨t,s,b,a,d.symm,e,c⟩

theorem flip_pair (hx : x ∈ facePair K v S T) : x.swap ∈ facePair K v T S :=
  ⟨hx.2.1,hx.1,hx.2.2.symm⟩

private theorem pair_sum {x : V → ℝ} (h : x ∈ K.core S) :
    combine v x = ∑ i ∈ S, x i • v i :=
  (Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => by rw [h.2 i hi,zero_smul])).symm

private theorem pair_parameters [DecidableEq V] {j k a b c : V}
    (jk : j ≠ k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : x ∈ facePair K v {j,k} {a,b,c}) :
    x.1 j + x.1 k = 1 ∧ x.2 a + (x.2 b + x.2 c) = 1 ∧
    v j + x.1 k • (v k - v j) = v a + x.2 b • (v b - v a) + x.2 c • (v c - v a) := by
  have left : x.1 j + x.1 k = 1 := by
    simpa [Tower.Complex.mass,jk] using K.mass_one _ hx.1
  have right : x.2 a + (x.2 b + x.2 c) = 1 := by
    simpa [Tower.Complex.mass,ab,ac,bc] using K.mass_one _ hx.2.1
  refine ⟨left,right,?_⟩
  calc
    _ = combine v x.1 := by
      rw [pair_sum hx.1]
      simp only [Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [jk]),
        Finset.sum_singleton,show x.1 j = 1 - x.1 k by linarith]
      module
    _ = combine v x.2 := hx.2.2
    _ = _ := by
      rw [pair_sum hx.2.1]
      simp only [Finset.sum_insert (show a ∉ ({b,c} : Finset V) by simp [ab,ac]),
        Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [bc]),Finset.sum_singleton,
        show x.2 a = 1 - (x.2 b + x.2 c) by linarith]
      module

private theorem determine {a b c j k : R3} (det : vol (b-a) (c-a) (k-j) ≠ 0)
    {u w r u' w' r' : ℝ}
    (le : j + r • (k-j) = a + u • (b-a) + w • (c-a))
    (ri : j + r' • (k-j) = a + u' • (b-a) + w' • (c-a)) :
    u = u' ∧ w = w' ∧ r = r' := by
  have iden {s t p : ℝ} (eq : j + p • (k-j) = a + s • (b-a) + t • (c-a)) :
      j-a = s • (b-a) + t • (c-a) - p • (k-j) := by
    calc
      _ = (j + p • (k-j)) - a - p • (k-j) := by module
      _ = _ := by rw [eq]; module
  obtain ⟨h₁,h₂,h₃⟩ := volume_coordinates (iden le) det
  obtain ⟨k₁,k₂,k₃⟩ := volume_coordinates (iden ri) det
  exact ⟨h₁.symm.trans k₁,h₂.symm.trans k₂,h₃.symm.trans k₃⟩

theorem edge_triangle_pair (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 2) (ht : T.card = 3) (hx : x ∈ facePair K v S T) :
    (∀ i ∈ S, x.1 i ≠ 0) ∧ (∀ i ∈ T, x.2 i ≠ 0) ∧
    ∀ y ∈ facePair K v S T, x = y := by
  classical
  obtain ⟨j,k,jk,rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨_,_,ws,wt,dis,_,_⟩ := ok
  have far (u z : V) (hu : u ∈ ({j,k} : Finset V)) (hz : z ∈ ({a,b,c} : Finset V)) :
      u ≠ z := fun e => Finset.disjoint_left.mp dis hu (e.symm ▸ hz)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ k := ⟨ab,ac,(far k a (by simp) (by simp)).symm⟩
  have fj : j ≠ b ∧ j ≠ c ∧ j ≠ k :=
    ⟨far j b (by simp) (by simp),far j c (by simp) (by simp),jk⟩
  let test : Test W := ⟨b,c,k,a,a,j,wt (by simp),wt (by simp),ws (by simp),bc,
    (far k b (by simp) (by simp)).symm,(far k c (by simp) (by simp)).symm,fa,fa,fj⟩
  have det : vol (v b - v a) (v c - v a) (v k - v j) ≠ 0 := gen test
  obtain ⟨l,r,e⟩ := pair_parameters jk ab ac bc hx
  have hit : alongLine (v j) (v k) (x.1 k) ∈ edge (v j) (v k) ∩ triangle (v a) (v b) (v c) :=
    ⟨⟨x.1 k,⟨K.nonneg _ hx.1.1 _,by linarith [K.nonneg _ hx.1.1 j]⟩,rfl⟩,
      x.2 b,x.2 c,K.nonneg _ hx.2.1.1 _,K.nonneg _ hx.2.1.1 _,
      by linarith [K.nonneg _ hx.2.1.1 a],e⟩
  have cut : ∃ t u w : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ 0 < u ∧ 0 < w ∧ u + w < 1 ∧
      alongLine (v j) (v k) (x.1 k) = alongLine (v j) (v k) t ∧
      alongLine (v j) (v k) (x.1 k) =
        v a + u • (v b - v a) + w • (v c - v a) :=
    gen.interior_piercing test (ws (show j ∈ (↑({j,k} : Finset V) : Set V) by simp))
      (far j a (by simp) (by simp)) hit
  obtain ⟨t,u,w,⟨t₀,t₁⟩,pu,pw,sum,line,face⟩ := cut
  obtain ⟨bu,cw,kt⟩ := determine det e (line.symm.trans face)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> linarith
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> linarith
  intro y hy
  obtain ⟨l',r',e'⟩ := pair_parameters jk ab ac bc hy
  obtain ⟨sameb,samec,samek⟩ := determine det e e'
  apply Prod.ext
  · funext i
    by_cases h : i ∈ ({j,k} : Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> linarith
    rw [hx.1.2 i h,hy.1.2 i h]
  · funext i
    by_cases h : i ∈ ({a,b,c} : Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> linarith
    rw [hx.2.1.2 i h,hy.2.1.2 i h]

private theorem erase_left_pair [DecidableEq V] (hx : x ∈ facePair K v S T)
    {i : V} (zx : x.1 i = 0) : x ∈ facePair K v (S.erase i) T := by
  refine ⟨⟨hx.1.1,?_⟩,hx.2⟩
  intro j hj
  by_cases eq : j = i
  · exact eq.symm ▸ zx
  exact hx.1.2 j (fun m => hj (Finset.mem_erase.mpr ⟨eq,m⟩))

private theorem erase_left_ok [DecidableEq V] (ok : admissible K W S T) (hs : S.card = 3)
    {i : V} (hi : i ∈ S) : admissible K W (S.erase i) T ∧ (S.erase i).card = 2 := by
  obtain ⟨⟨z,hz,p⟩,t,ws,wt,dis,_,nt⟩ := ok
  have card : (S.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi,hs]
  have sub := Finset.erase_subset i S
  exact ⟨⟨⟨z,hz,fun k hk => p k (sub hk)⟩,t,fun _ h => ws (sub h),wt,
    dis.mono_left sub,card.le.trans (by decide),nt⟩,card⟩

theorem pair_left_unique (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) {i : V} (hi : i ∈ S) (zx : x.1 i = 0)
    (zy : y.1 i = 0) : x = y := by
  classical
  obtain ⟨oe,c⟩ := erase_left_ok ok hs hi
  exact (edge_triangle_pair gen oe c ht (erase_left_pair hx zx)).2.2 y (erase_left_pair hy zy)

theorem pair_right_unique (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) {i : V} (hi : i ∈ T) (zx : x.2 i = 0)
    (zy : y.2 i = 0) : x = y :=
  Prod.swap_injective (pair_left_unique gen ok.flip ht hs (flip_pair hx) (flip_pair hy) hi zx zy)

private theorem left_zero (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (zx : x.1 i = 0) :
    (∀ j ∈ S, j ≠ i → x.1 j ≠ 0) ∧ (∀ j ∈ T, x.2 j ≠ 0) := by
  classical
  obtain ⟨oe,c⟩ := erase_left_ok ok hs hi
  obtain ⟨l,r,_⟩ := edge_triangle_pair gen oe c ht (erase_left_pair hx zx)
  exact ⟨fun j hj ne => l j (Finset.mem_erase.mpr ⟨ne,hj⟩),r⟩

theorem pair_zeros (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T) :
    ((∀ i ∈ S, x.1 i ≠ 0) ∧ (∀ i ∈ T, x.2 i ≠ 0)) ∨
    ((∃ i ∈ S, x.1 i = 0 ∧ ∀ j ∈ S, j ≠ i → x.1 j ≠ 0) ∧ (∀ i ∈ T, x.2 i ≠ 0)) ∨
    ((∀ i ∈ S, x.1 i ≠ 0) ∧ (∃ i ∈ T, x.2 i = 0 ∧ ∀ j ∈ T, j ≠ i → x.2 j ≠ 0)) := by
  by_cases l : ∀ i ∈ S, x.1 i ≠ 0
  · by_cases r : ∀ i ∈ T, x.2 i ≠ 0
    · exact .inl ⟨l,r⟩
    push Not at r
    obtain ⟨i,hi,hz⟩ := r
    exact .inr (.inr ⟨l,i,hi,hz,(left_zero gen ok.flip ht hs (flip_pair hx) hi hz).1⟩)
  push Not at l
  obtain ⟨i,hi,hz⟩ := l
  obtain ⟨all,other⟩ := left_zero gen ok hs ht hx hi hz
  exact .inr (.inl ⟨⟨i,hi,hz,all⟩,other⟩)

end
end WeakSakuma.Position
end
