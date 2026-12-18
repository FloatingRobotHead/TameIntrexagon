module
public import BlendInj

/-!
# A uniform width on a polygonal graph

For nearby points only edges containing the center matter. Different
edges at a center go to opposite sides of its transverse plane. The
width can be chosen for all edges together before the graph map is
specified.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

namespace BlendLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Follows (δ : ℝ) (C A B : E → R3) (a b : E) (k : E × ℝ × ℝ → R3) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
    k ((1-t) • a + t • b,u,v) =
      joinMap δ (C a) (C b) (A a) (A b) (B a) (B b) t u v

def box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

theorem piece (C A B : E → R3) (a b : E)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C b - C a) ((1-s) • A a + s • A b) ((1-t) • B a + t • B b) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, Follows δ C A B a b k →
      InjOn k (segment ℝ a b ×ˢ box) := by
  filter_upwards [joinMap_inj _ _ _ _ _ _ nz] with δ hδ k l
  rw [segment_eq_image]
  rintro ⟨_,u,v⟩ ⟨⟨t,ht,rfl⟩,hu,hv⟩ ⟨_,w,z⟩ ⟨⟨r,hr,rfl⟩,hw,hz⟩ eq
  have d := (l t ht u hu v hv).symm.trans (eq.trans (l r hr w hw z hz))
  obtain ⟨rfl,rfl,rfl⟩ := hδ _ _ _ _ _ _ d
  rfl

def OnSide (C A B : E → R3) (x y : E) (k : E × ℝ × ℝ → R3) : Prop :=
  ∀ p ∈ segment ℝ x y ×ˢ box, p.1 ≠ x →
    0 < vol (k p - C x) (A x) (B x) * vol (C y - C x) (A x) (B x)

theorem side (C A B : E → R3) (a b : E)
    (nz : vol (C b - C a) (A a) (B a) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, Follows δ C A B a b k ∨ Follows δ C A B b a k →
      OnSide C A B a b k := by
  filter_upwards [joinMap_sign (C a) (C b) (A a) (A b) (B a) (B b) nz] with δ hδ k h
  unfold OnSide
  rw [segment_eq_image]
  rintro ⟨_,u,v⟩ ⟨⟨t,ht,rfl⟩,hu,hv⟩ ne
  have pos : 0 < t := ht.1.lt_of_ne fun eq => ne (by simp [← eq])
  apply hδ t ht u hu v hv _ _ pos
  rcases h with l | l
  · exact Or.inl (l t ht u hu v hv)
  right
  have e := l (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ u hu v hv
  rw [sub_sub_cancel,add_comm] at e
  exact e

theorem directed (C A B : E → R3) (a b : E)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C b - C a) ((1-s) • A a + s • A b) ((1-t) • B a + t • B b) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, Follows δ C A B a b k →
      ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) → OnSide C A B x y k := by
  have za : vol (C b - C a) (A a) (B a) ≠ 0 := by
    have h : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    simpa using nz 0 h 0 h
  have zb : vol (C a - C b) (A b) (B b) ≠ 0 := by
    have h : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have g : vol (C b - C a) (A b) (B b) ≠ 0 := by simpa using nz 1 h 1 h
    rw [show vol (C a - C b) (A b) (B b) = -vol (C b - C a) (A b) (B b) by
      simp [vol]; ring]
    exact neg_ne_zero.mpr g
  filter_upwards [side C A B a b za,side C A B b a zb] with δ l r k h x y eq
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l k (.inl h)
  exact r k (.inr h)

theorem exclusive {u v w : ℝ} (a : 0 < w*u) (b : 0 < w*v) (c : u*v < 0) : False := by
  have e := mul_pos a b
  rw [mul_mul_mul_comm] at e
  exact e.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg w) c.le)

theorem orient {x a b : E} (e : x = a ∨ x = b) :
    ∃ y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ segment ℝ a b = segment ℝ x y := by
  rcases e with rfl|rfl
  · exact ⟨b,.inl ⟨rfl,rfl⟩,rfl⟩
  exact ⟨a,.inr ⟨rfl,rfl⟩,segment_symm ..⟩

end BlendLocal
open BlendLocal

theorem blend_local {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {Z : Set E} (a b : J → E) (cover : Z = ⋃ i, segment ℝ (a i) (b i))
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (C A B : E → R3)
    (nz : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C (b i) - C (a i)) ((1-s) • A (a i) + s • A (b i))
        ((1-t) • B (a i) + t • B (b i)) ≠ 0)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) →
      (x = a j ∧ z = b j ∨ x = b j ∧ z = a j) →
      vol (C y - C x) (A x) (B x) * vol (C z - C x) (A x) (B x) < 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : E × ℝ × ℝ → R3,
      (∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
        k ((1-t) • a i + t • b i,u,v) =
          joinMap δ (C (a i)) (C (b i)) (A (a i)) (A (b i)) (B (a i)) (B (b i)) t u v) →
      ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)), InjOn k (O ∩ (Prod.fst ⁻¹' Z)) := by
  filter_upwards [eventually_all.mpr (fun i => piece C A B (a i) (b i) (nz i)),
    eventually_all.mpr (fun i => directed C A B (a i) (b i) (nz i))] with δ inj side k hk x _
  let S := {y | ∀ i, y ∈ segment ℝ (a i) (b i) → x ∈ segment ℝ (a i) (b i)}
  have m : S ∈ 𝓝 x := by
    apply eventually_all.mpr
    intro i
    by_cases e : x ∈ segment ℝ (a i) (b i)
    · exact Eventually.of_forall (fun _ _ => e)
    have closed : IsClosed (segment ℝ (a i) (b i)) := by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have off : ∀ᶠ y in 𝓝 x, y ∉ segment ℝ (a i) (b i) := closed.isOpen_compl.mem_nhds e
    exact off.mono fun _ ey f => (ey f).elim
  have h : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) zero_lt_one
  refine ⟨S ×ˢ box,prod_mem_nhds m (prod_mem_nhds h h),?_⟩
  rintro p ⟨⟨sp,bp⟩,hp⟩ q ⟨⟨sq,bq⟩,hq⟩ eq
  rw [mem_preimage,cover] at hp hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  by_cases e : i = j
  · subst j
    exact inj i k (hk i) ⟨hi,bp⟩ ⟨hj,bq⟩ eq
  have xi := sp i hi
  have xj := sq j hj
  by_cases pp : p.1 = x
  · exact inj j k (hk j) ⟨pp.symm ▸ xj,bp⟩ ⟨hj,bq⟩ eq
  by_cases qq : q.1 = x
  · exact inj i k (hk i) ⟨hi,bp⟩ ⟨qq.symm ▸ xi,bq⟩ eq
  obtain ⟨y,ey,sy⟩ := orient (meet i j e x xi xj)
  obtain ⟨z,ez,sz⟩ := orient (meet j i (Ne.symm e) x xj xi)
  rw [sy] at hi
  rw [sz] at hj
  have l := side i k (hk i) x y ey p ⟨hi,bp⟩ pp
  have r := side j k (hk j) x z ez q ⟨hj,bq⟩ qq
  rw [eq] at l
  exact (exclusive l r (adj i j e x y z ey ez)).elim

end
end WeakSakuma.Position
end
