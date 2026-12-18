module

public import RearKey

@[expose] public section

namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

def bad (l : LineParam) (n m : ℤ) : Set Data :=
  {lineCode (through K l)} ×ˢ {0} ×ˢ piece K l n ×ˢ piece K l m

theorem bad_small (l : LineParam) (n m : ℤ) :
    IsCompact (bad K l n m) ∧ IsTotallyDisconnected (bad K l n m) := by
  obtain ⟨cn,dn⟩ := piece_small K l n
  obtain ⟨cm,dm⟩ := piece_small K l m
  refine ⟨isCompact_singleton.prod (isCompact_singleton.prod (cn.prod cm)),?_⟩
  intro T sub conn x hx y hy
  have e₁ : x.1 = y.1 := (show x.1 = lineCode (through K l) from (sub hx).1).trans
      (show y.1 = lineCode (through K l) from (sub hy).1).symm
  have e₂ : x.2.1 = y.2.1 := (show x.2.1 = 0 from (sub hx).2.1).trans
      (show y.2.1 = 0 from (sub hy).2.1).symm
  refine Prod.ext e₁ (Prod.ext e₂ (Prod.ext ?_ ?_))
  · exact dn _ (image_subset_iff.mpr (fun _ h => (sub h).2.2.1))
      (conn.image (fun x => x.2.2.1) continuous_snd.snd.fst.continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  exact dm _ (image_subset_iff.mpr (fun _ h => (sub h).2.2.2))
    (conn.image (fun x => x.2.2.2) continuous_snd.snd.snd.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem pair_on (ht : 0 < τ) (x : FrameBase τ) (l : LineParam)
    (eq : through K (wz K hw hs x) = through K l)
    (on : ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) (i : Bool) :
    ∃ n : ℤ, pair K hw hs x i ∈ piece K l n := by
  let a := start x i
  let b := a + gap w x i
  let q := lineCoordinate K.curve (through K (wz K hw hs x))
  let n := ⌊2*q a⌋
  have ha := start_mem ht x i
  have hg := gap_mem hs x i
  have qa : q a ∈ collapsed K l := by
    unfold collapsed
    rw [← eq]
    refine ⟨a,⟨⟨ha.1,ha.2.trans (by norm_num)⟩,?_⟩,rfl⟩
    cases i; exact on 0; exact on 2
  have qb : q b ∈ collapsed K l := by
    unfold collapsed
    rw [← eq]
    refine ⟨b,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · unfold b a; linarith [ha.1,hg.1]
    · unfold b a; linarith [ha.2,hg.2]
    cases i; exact on 1; exact on 3
  refine ⟨n,(q a,q b),⟨⟨qa,?_,?_⟩,qb⟩,rfl⟩
  · change (⌊2*q a⌋ : ℝ)/2 ≤ q a
    linarith [Int.floor_le (2*q a)]
  · change q a ≤ (⌊2*q a⌋ : ℝ)/2 + 1/2
    linarith [Int.lt_floor_add_one (2*q a)]

theorem bad_cover (ht : 0 < τ) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, ¬ GoodRear K hw hs x → key K hw hs x ∈ ⋃₀ E := by
  let T := rationalLines K ∩ range (through K)
  letI : Countable T := ((show (rationalLines K).Countable from countable_range _).mono
    (show T ⊆ _ from inter_subset_left)).to_subtype
  have rep (j : T) : ∃ l, through K l = j.val := j.property.2
  choose P hP using rep
  let D (q : T × ℤ × ℤ) := bad K (P q.1) q.2.1 q.2.2
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact bad_small K _ _ _
  intro x h
  unfold GoodRear at h
  push Not at h
  let j : T := ⟨_,h.2,mem_range_self _⟩
  have eq : through K (wz K hw hs x) = through K (P j) := (hP j).symm
  obtain ⟨n,hn⟩ := pair_on K hw hs ht x (P j) eq h.1 false
  obtain ⟨m,hm⟩ := pair_on K hw hs ht x (P j) eq h.1 true
  refine mem_sUnion.mpr ⟨D (j,n,m),mem_range_self _,congrArg lineCode eq,?_,hn,hm⟩
  change (mark K hw hs x, mark K hw hs x • (K.curve x.1.1.val,x.1.2.val,(x.2 false).val,(x.2 true).val)) = (0 : ℝ × (Space × ℝ × ℝ × ℝ))
  rw [(mark_zero K hw hs x).mpr h.1,zero_smul]
  rfl

end
end Tame.Ray.Box.Rear
