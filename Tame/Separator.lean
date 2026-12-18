module

public import Tame.RayEnd
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Separation in the annulus

If a periodic open set has no winding path, its path components in the
covering strip can be numbered so that translation acts by adding one.
On a sufficiently fine grid every square then has either constant component
number or constant color. Summing the edge quantity (number times change of
color) gives zero around the boundary, contradicting the shift by one.
-/
namespace Tame.Ray.Annulus
open Set
noncomputable section

abbrev Strip := ℝ × Time
abbrev Sq := Time × Time

def shift (n : ℤ) (p : Strip) : Strip := (p.1+n,p.2)

@[simp] theorem shift_zero (p : Strip) : shift 0 p = p := by simp [shift]

theorem shift_add (i j : ℤ) (p : Strip) : shift i (shift j p) = shift (j+i) p := by
  simp [shift,add_assoc]

variable {U : Set Strip}

private theorem labels (period : ∀ (n : ℤ) (p : Strip), p ∈ U → shift n p ∈ U)
    (noLoop : ∀ (p : Strip) (n : ℤ), JoinedIn U p (shift n p) → n = 0) :
    ∃ k : Strip → ℝ, (∀ p, k (shift 1 p) = k p + 1) ∧
      ∀ p q, JoinedIn U p q → k p = k q := by
  classical
  let J (p q : Strip) := p = q ∨ JoinedIn U p q
  have sym {p q} (h : J p q) : J q p := h.imp Eq.symm JoinedIn.symm
  have tr {p q r} (h : J p q) (g : J q r) : J p r := by
    rcases h with rfl|h
    · exact g
    rcases g with rfl|g
    · exact Or.inr h
    exact Or.inr (h.trans g)
  have action (n : ℤ) {p q} (h : J p q) : J (shift n p) (shift n q) := by
    rcases h with rfl|h
    · exact Or.inl rfl
    have c : Continuous (shift n) := (continuous_fst.add continuous_const).prodMk continuous_snd
    exact Or.inr ((h.map c.continuousOn).mono (image_subset_iff.mpr (fun p hp => period n p hp)))
  have unique {p q i j} (h : J (shift i p) q) (g : J (shift j p) q) : i = j := by
    have u : J (shift i p) (shift (j-i) (shift i p)) := by
      rw [shift_add,add_sub_cancel]
      exact tr h (sym g)
    suffices j - i = 0 from (sub_eq_zero.mp this).symm
    rcases u with u|u
    · have a := congrArg Prod.fst u
      change (shift i p).1 = (shift i p).1 + ↑(j-i) at a
      exact_mod_cast (show ((j-i : ℤ) : ℝ) = 0 by linarith)
    · exact noLoop _ _ u
  let orbit (p : Strip) := {x | ∃ i, J (shift i x) p}
  have nonempty (p) : (orbit p).Nonempty := ⟨p,0,Or.inl (shift_zero p)⟩
  let pick (p) := Classical.choose (nonempty p)
  have same {p q} (h : orbit p = orbit q) : pick p = pick q := by
    let select (s : {s : Set Strip // s.Nonempty}) := Classical.choose s.property
    exact congrArg select (show (⟨orbit p,nonempty p⟩ : {s : Set Strip // s.Nonempty}) =
      ⟨orbit q,nonempty q⟩ from Subtype.ext h)
  have mem (p) : ∃ i, J (shift i (pick p)) p := Classical.choose_spec (nonempty p)
  choose k hk using mem
  refine ⟨fun p => (k p : ℝ),?_,?_⟩
  · intro p
    have e : pick (shift 1 p) = pick p := by
      apply same
      ext x
      constructor
      · rintro ⟨i,hi⟩
        have H := action (-1) hi
        rw [shift_add,shift_add,add_neg_cancel,shift_zero] at H
        exact ⟨_,H⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1, by rw [← shift_add]; exact action 1 hi⟩
    have a := hk (shift 1 p)
    rw [e] at a
    have b := action 1 (hk p)
    rw [shift_add] at b
    dsimp only
    exact_mod_cast unique a b
  · intro p q h
    have e : pick p = pick q := by
      apply same
      ext x
      exact ⟨fun ⟨i,hi⟩ => ⟨i,tr hi (Or.inr h)⟩,fun ⟨i,hi⟩ => ⟨i,tr hi (Or.inr h.symm)⟩⟩
    have a := tr (hk p) (Or.inr h)
    rw [e] at a
    dsimp only
    exact_mod_cast unique a (hk q)

private theorem grid (k b : ℕ → ℕ → ℝ) (N : ℕ)
    (bottom : ∀ i, b i 0 = 0) (top : ∀ i, b i N = 1)
    (period : ∀ j, b N j = b 0 j) (number : ∀ j, k N j = k 0 j + 1)
    (cell : ∀ i j, (k (i+1) j = k i j ∧ k i (j+1) = k i j) ∨
      (b (i+1) j = b i j ∧ b i (j+1) = b i j ∧ b (i+1) (j+1) = b i j)) : False := by
  let V (i j : ℕ) := k i j * (b i (j+1) - b i j)
  let H (i j : ℕ) := k i j * (b (i+1) j - b i j)
  have curl (i j) : V (i+1) j - V i j = H i (j+1) - H i j := by
    unfold V H
    rcases cell i j with ⟨h,g⟩|⟨h,g,f⟩
    · rw [h,g]
      ring
    · simp only [h,g,f,sub_self,mul_zero]
  have bound (j) : V N j - V 0 j = b 0 (j+1) - b 0 j := by
    simp only [V,period,number]
    ring
  have eq : (1 : ℝ) = 0 := calc
    _ = b 0 N - b 0 0 := by rw [bottom, top, sub_zero]
    _ = ∑ j ∈ Finset.range N, (V N j - V 0 j) := by
      simp_rw [bound]
      exact (Finset.sum_range_sub (b 0) N).symm
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (V (i+1) j - V i j) := by
      exact Finset.sum_congr rfl (fun j _ => (Finset.sum_range_sub (fun i => V i j) N).symm)
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (H i (j+1) - H i j) := by
      simp_rw [curl]
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range N, (H i N - H i 0) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_range_sub (H i) N)
    _ = 0 := by simp [H,bottom,top]
  exact one_ne_zero eq

def Seam (A : Set Sq) : Prop := ∀ y, (0,y) ∈ A ↔ (1,y) ∈ A

set_option maxHeartbeats 600000 in
private theorem coloring {A B : Set Sq}
    (ha : IsClosed A) (hb : IsClosed B) (sa : Seam A) (sb : Seam B)
    (dis : Disjoint A B) :
    ∃ g : Sq → ℝ, Continuous g ∧ (∀ y, g (0,y) = g (1,y)) ∧
      (∀ p ∈ A, g p < 0) ∧ (∀ p ∈ B, 0 < g p) := by
  obtain ⟨F,hA,hB,hF⟩ := exists_continuous_zero_one_of_isClosed ha hb dis
  let w (p : Sq) := (1-p.1.val)*F (1,p.2) + p.1.val*F (0,p.2)
  let g (p : Sq) := F p + w p - 1 + (2*F p - 1)*p.1.val*(1-p.1.val)
  have cx : Continuous (fun p : Sq => p.1.val) := continuous_fst.subtype_val
  have cw : Continuous w := ((continuous_const.sub cx).mul
    (F.continuous.comp (continuous_const.prodMk continuous_snd))).add
      (cx.mul (F.continuous.comp (continuous_const.prodMk continuous_snd)))
  have cg : Continuous g := ((F.continuous.add cw).sub continuous_const).add
    ((((continuous_const.mul F.continuous).sub continuous_const).mul cx).mul
      (continuous_const.sub cx))
  have eg (y : Time) : g (0,y) = g (1,y) := by simp [g,w]; ring
  have interior (x : Time) (h0 : x ≠ 0) (h1 : x ≠ 1) : 0 < x.val * (1-x.val) :=
    mul_pos (x.property.1.lt_of_ne (fun e => h0 (Subtype.ext e.symm)))
      (sub_pos.mpr (x.property.2.lt_of_ne (fun e => h1 (Subtype.ext e))))
  have bounds (x y : Time) : 0 ≤ w (x,y) ∧ w (x,y) ≤ 1 := by
    have a := sub_nonneg.mpr x.property.2
    have b := x.property.1
    exact ⟨add_nonneg (mul_nonneg a (hF (1,y)).1) (mul_nonneg b (hF (0,y)).1),
      (add_le_add (mul_le_of_le_one_right a (hF (1,y)).2)
        (mul_le_of_le_one_right b (hF (0,y)).2)).trans (by linarith)⟩
  refine ⟨g,cg,eg,?_,?_⟩
  · rintro ⟨x,y⟩ p
    have z : F (x,y) = 0 := hA p
    by_cases lo : x = 0
    · subst x
      have e : F (1,y) = 0 := hA ((sa y).mp p)
      simp [g,w,z,e]
    by_cases hi : x = 1
    · subst x
      have e : F (0,y) = 0 := hA ((sa y).mpr p)
      simp [g,w,z,e]
    simp only [g,z]
    linarith [(bounds x y).2,interior x lo hi]
  · rintro ⟨x,y⟩ p
    have z : F (x,y) = 1 := hB p
    by_cases lo : x = 0
    · subst x
      have e : F (1,y) = 1 := hB ((sb y).mp p)
      simp [g,w,z,e]
    by_cases hi : x = 1
    · subst x
      have e : F (0,y) = 1 := hB ((sb y).mpr p)
      simp [g,w,z,e]
    simp only [g,z]
    linarith [(bounds x y).1,interior x lo hi]

def lift (p : Sq) : Strip := (p.1.val,p.2)

private theorem rect {x X y Y : Time} (hx : x ≤ X) (hy : y ≤ Y)
    (all : ∀ p ∈ Icc x X ×ˢ Icc y Y, lift p ∈ U) :
    JoinedIn U (lift (x,y)) (lift (X,Y)) := by
  let γ : Path (lift (x,y)) (lift (X,Y)) :=
    { toFun := fun t => lift (Icc.convexComb x X t, Icc.convexComb y Y t)
      continuous_toFun := by
        unfold lift Icc.convexComb
        fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨γ, fun t => all (_,_) ?_⟩
  exact ⟨⟨Icc.le_convexComb hx t,Icc.convexComb_le hx t⟩,
    ⟨Icc.le_convexComb hy t,Icc.convexComb_le hy t⟩⟩

/-- Disjoint closed sets containing opposite rims leave a winding path in
the annulus. The path is given as a lift to the real covering strip. -/
theorem separator {A B : Set Sq} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (low : ∀ x, (x,0) ∈ A) (high : ∀ x, (x,1) ∈ B) (dis : Disjoint A B) :
    ∃ (p : Strip) (n : ℤ), n ≠ 0 ∧
      JoinedIn {q : Strip | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p) := by
  let U := {q : Strip | (wrap q.1,q.2) ∉ A ∪ B}
  by_contra no
  have noLoop (p : Strip) (n : ℤ) (h : JoinedIn U p (shift n p)) : n = 0 :=
    by_contra fun hn => no ⟨p,n,hn,h⟩
  have period (n : ℤ) (p : Strip) (h : p ∈ U) : shift n p ∈ U := by
    simpa only [U,shift,mem_setOf_eq,wrap_add] using h
  have up (p : Sq) (hp : p ∉ A ∪ B) : lift p ∈ U := by
    rcases p with ⟨x,y⟩
    change (wrap x.val, y) ∉ A ∪ B
    rcases x.property.2.eq_or_lt with eq|lt
    · have e : x = 1 := Subtype.ext eq
      subst x
      rw [show wrap (1 : Time).val = 0 from Subtype.ext Int.fract_one]
      exact fun h => hp (h.imp (sa y).mp (sb y).mp)
    · rw [show wrap x.val = x from Subtype.ext (Int.fract_eq_self.mpr ⟨x.property.1,lt⟩)]
      exact hp
  obtain ⟨k,shiftK,joinK⟩ := labels period noLoop
  obtain ⟨g,cg,eg,gA,gB⟩ := coloring ha hb sa sb dis
  let b (p : Sq) : ℝ := if 0 < g p then 1 else 0
  let cover : Option Bool → Set Sq
    | none => (A ∪ B)ᶜ
    | some false => {p | g p < 0}
    | some true => {p | 0 < g p}
  have opened (i) : IsOpen (cover i) := by
    rcases i with _|(_|_)
    · exact (ha.union hb).isOpen_compl
    · exact isOpen_lt cg continuous_const
    · exact isOpen_lt continuous_const cg
  have full : univ ⊆ ⋃ i, cover i := by
    intro p _
    apply mem_iUnion.mpr
    by_cases u : p ∈ A ∪ B
    · rcases u with u|u
      · exact ⟨some false,gA p u⟩
      · exact ⟨some true,gB p u⟩
    · exact ⟨none,u⟩
  obtain ⟨t,h0,mono,⟨N,endN⟩,fine⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self opened full
  have h1 := endN N le_rfl
  apply grid (fun i j => k (lift (t i,t j))) (fun i j => b (t i,t j)) N
  · intro i
    simp only [h0,b,if_neg (not_lt.mpr (gA _ (low (t i))).le)]
  · intro i
    simp only [h1,b,if_pos (gB _ (high (t i)))]
  · intro j
    simp only [h1,h0,b,eg]
  · intro j
    simp only [h1,h0]
    rw [show lift (1,t j) = shift 1 (lift (0,t j)) by simp [shift,lift],shiftK]
  · intro i j
    have hi := mono (Nat.le_succ i)
    have hj := mono (Nat.le_succ j)
    let C := Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))
    have ll : (t i,t j) ∈ C := ⟨left_mem_Icc.mpr hi,left_mem_Icc.mpr hj⟩
    have lr : (t (i+1),t j) ∈ C := ⟨right_mem_Icc.mpr hi,left_mem_Icc.mpr hj⟩
    have ul : (t i,t (j+1)) ∈ C := ⟨left_mem_Icc.mpr hi,right_mem_Icc.mpr hj⟩
    have ur : (t (i+1),t (j+1)) ∈ C := ⟨right_mem_Icc.mpr hi,right_mem_Icc.mpr hj⟩
    obtain ⟨w,sub⟩ := fine i j
    rcases w with _|(_|_)
    · left
      constructor
      · apply Eq.symm
        apply joinK
        apply rect hi le_rfl
        rintro p ⟨hx,hy⟩
        exact up p (sub ⟨hx,hy.1,hy.2.trans hj⟩)
      · apply Eq.symm
        apply joinK
        apply rect le_rfl hj
        rintro p ⟨hx,hy⟩
        exact up p (sub ⟨⟨hx.1,hx.2.trans hi⟩,hy⟩)
    · right
      have same (p) (h : p ∈ C) : b p = 0 :=
        if_neg (not_lt.mpr (show g p < 0 from sub h).le)
      simp only [same _ ll,same _ lr,same _ ul,same _ ur,and_self]
    · right
      have same (p) (h : p ∈ C) : b p = 1 := if_pos (sub h)
      simp only [same _ ll,same _ lr,same _ ul,same _ ur,and_self]

end
end Tame.Ray.Annulus
