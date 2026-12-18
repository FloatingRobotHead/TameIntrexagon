module

public import Tame.RayEnd
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UrysohnsLemma

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Periodic labels and colors over a box

The first coordinate is identified at its endpoints. The remaining face
has one distinguished interval and an extra family of interval coordinates.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

abbrev Face (ι : Type) := Time × (ι → Time)
abbrev Sq (ι : Type) := Time × Face ι
abbrev Strip (ι : Type) := ℝ × Face ι

variable {ι : Type}

def shift (n : ℤ) (p : Strip ι) : Strip ι := (p.1+n,p.2)

@[simp] theorem shift_zero (p : Strip ι) : shift 0 p = p := by simp [shift]

theorem shift_add (i j : ℤ) (p : Strip ι) : shift i (shift j p) = shift (j+i) p := by
  simp [shift,add_assoc]

variable {U : Set (Strip ι)}

/-- With no path joining a nontrivial translate, choose one representative
per orbit of components and reduce its integer translation number modulo 2. -/
theorem labels (period : ∀ (n : ℤ) (p : Strip ι), p ∈ U → shift n p ∈ U)
    (noLoop : ∀ (p : Strip ι) (n : ℤ), JoinedIn U p (shift n p) → n = 0) :
    ∃ k : Strip ι → ZMod 2, (∀ p, k (shift 1 p) = k p + 1) ∧
      ∀ p q, JoinedIn U p q → k p = k q := by
  classical
  let J (p q : Strip ι) := p = q ∨ JoinedIn U p q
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
    have c : Continuous (shift (ι := ι) n) := (continuous_fst.add continuous_const).prodMk continuous_snd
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
  let orbit (p : Strip ι) := {x | ∃ i, J (shift i x) p}
  have nonempty (p) : (orbit p).Nonempty := ⟨p,0,Or.inl (shift_zero p)⟩
  let pick (p) := Classical.choose (nonempty p)
  have same {p q} (h : orbit p = orbit q) : pick p = pick q := by
    let select (s : {s : Set (Strip ι) // s.Nonempty}) := Classical.choose s.property
    exact congrArg select (show (⟨orbit p,nonempty p⟩ : {s : Set (Strip ι) // s.Nonempty}) =
      ⟨orbit q,nonempty q⟩ from Subtype.ext h)
  have mem (p) : ∃ i, J (shift i (pick p)) p := Classical.choose_spec (nonempty p)
  choose k hk using mem
  refine ⟨fun p => (k p : ZMod 2),?_,?_⟩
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
    rw [unique a b, Int.cast_add, Int.cast_one]
  · intro p q h
    have e : pick p = pick q := by
      apply same
      ext x
      exact ⟨fun ⟨i,hi⟩ => ⟨i,tr hi (Or.inr h)⟩,fun ⟨i,hi⟩ => ⟨i,tr hi (Or.inr h.symm)⟩⟩
    have a := tr (hk p) (Or.inr h)
    rw [e] at a
    dsimp only
    rw [unique a (hk q)]

def Seam (A : Set (Sq ι)) : Prop := ∀ y, (0,y) ∈ A ↔ (1,y) ∈ A

set_option maxHeartbeats 600000 in
theorem coloring {A B : Set (Sq ι)}
    (ha : IsClosed A) (hb : IsClosed B) (sa : Seam A) (sb : Seam B)
    (dis : Disjoint A B) :
    ∃ g : Sq ι → ℝ, Continuous g ∧ (∀ y, g (0,y) = g (1,y)) ∧
      (∀ p ∈ A, g p < 0) ∧ (∀ p ∈ B, 0 < g p) := by
  obtain ⟨F,hA,hB,hF⟩ := exists_continuous_zero_one_of_isClosed ha hb dis
  let w (p : Sq ι) := (1-p.1.val)*F (1,p.2) + p.1.val*F (0,p.2)
  let g (p : Sq ι) := F p + w p - 1 + (2*F p - 1)*p.1.val*(1-p.1.val)
  have cx : Continuous (fun p : Sq ι => p.1.val) := continuous_fst.subtype_val
  have cw : Continuous w := ((continuous_const.sub cx).mul
    (F.continuous.comp (continuous_const.prodMk continuous_snd))).add
      (cx.mul (F.continuous.comp (continuous_const.prodMk continuous_snd)))
  have cg : Continuous g := ((F.continuous.add cw).sub continuous_const).add
    ((((continuous_const.mul F.continuous).sub continuous_const).mul cx).mul
      (continuous_const.sub cx))
  have eg (y : Face ι) : g (0,y) = g (1,y) := by simp [g,w]; ring
  have interior (x : Time) (h0 : x ≠ 0) (h1 : x ≠ 1) : 0 < x.val * (1-x.val) :=
    mul_pos (x.property.1.lt_of_ne (fun e => h0 (Subtype.ext e.symm)))
      (sub_pos.mpr (x.property.2.lt_of_ne (fun e => h1 (Subtype.ext e))))
  have bounds (x : Time) (y : Face ι) : 0 ≤ w (x,y) ∧ w (x,y) ≤ 1 := by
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

def lift (p : Sq ι) : Strip ι := (p.1.val,p.2)

/-- Lifting a point of the complement preserves avoidance, including at
the endpoint where the fractional part wraps back to zero. -/
theorem up {A B : Set (Sq ι)} (sa : Seam A) (sb : Seam B)
    (p : Sq ι) (hp : p ∉ A ∪ B) :
    lift p ∈ {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} := by
  rcases p with ⟨x,y⟩
  change (wrap x.val, y) ∉ A ∪ B
  rcases x.property.2.eq_or_lt with eq|lt
  · have e : x = 1 := Subtype.ext eq
    subst x
    rw [show wrap (1 : Time).val = 0 from Subtype.ext Int.fract_one]
    exact fun h => hp (h.imp (sa y).mp (sb y).mp)
  · rw [show wrap x.val = x from Subtype.ext (Int.fract_eq_self.mpr ⟨x.property.1,lt⟩)]
    exact hp

end
end Tame.Ray.Box
