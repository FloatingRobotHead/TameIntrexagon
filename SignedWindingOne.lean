module

public import Init

@[expose] public section

/-!
# Total winding one on the four-coordinate grid

Lean 4.28.0. No Mathlib imports are required.
The main finite theorem is Tame.Signed.Coloring.winding_one.
The interface to path joining is Tame.Signed.Coloring.Realization.joined_winding_one.
No knot-exterior or disk theorem is assumed or asserted in this file.
-/

/- GridDefs -/

namespace Tame.Signed
abbrev Pt := Nat × Nat × Nat × Nat
abbrev Dir := Pt → Pt
abbrev Field := Pt → Int
def X (p : Pt) : Pt := (p.1+1,p.2)
def Y (p : Pt) : Pt := (p.1,p.2.1+1,p.2.2)
def Z (p : Pt) : Pt := (p.1,p.2.1,p.2.2.1+1,p.2.2.2)
def W (p : Pt) : Pt := (p.1,p.2.1,p.2.2.1,p.2.2.2+1)
def Cell (p q : Pt) : Prop :=
  (p.1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) ∧ (p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 1) ∧
  (p.2.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ p.2.2.1 + 1) ∧
  (p.2.2.2 ≤ q.2.2.2 ∧ q.2.2.2 ≤ p.2.2.2 + 1)
def Flat (f : Field) (p : Pt) := ∀ q, Cell p q → f q = f p
def v1 (i : Dir) (a : Field) (p : Pt) := a (i p) - a p
def v2 (i j : Dir) (a b : Field) (p : Pt) :=
  v1 i (fun q => a q * v1 j b q) p - v1 j (fun q => a q * v1 i b q) p
def v3 (i j k : Dir) (a b c : Field) (p : Pt) :=
  v1 i (fun q => a q * v2 j k b c q) p - v1 j (fun q => a q * v2 i k b c q) p +
  v1 k (fun q => a q * v2 i j b c q) p
def v4 (i j k l : Dir) (a b c e : Field) (p : Pt) :=
  v1 i (fun q => a q * v3 j k l b c e q) p - v1 j (fun q => a q * v3 i k l b c e q) p +
  v1 k (fun q => a q * v3 i j l b c e q) p - v1 l (fun q => a q * v3 i j k b c e q) p
def sumN : Nat → (Nat → Int) → Int
  | 0,_ => 0
  | n+1,f => sumN n f + f n
def sum4 (n : Nat) (f : Field) := sumN n fun x => sumN n fun y => sumN n fun z => sumN n fun w => f (x,y,z,w)
def sum3 (n : Nat) (f : Field) (x : Nat) := sumN n fun y => sumN n fun z => sumN n fun w => f (x,y,z,w)
def sum2 (n : Nat) (f : Field) (x y : Nat) := sumN n fun z => sumN n fun w => f (x,y,z,w)
def sum1 (n : Nat) (f : Field) (x y z : Nat) := sumN n fun w => f (x,y,z,w)
def Walls (n : Nat) (b c e : Field) : Prop :=
  (∀ x z w, b (x,0,z,w) = 0 ∧ b (x,n,z,w) = 1) ∧
  (∀ x y w, c (x,y,0,w) = 0 ∧ c (x,y,n,w) = 1) ∧
  (∀ x y z, e (x,y,z,0) = 0 ∧ e (x,y,z,n) = 1)
def Seam (n : Nat) (d : Int) (a b c e : Field) : Prop :=
  ∀ y z w, a (n,y,z,w) % d = (a (0,y,z,w)+1) % d ∧
    b (n,y,z,w) = b (0,y,z,w) ∧ c (n,y,z,w) = c (0,y,z,w) ∧ e (n,y,z,w) = e (0,y,z,w)
end Tame.Signed

/- WindingSum -/

/-!
# From modular strip labels to a finite family of total winding one

This file uses Lean core alone. The geometric input left to prove is that
the separated strip admits no path-constant labeling with unit jump modulo
d, for each d ≥ 2. The labels need only be locally constant on the free
part. The theorem applies to the equivalence relation "equal or joined in
the free part", so points outside it cause no difficulty.
-/
namespace Tame.Winding
variable {W : Int → Prop}

/-- Finite sums of allowed integer windings, with repetitions. -/
def Total (W : Int → Prop) (n : Int) : Prop :=
  ∃ l : List Int, (∀ i ∈ l, W i) ∧ l.sum = n

theorem zero : Total W 0 := ⟨[],by simp, rfl⟩

theorem single {a : Int} (h : W a) : Total W a := by
  refine ⟨[a], ?_, by simp⟩
  intro i hi
  have : i = a := by simpa using hi
  exact this.symm ▸ h

theorem append {a b : Int} (ha : Total W a) (hb : Total W b) : Total W (a+b) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  refine ⟨l ++ r, ?_, ?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (hl i) (hr i)
  · clear hl
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem reverse (sym : ∀ n, W n → W (-n)) {a : Int} (ha : Total W a) : Total W (-a) := by
  obtain ⟨l,hl,rfl⟩ := ha
  induction l with
  | nil => simpa using (zero (W := W))
  | cons x l ih =>
    have u := single (sym x (hl x (by simp)))
    have v := ih (fun i hi => hl i (List.mem_cons_of_mem x hi))
    rw [List.sum_cons, show -(x+l.sum) = -x + -l.sum by omega]
    exact append u v

theorem repeatNat {a : Int} (h : Total W a) (n : Nat) : Total W (a * n) := by
  induction n with
  | zero => simpa using (zero (W := W))
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact append ih h

theorem repeatInt (sym : ∀ n, W n → W (-n)) {a : Int} (h : Total W a)
    (n : Int) : Total W (a * n) := by
  cases n with
  | ofNat n => exact repeatNat h n
  | negSucc n =>
    rw [Int.negSucc_eq,Int.mul_neg]
    exact reverse sym (repeatNat h (n+1))

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m : Nat, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := sm
      exact ih k lt hk
    exact ⟨n,h,fun k hk => Nat.le_of_not_lt (fun lt => sm ⟨k,lt,hk⟩)⟩

/-- If no finite family has total winding one, some single modulus
annihilates every allowed winding. The all-zero case uses modulus two. -/
theorem common_divisor (sym : ∀ n, W n → W (-n)) (no : ¬ Total W 1) :
    ∃ d : Int, 2 ≤ d ∧ ∀ n, W n → d ∣ n := by
  by_cases pos : ∃ a, 0 < a ∧ Total W a
  · obtain ⟨a,ap,ha⟩ := pos
    let P (k : Nat) := 0 < k ∧ Total W (k : Int)
    obtain ⟨m,⟨mp,hm⟩,min⟩ := least P a.toNat
      ⟨by omega, by rw [Int.toNat_of_nonneg (by omega)]; exact ha⟩
    have ne : (m : Int) ≠ 1 := fun e => no (e ▸ hm)
    refine ⟨m,by omega,?_⟩
    intro n hn
    have hp : 0 < (m : Int) := by omega
    have hr : Total W (n % m) := by
      rw [Int.emod_def, Int.sub_eq_add_neg]
      exact append (single hn) (reverse sym (repeatInt sym hm _))
    have lo := Int.emod_nonneg n (Int.ne_of_gt hp)
    have hi := Int.emod_lt_of_pos n hp
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Classical.byContradiction
    intro h
    have hmin := min (n % (m : Int)).toNat
      ⟨by omega,by rw [Int.toNat_of_nonneg lo]; exact hr⟩
    omega
  refine ⟨2,by decide,?_⟩
  intro n hn
  have x : ¬ 0 < n := fun h => pos ⟨n,h,single hn⟩
  have y : ¬ 0 < -n := fun h => pos ⟨-n,h,single (sym n hn)⟩
  exact ⟨0,by omega⟩

theorem total_one_iff (sym : ∀ n, W n → W (-n)) :
    Total W 1 ↔ ∀ d : Int, 2 ≤ d → ∃ n, W n ∧ ¬ d ∣ n := by
  constructor
  · rintro ⟨l,hl,one⟩ d hd
    apply Classical.byContradiction
    intro no
    have div : d ∣ l.sum := by
      clear one
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons x l ih =>
        have dx : d ∣ x := Classical.byContradiction (fun h => no ⟨x,hl x (by simp),h⟩)
        exact Int.dvd_add dx (ih (fun i hi => hl i (List.mem_cons_of_mem x hi)))
    rw [one] at div
    have := Int.eq_one_of_dvd_one (by omega) div
    omega
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨d,hd,all⟩ := common_divisor sym no
    obtain ⟨n,hn,ne⟩ := h d hd
    exact ne (all n hn)

end Tame.Winding

namespace Tame.Winding

/-- The lifted strip with integer translations and the relation
"equal or joined by an unmarked path". -/
structure Strip (X : Type _) where
  shift : Int → X → X
  id : ∀ p, shift 0 p = p
  add : ∀ i j p, shift i (shift j p) = shift (j+i) p
  J : X → X → Prop
  refl : ∀ x, J x x
  symm : ∀ {x y}, J x y → J y x
  trans : ∀ {x y z}, J x y → J y z → J x z
  move : ∀ i {x y}, J x y → J (shift i x) (shift i y)

namespace Strip
variable {X : Type _} (S : Strip X)

/-- Ignore zero shifts so equality alone cannot produce a witness. -/
def wind (n : Int) : Prop := n ≠ 0 ∧ ∃ x, S.J x (S.shift n x)

theorem negative (n : Int) (h : S.wind n) : S.wind (-n) := by
  obtain ⟨ne,x,hx⟩ := h
  have g := S.move (-n) (S.symm hx)
  rw [S.add,Int.add_right_neg,S.id] at g
  exact ⟨by omega,x,g⟩

/-- A residue label is constant along free paths and increases by one
across the seam. Integer representatives may be chosen arbitrarily. -/
def HasLabels (d : Int) : Prop :=
  ∃ k : X → Int, (∀ x, k (S.shift 1 x) % d = (k x + 1) % d) ∧
    ∀ x y, S.J x y → k x % d = k y % d

theorem labels_of_divisor {d : Int} (div : ∀ n, S.wind n → d ∣ n) : S.HasLabels d := by
  have unique {p q i j} (u : S.J (S.shift i p) q) (v : S.J (S.shift j p) q) :
      i % d = j % d := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    by_cases e : i - j = 0
    · rw [e,Int.zero_emod]
    apply Int.dvd_iff_emod_eq_zero.mp
    apply div
    refine ⟨e,S.shift j p,?_⟩
    rw [S.add,show j+(i-j) = i by omega]
    exact S.trans v (S.symm u)
  let orbit (p : X) := fun x => ∃ i, S.J (S.shift i x) p
  have exists_rep (p) : ∃ x, orbit p x := ⟨p,0,by rw [S.id]; exact S.refl p⟩
  let rep (p) := Classical.choose (exists_rep p)
  have same {p q} (e : orbit p = orbit q) : rep p = rep q := by
    let select (a : {f : X → Prop // ∃ x, f x}) := Classical.choose a.property
    exact congrArg select (show (⟨orbit p,exists_rep p⟩ : {f : X → Prop // ∃ x, f x}) =
      ⟨orbit q,exists_rep q⟩ from Subtype.ext e)
  have reach (p) : ∃ i, S.J (S.shift i (rep p)) p := Classical.choose_spec (exists_rep p)
  let k (p) := Classical.choose (reach p)
  have hk (p) : S.J (S.shift (k p) (rep p)) p := Classical.choose_spec (reach p)
  refine ⟨k,?_,?_⟩
  · intro p
    have eq : rep (S.shift 1 p) = rep p := by
      apply same
      funext x
      apply propext
      constructor
      · rintro ⟨i,hi⟩
        have g := S.move (-1) hi
        rw [S.add,S.add,show (1 : Int)+ -1 = 0 by decide,S.id] at g
        exact ⟨_,g⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,by rw [← S.add]; exact S.move 1 hi⟩
    have u := hk (S.shift 1 p)
    rw [eq] at u
    have v := S.move 1 (hk p)
    rw [S.add] at v
    exact unique u v
  · intro p q hpq
    have eq : rep p = rep q := by
      apply same
      funext x
      apply propext
      exact ⟨fun ⟨i,hi⟩ => ⟨i,S.trans hi hpq⟩,fun ⟨i,hi⟩ => ⟨i,S.trans hi (S.symm hpq)⟩⟩
    have u := S.trans (hk p) hpq
    rw [eq] at u
    exact unique u (hk q)

/-- A single obstruction at modulus two gives odd winding. -/
theorem odd_of_no_labels (grid : ¬ S.HasLabels 2) :
    ∃ n, S.wind n ∧ n % 2 ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply grid
  apply S.labels_of_divisor
  intro n hn
  exact Int.dvd_iff_emod_eq_zero.mpr (Classical.byContradiction (fun h => no ⟨n,hn,h⟩))

/-- This is the modular reduction of the signed-sum problem. -/
theorem total_one (grid : ∀ d : Int, 2 ≤ d → ¬ S.HasLabels d) : Total S.wind 1 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,hd,div⟩ := common_divisor S.negative no
  exact grid d hd (S.labels_of_divisor div)

end Strip
end Tame.Winding

namespace Tame.Winding.Strip
variable {X : Type _} (S : Strip X)

/-- Extract actual base points for the signed family. The relation J must
be equality or joining in the unmarked set. Freeness rules out equality. -/
theorem witnesses (grid : ∀ d : Int, 2 ≤ d → ¬ S.HasLabels d) :
    ∃ l : List (X × Int), (∀ z ∈ l, z.2 ≠ 0 ∧ S.J z.1 (S.shift z.2 z.1)) ∧
      (l.map Prod.snd).sum = 1 := by
  have lift (l : List Int) (h : ∀ n ∈ l, S.wind n) :
      ∃ r : List (X × Int), (∀ z ∈ r, z.2 ≠ 0 ∧ S.J z.1 (S.shift z.2 z.1)) ∧
      r.map Prod.snd = l := by
    induction l with
    | nil => exact ⟨[],by simp,rfl⟩
    | cons n l ih =>
      obtain ⟨hn,x,hx⟩ := h n (by simp)
      obtain ⟨r,hr,eq⟩ := ih (fun m hm => h m (List.mem_cons_of_mem n hm))
      refine ⟨(x,n)::r,?_,by rw [List.map_cons,eq]⟩
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z
        exact ⟨hn,hx⟩
      exact hr _ e
  obtain ⟨l,hl,one⟩ := S.total_one grid
  obtain ⟨r,hr,eq⟩ := lift l hl
  exact ⟨r,hr,by rw [eq,one]⟩

/-- Windings three and minus two suffice. -/
theorem three_minus_two (h3 : S.wind 3) (h2 : S.wind (-2)) : Total S.wind 1 :=
  append (a := 3) (b := -2) (single h3) (single h2)

end Tame.Winding.Strip

/- GridLocal -/

namespace Tame.Signed

private theorem flat_head4 (a b c e : Field) (p : Pt) (h : Flat a p) :
    v4 X Y Z W a b c e p = 0 := by
  have Hx := h (X p) (by simp [Cell,X])
  have Hy := h (Y p) (by simp [Cell,Y])
  have Hz := h (Z p) (by simp [Cell,Z])
  have Hw := h (W p) (by simp [Cell,W])
  simp only [v4, v3, v1, Hx, Hy, Hz, Hw, Int.mul_add, Int.mul_sub]
  simp only [X,Y,Z,W]
  omega

private theorem flat_head3 (a : Field) (p : Pt) (h : Flat a p)
    (i j k : Dir) (b c : Field) (q : Pt)
    (ci : Cell p (i q)) (cj : Cell p (j q)) (ck : Cell p (k q)) (cq : Cell p q)
    (ij : j (i q) = i (j q)) (ik : k (i q) = i (k q)) (jk : k (j q) = j (k q)) :
    v3 i j k a b c q = 0 := by
  simp only [v3,v2,v1, h _ ci, h _ cj, h _ ck, h _ cq, ij, ik, jk, Int.mul_sub]
  omega

private theorem flat_second4 (a b c e : Field) (p : Pt) (h : Flat b p) :
    v4 X Y Z W a b c e p = 0 := by
  simp (disch := first | rfl | simp [Cell,X,Y,Z,W]) only
    [v4,v1, flat_head3 b p h, Int.mul_zero, Int.sub_self, Int.zero_add]

private theorem flat_head2 (a : Field) (p : Pt) (h : Flat a p)
    (i j : Dir) (b : Field) (q : Pt)
    (ci : Cell p (i q)) (cj : Cell p (j q)) (cq : Cell p q)
    (ij : j (i q) = i (j q)) :
    v2 i j a b q = 0 := by
  simp only [v2,v1, h _ ci, h _ cj, h _ cq, ij, Int.mul_sub]
  omega

set_option maxHeartbeats 800000 in
private theorem flat_third4 (a b c e : Field) (p : Pt) (h : Flat c p) :
    v4 X Y Z W a b c e p = 0 := by
  simp (disch := first | rfl | simp [Cell,X,Y,Z,W]) only
    [v4,v3,v1, flat_head2 c p h, Int.mul_zero, Int.sub_self, Int.zero_add]

private theorem flat_tail2 (b : Field) (p : Pt) (h : Flat b p)
    (i j : Dir) (a : Field) (q : Pt)
    (ci : Cell p (i q)) (cj : Cell p (j q)) (cq : Cell p q)
    (cij : Cell p (j (i q))) (cji : Cell p (i (j q))) :
    v2 i j a b q = 0 := by
  simp only [v2,v1,h _ ci,h _ cj,h _ cq,h _ cij,h _ cji,Int.sub_self,Int.mul_zero]

set_option maxHeartbeats 800000 in
private theorem flat_fourth4 (a b c e : Field) (p : Pt) (h : Flat e p) :
    v4 X Y Z W a b c e p = 0 := by
  simp (disch := simp [Cell,X,Y,Z,W]) only
    [v4,v3,v1, flat_tail2 e p h, Int.mul_zero, Int.sub_self, Int.zero_add]

/-- If any one of the four fields is constant on the corners of a cell,
the signed volume of that cell vanishes over the integers. -/
theorem local_zero (a b c e : Pt → Int) (p : Pt)
    (h : Flat a p ∨ Flat b p ∨ Flat c p ∨ Flat e p) :
    v4 X Y Z W a b c e p = 0 := by
  rcases h with ha | hb | hc | he
  · exact flat_head4 a b c e p ha
  · exact flat_second4 a b c e p hb
  · exact flat_third4 a b c e p hc
  · exact flat_fourth4 a b c e p he

end Tame.Signed

/- GridWalls -/

namespace Tame.Signed

theorem wallY4 (n : Nat) (b c e : Field) (walls : Walls n b c e) :
    ∀ x z w, v3 X Z W b c e (x,n,z,w) = 0 ∧ v3 X Z W b c e (x,0,z,w) = 0 := by
  intro x z w
  have high (i j k) := (walls.1 i j k).2
  have low (i j k) := (walls.1 i j k).1
  constructor <;> simp only [v3,v2,v1,X,Z,W,high,low,Int.one_mul,Int.zero_mul] <;> omega

private theorem zface (c e : Field) (z : Nat) (a : Int)
    (flat : ∀ x y w, c (x,y,z,w) = a) (x y w : Nat) :
    v3 X Y W b c e (x,y,z,w) = 0 := by
  have xy (i j k) : v2 X Y c e (i,j,z,k) = 0 := by
    simp only [v2,v1,X,Y,flat,Int.mul_sub]
    omega
  have xw (i j k) : v2 X W c e (i,j,z,k) = 0 := by
    simp only [v2,v1,X,W,flat,Int.mul_sub]
    omega
  have yw (i j k) : v2 Y W c e (i,j,z,k) = 0 := by
    simp only [v2,v1,Y,W,flat,Int.mul_sub]
    omega
  simp only [v3,v1,X,Y,W,xy,xw,yw,Int.mul_zero,Int.sub_self,Int.zero_add]

theorem wallZ4 (n : Nat) (b c e : Field) (walls : Walls n b c e) :
    ∀ x y w, v3 X Y W b c e (x,y,n,w) = 0 ∧ v3 X Y W b c e (x,y,0,w) = 0 := by
  intro x y w
  exact ⟨zface c e n 1 (fun i j k => (walls.2.1 i j k).2) x y w,
    zface c e 0 0 (fun i j k => (walls.2.1 i j k).1) x y w⟩

theorem wallW4 (n : Nat) (b c e : Field) (walls : Walls n b c e) :
    ∀ x y z, v3 X Y Z b c e (x,y,z,n) = 0 ∧ v3 X Y Z b c e (x,y,z,0) = 0 := by
  intro x y z
  have high (i j k) := (walls.2.2 i j k).2
  have low (i j k) := (walls.2.2 i j k).1
  constructor <;> simp only [v3,v2,v1,X,Y,Z,high,low,Int.sub_self,Int.mul_zero,Int.zero_add]

theorem wallZ3 (n : Nat) (b c e : Field) (walls : Walls n b c e) :
    ∀ x y w, v2 Y W c e (x,y,n,w) = 0 ∧ v2 Y W c e (x,y,0,w) = 0 := by
  intro x y w
  have high (i j k) := (walls.2.1 i j k).2
  have low (i j k) := (walls.2.1 i j k).1
  constructor <;> simp only [v2,v1,Y,W,high,low,Int.one_mul,Int.zero_mul] <;> omega

theorem wallW3 (n : Nat) (b c e : Field) (walls : Walls n b c e) :
    ∀ x y z, v2 Y Z c e (x,y,z,n) = 0 ∧ v2 Y Z c e (x,y,z,0) = 0 := by
  intro x y z
  have high (i j k) := (walls.2.2 i j k).2
  have low (i j k) := (walls.2.2 i j k).1
  constructor <;> simp only [v2,v1,Y,Z,high,low,Int.sub_self,Int.mul_zero]

end Tame.Signed

/- GridStokes -/

/-!
# Signed summation along the four coordinate directions

The inner boundary terms cancel whenever the two corresponding faces
agree. No reduction modulo a number is needed for these identities.
-/
namespace Tame.Signed

private theorem total_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih]; omega

private theorem telescope (n : Nat) (f : Nat → Int) :
    sumN n (fun i => f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih]; omega

private theorem total_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem stokes1 (n : Nat) (i : Field) (x y z : Nat) :
    sum1 n (v1 W i) x y z = i (x,y,z,n) - i (x,y,z,0) :=
  telescope n (fun w => i (x,y,z,w))

theorem stokes2 (n : Nat) (h i : Field) (x y : Nat)
    (iw : ∀ x y z, i (x,y,z,n) = i (x,y,z,0)) :
    sum2 n (fun p => v1 Z h p - v1 W i p) x y =
      sum1 n (fun q => h (x,y,n,q.2.2.2) - h (x,y,0,q.2.2.2)) x y 0 := by
  have inner (z : Nat) :
      sum1 n (fun p => v1 Z h p - v1 W i p) x y z =
      sum1 n h x y (z+1) - sum1 n h x y z := by
    change sumN n (fun w => v1 Z h (x,y,z,w) - v1 W i (x,y,z,w)) = _
    rw [total_sub, show sumN n (fun w => v1 W i (x,y,z,w)) = _ from stokes1 n i x y z,
      iw, Int.sub_self, Int.sub_zero]
    exact total_sub n (fun w => h (x,y,z+1,w)) (fun w => h (x,y,z,w))
  change sumN n (fun z => sum1 n (fun p => v1 Z h p - v1 W i p) x y z) = _
  simp only [inner]
  rw [telescope n (fun z => sum1 n h x y z)]
  exact (total_sub n (fun w => h (x,y,n,w)) (fun w => h (x,y,0,w))).symm

theorem stokes3 (n : Nat) (g h i : Field) (x : Nat)
    (hz : ∀ x y w, h (x,y,n,w) = h (x,y,0,w))
    (iw : ∀ x y z, i (x,y,z,n) = i (x,y,z,0)) :
    sum3 n (fun p => v1 Y g p - v1 Z h p + v1 W i p) x =
      sum2 n (fun q => g (x,n,q.2.2) - g (x,0,q.2.2)) x 0 := by
  have inner (y : Nat) :
      sum2 n (fun p => v1 Y g p - v1 Z h p + v1 W i p) x y =
      sum2 n g x (y+1) - sum2 n g x y := by
    have tail := stokes2 n h i x y iw
    simp only [hz, Int.sub_self, sum1, total_zero] at tail
    have eq (p : Pt) : v1 Y g p - v1 Z h p + v1 W i p =
        v1 Y g p - (v1 Z h p - v1 W i p) := by omega
    simp only [eq, sum2, total_sub] at tail ⊢
    rw [tail, Int.sub_zero]
    simp only [v1, Y, total_sub]
  change sumN n (fun y => sum2 n (fun p => v1 Y g p - v1 Z h p + v1 W i p) x y) = _
  simp only [inner]
  rw [telescope n (fun y => sum2 n g x y)]
  simp only [sum2, total_sub]

theorem stokes4 (n : Nat) (f g h i : Field)
    (gy : ∀ x z w, g (x,n,z,w) = g (x,0,z,w))
    (hz : ∀ x y w, h (x,y,n,w) = h (x,y,0,w))
    (iw : ∀ x y z, i (x,y,z,n) = i (x,y,z,0)) :
    sum4 n (fun p => v1 X f p - v1 Y g p + v1 Z h p - v1 W i p) =
      sum3 n (fun q => f (n,q.2) - f (0,q.2)) 0 := by
  have inner (x : Nat) :
      sum3 n (fun p => v1 X f p - v1 Y g p + v1 Z h p - v1 W i p) x =
      sum3 n f (x+1) - sum3 n f x := by
    have tail := stokes3 n g h i x hz iw
    simp only [gy, Int.sub_self, sum2, total_zero] at tail
    have eq (p : Pt) : v1 X f p - v1 Y g p + v1 Z h p - v1 W i p =
        v1 X f p - (v1 Y g p - v1 Z h p + v1 W i p) := by omega
    simp only [eq, sum3, total_sub] at tail ⊢
    rw [tail, Int.sub_zero]
    simp only [v1, X, total_sub]
  change sumN n (fun x => sum3 n (fun p => v1 X f p - v1 Y g p + v1 Z h p - v1 W i p) x) = _
  simp only [inner]
  rw [telescope n (fun x => sum3 n f x)]
  simp only [sum3, total_sub]

end Tame.Signed

/- GridSeam -/

namespace Tame.Signed

private theorem sumN_emod_congr (n : Nat) (d : Int) {f g : Nat → Int}
    (eq : ∀ i, f i % d = g i % d) : sumN n f % d = sumN n g % d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, Int.add_emod, ih, eq n, ← Int.add_emod]

private theorem v3_seam (n : Nat) (b c e : Field)
    (hb : ∀ y z w, b (n,y,z,w) = b (0,y,z,w))
    (hc : ∀ y z w, c (n,y,z,w) = c (0,y,z,w))
    (he : ∀ y z w, e (n,y,z,w) = e (0,y,z,w)) (y z w : Nat) :
    v3 Y Z W b c e (n,y,z,w) = v3 Y Z W b c e (0,y,z,w) := by
  simp only [v3, v2, v1, Y, Z, W, hb, hc, he]

private theorem seam_term (d a a' t : Int) (h : a' % d = (a+1) % d) :
    (a' * t - a * t) % d = t % d := by
  rw [Int.sub_emod, Int.mul_emod, h, ← Int.mul_emod, ← Int.sub_emod,
    Int.add_mul, Int.one_mul, Int.add_comm (a * t), Int.add_sub_cancel]

theorem seam4 (n : Nat) (d : Int) (a b c e : Field) (seam : Seam n d a b c e) :
    sum3 n (fun q => a (n,q.2) * v3 Y Z W b c e (n,q.2) -
      a (0,q.2) * v3 Y Z W b c e (0,q.2)) 0 % d = sum3 n (v3 Y Z W b c e) 0 % d := by
  unfold sum3
  apply sumN_emod_congr
  intro y
  apply sumN_emod_congr
  intro z
  apply sumN_emod_congr
  intro w
  dsimp only
  rw [v3_seam n b c e (fun i j k => (seam i j k).2.1)
    (fun i j k => (seam i j k).2.2.1) (fun i j k => (seam i j k).2.2.2)]
  exact seam_term _ _ _ _ (seam y z w).1

end Tame.Signed

/- GridWinding -/

/-!
# Total winding one for a four-coordinate strip grid

Coordinates in order are the seam, the height, and the two auxiliary
equations. The three wall colors take values 0 and 1 at their corresponding
opposite faces. They agree across the seam. We allow arbitrary integers
away from those faces. Data on a finite grid can be extended to natural
indices by clamping each coordinate to n.
-/
namespace Tame.Signed

def InteriorCell (n : Nat) (p : Pt) :=
  p.1 < n ∧ p.2.1 < n ∧ p.2.2.1 < n ∧ p.2.2.2 < n

private theorem sum_zero (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,ih (fun i hi => h i (by omega)),h n (by omega),Int.add_zero]

theorem degree2 (n : Nat) (b c e : Field) (h : Walls n b c e) (x y : Nat) :
    sum2 n (v2 Z W c e) x y = 1 := by
  have edge (x y z : Nat) :
      c (x,y,z,n) * v1 Z e (x,y,z,n) = c (x,y,z,0) * v1 Z e (x,y,z,0) := by
    have lo (x y z) := (h.2.2 x y z).1
    have hi (x y z) := (h.2.2 x y z).2
    simp only [v1,Z,lo,hi,Int.sub_self,Int.mul_zero]
  refine (stokes2 n (fun q => c q * v1 W e q) (fun q => c q * v1 Z e q) x y edge).trans ?_
  have lo (x y w) := (h.2.1 x y w).1
  have hi (x y w) := (h.2.1 x y w).2
  simp only [hi,lo,Int.zero_mul,Int.one_mul,Int.sub_zero]
  exact (stokes1 n e x y n).trans (by rw [(h.2.2 x y n).2,(h.2.2 x y n).1,Int.sub_zero])

theorem degree3 (n : Nat) (b c e : Field) (h : Walls n b c e) (x : Nat) :
    sum3 n (v3 Y Z W b c e) x = 1 := by
  refine (stokes3 n (fun q => b q * v2 Z W c e q) (fun q => b q * v2 Y W c e q)
    (fun q => b q * v2 Y Z c e q) x ?_ ?_).trans ?_
  · intro i j l
    obtain ⟨hi,lo⟩ := wallZ3 n b c e h i j l
    simp only [hi,lo,Int.mul_zero]
  · intro i j k
    obtain ⟨hi,lo⟩ := wallW3 n b c e h i j k
    simp only [hi,lo,Int.mul_zero]
  · have lo (x z w) := (h.1 x z w).1
    have hi (x z w) := (h.1 x z w).2
    simp only [hi,lo,Int.zero_mul,Int.one_mul,Int.sub_zero]
    exact degree2 n b c e h x n

/-- Integral signed degree at the seam reduced modulo an arbitrary modulus. -/
theorem degree4 (n : Nat) (d : Int) (a b c e : Field) (h : Walls n b c e)
    (jump : Seam n d a b c e) : sum4 n (v4 X Y Z W a b c e) % d = 1 % d := by
  have eq : sum4 n (v4 X Y Z W a b c e) =
      sum3 n (fun q => a (n,q.2) * v3 Y Z W b c e (n,q.2) -
        a (0,q.2) * v3 Y Z W b c e (0,q.2)) 0 := by
    refine stokes4 n (fun q => a q * v3 Y Z W b c e q) (fun q => a q * v3 X Z W b c e q)
      (fun q => a q * v3 X Y W b c e q) (fun q => a q * v3 X Y Z b c e q) ?_ ?_ ?_
    · intro i k l
      obtain ⟨hi,lo⟩ := wallY4 n b c e h i k l
      simp only [hi,lo,Int.mul_zero]
    · intro i j l
      obtain ⟨hi,lo⟩ := wallZ4 n b c e h i j l
      simp only [hi,lo,Int.mul_zero]
    · intro i j k
      obtain ⟨hi,lo⟩ := wallW4 n b c e h i j k
      simp only [hi,lo,Int.mul_zero]
  rw [eq,seam4 n d a b c e jump,degree3 n b c e h]

theorem grid_contradiction (n : Nat) (d : Int) (hd : 2 ≤ d) (a b c e : Field)
    (h : Walls n b c e) (jump : Seam n d a b c e)
    (loc : ∀ p, InteriorCell n p → Flat a p ∨ Flat b p ∨ Flat c p ∨ Flat e p) : False := by
  have van : sum4 n (v4 X Y Z W a b c e) = 0 := by
    apply sum_zero
    intro x hx
    apply sum_zero
    intro y hy
    apply sum_zero
    intro z hz
    apply sum_zero
    intro w hw
    exact local_zero a b c e _ (loc (x,y,z,w) ⟨hx,hy,hz,hw⟩)
  have eq := degree4 n d a b c e h jump
  rw [van,Int.zero_emod,Int.emod_eq_of_lt (by decide) (by omega)] at eq
  contradiction

/-- Finite data needed from the mesh of a separated strip. In each cell,
either the lifted vertices are joined to the base vertex or some other
color is constant. -/
structure Mesh {A : Type _} (S : Winding.Strip A) where
  n : Nat
  point : Pt → A
  b : Field
  c : Field
  e : Field
  walls : Walls n b c e
  periodic : ∀ y z w, point (n,y,z,w) = S.shift 1 (point (0,y,z,w)) ∧
    b (n,y,z,w) = b (0,y,z,w) ∧ c (n,y,z,w) = c (0,y,z,w) ∧ e (n,y,z,w) = e (0,y,z,w)
  localCell : ∀ p, InteriorCell n p → (∀ q, Cell p q → S.J (point q) (point p)) ∨
    Flat b p ∨ Flat c p ∨ Flat e p

namespace Mesh
variable {A : Type _} {S : Winding.Strip A}

/-- Unlike a parity calculation, this excludes every nontrivial modulus. -/
theorem no_labels (M : Mesh S) (d : Int) (hd : 2 ≤ d) : ¬ S.HasLabels d := by
  rintro ⟨k,jump,joined⟩
  let a (p : Pt) := k (M.point p) % d
  apply grid_contradiction M.n d hd a M.b M.c M.e M.walls
  · intro y z w
    obtain ⟨eq,rest⟩ := M.periodic y z w
    refine ⟨?_,rest⟩
    unfold a
    rw [eq,Int.emod_emod,jump,Int.emod_add_emod]
  intro p hp
  exact (M.localCell p hp).imp_left (fun h q hq => joined _ _ (h q hq))

/-- Produce a finite list of base points and nonzero translations whose
signed sum is exactly one. For a free shift action on a lifted strip and
J equal to equality or path joining, every entry gives an actual path. -/
theorem total_winding_one (M : Mesh S) :
    ∃ l : List (A × Int), (∀ z ∈ l, z.2 ≠ 0 ∧ S.J z.1 (S.shift z.2 z.1)) ∧
      (l.map Prod.snd).sum = 1 :=
  S.witnesses M.no_labels

end Mesh
end Tame.Signed

/- SignedWalks -/

/-!
# Signed walks on a colored grid

Only cells on which all three colors vary can be used. A walk may cross
the seam in either direction. On the lift this changes the sheet by one
or minus one. The final statement has no assumed path relation and no
assumed winding, grid degree or topology. It constructs the walks.
-/
namespace Tame.Signed

/-- Three wall fields periodic in the first coordinate. -/
structure Coloring where
  n : Nat
  b : Field
  c : Field
  e : Field
  walls : Walls n b c e
  periodic : ∀ y z w, b (n,y,z,w) = b (0,y,z,w) ∧
    c (n,y,z,w) = c (0,y,z,w) ∧ e (n,y,z,w) = e (0,y,z,w)

namespace Coloring
variable (C : Coloring)

def active (p : Pt) := InteriorCell C.n p ∧ ¬ (Flat C.b p ∨ Flat C.c p ∨ Flat C.e p)

abbrev Node := Pt × Int

/-- A finite walk is generated by edges in active cells and seam crossings.
Take the symmetric and transitive closure, allowing a stationary walk. -/
inductive Walk : Node → Node → Prop
  | stay (x) : Walk x x
  | cell (p q : Pt) (k : Int) (live : C.active p) (mem : Cell p q) :
      Walk (p,k) (q,k)
  | seam (y z w : Nat) (k : Int) (inBox : y ≤ C.n ∧ z ≤ C.n ∧ w ≤ C.n) :
      Walk ((C.n,y,z,w),k) ((0,y,z,w),k+1)
  | back {x y} : Walk x y → Walk y x
  | join {x y z} : Walk x y → Walk y z → Walk x z

def move (i : Int) (x : Node) : Node := (x.1,x.2+i)

theorem translate (i : Int) {x y : Node} (w : C.Walk x y) :
    C.Walk (move i x) (move i y) := by
  induction w with
  | stay x => exact .stay _
  | cell p q k live mem => exact .cell p q (k+i) live mem
  | seam y z w k inside =>
    simp only [move, show k+1+i = k+i+1 by omega]
    exact .seam y z w (k+i) inside
  | back _ ih => exact .back ih
  | join _ _ u v => exact .join u v

def strip : Winding.Strip Node where
  shift := move
  id p := by simp [move]
  add i j p := by simp [move,Int.add_assoc]
  J := C.Walk
  refl := Walk.stay
  symm := Walk.back
  trans := Walk.join
  move := C.translate

/-- A vertex on the upper face uses the next sheet of the lower face. -/
def lift (p : Pt) : Node :=
  if p.1 = C.n then ((0,p.2),1) else (p,0)

def inBox (p : Pt) : Prop :=
  p.1 ≤ C.n ∧ p.2.1 ≤ C.n ∧ p.2.2.1 ≤ C.n ∧ p.2.2.2 ≤ C.n

theorem lift_walk (p : Pt) (b : C.inBox p) : C.Walk (p,0) (C.lift p) := by
  unfold lift
  split
  next eq =>
    obtain ⟨x,y,z,w⟩ := p
    change x = C.n at eq
    subst x
    exact .seam y z w 0 b.2
  next => exact .stay _

theorem pos : C.n ≠ 0 := by
  intro eq
  obtain ⟨h,g⟩ := C.walls.1 0 0 0
  rw [eq,h] at g
  contradiction

def mesh : Mesh C.strip where
  n := C.n
  point := C.lift
  b := C.b
  c := C.c
  e := C.e
  walls := C.walls
  periodic y z w := by
    refine ⟨?_,C.periodic y z w⟩
    have ne : 0 ≠ C.n := Ne.symm C.pos
    simp [lift,ne,strip,move]
  localCell p hp := by
    by_cases h : Flat C.b p ∨ Flat C.c p ∨ Flat C.e p
    · exact Or.inr h
    left
    intro q hq
    have bp : C.inBox p := by unfold inBox; unfold InteriorCell at hp; omega
    have bq : C.inBox q := by unfold inBox; unfold InteriorCell at hp; unfold Cell at hq; omega
    exact Walk.join (Walk.back (C.lift_walk q bq))
      (Walk.join (Walk.back (Walk.cell p q 0 ⟨hp,h⟩ hq)) (C.lift_walk p bp))

/-- A finite family of closed walks with nonzero signed sheet changes
whose sum is exactly one. Their initial sheets have been normalized to zero. -/
theorem winding_one :
    ∃ l : List (Pt × Int), (∀ z ∈ l, z.2 ≠ 0 ∧ C.Walk (z.1,0) (z.1,z.2)) ∧
      (l.map Prod.snd).sum = 1 := by
  obtain ⟨r,hr,one⟩ := C.mesh.total_winding_one
  let f (z : Node × Int) := (z.1.1,z.2)
  refine ⟨r.map f,?_,?_⟩
  · intro z hz
    obtain ⟨⟨⟨p,k⟩,m⟩,mem,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ne,path⟩ := hr _ mem
    change C.Walk (p,k) (p,k+m) at path
    have w := C.translate (-k) path
    simp only [move,Int.add_right_neg,show k+m+ -k = m by omega] at w
    exact ⟨ne,w⟩
  · rw [List.map_map]
    exact one

end Coloring
end Tame.Signed

namespace Tame.Signed.Coloring

/-- To apply the finite theorem to a covering strip, map each vertex on
each sheet to the strip. Seam copies agree. On an active cell it suffices
to join each corner to the lower corner. J may be path joining inside
an open set. It need not be reflexive outside that set. -/
structure Realization (C : Coloring) (A : Type _) (J : A → A → Prop) where
  point : Pt → Int → A
  free : ∀ p m, m ≠ 0 → point p 0 ≠ point p m
  seam : ∀ y z w k, (y ≤ C.n ∧ z ≤ C.n ∧ w ≤ C.n) →
    point (C.n,y,z,w) k = point (0,y,z,w) (k+1)
  localJoin : ∀ p q k, C.active p → Cell p q → J (point p k) (point q k)
  symm : ∀ {a b}, J a b → J b a
  trans : ∀ {a b c}, J a b → J b c → J a c

namespace Realization
variable {C : Coloring} {A : Type _} {J : A → A → Prop}
variable (R : Realization C A J)

theorem along {u v : Node} (h : C.Walk u v) :
    R.point u.1 u.2 = R.point v.1 v.2 ∨ J (R.point u.1 u.2) (R.point v.1 v.2) := by
  induction h with
  | stay x => exact Or.inl rfl
  | cell p q k live mem => exact Or.inr (R.localJoin p q k live mem)
  | seam y z w k b => exact Or.inl (R.seam y z w k b)
  | back _ ih => exact ih.imp Eq.symm (fun h => R.symm h)
  | join _ _ g h =>
    rcases g with g|g
    · rw [g]
      exact h
    rcases h with h|h
    · rw [← h]
      exact Or.inr g
    exact Or.inr (R.trans g h)

/-- Nonzero sheet change removes the equality alternative. -/
theorem joined_winding_one :
    ∃ l : List (Pt × Int), (∀ z ∈ l, z.2 ≠ 0 ∧ J (R.point z.1 0) (R.point z.1 z.2)) ∧
      (l.map Prod.snd).sum = 1 := by
  obtain ⟨l,hl,one⟩ := C.winding_one
  refine ⟨l,?_,one⟩
  intro z hz
  obtain ⟨ne,w⟩ := hl z hz
  exact ⟨ne,(R.along w).resolve_left (R.free _ _ ne)⟩

/-- Pass to a predicate on integers, such as the winding numbers of
contractible exterior loops. Only the single-path implication is needed. -/
theorem total_of_joined {P : Int → Prop}
    (escape : ∀ p n, n ≠ 0 → J (R.point p 0) (R.point p n) → P n) :
    Winding.Total P 1 := by
  obtain ⟨l,hl,one⟩ := R.joined_winding_one
  refine ⟨l.map Prod.snd,?_,one⟩
  intro n hn
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
  exact escape z.1 z.2 (hl z hz).1 (hl z hz).2

end Realization
end Tame.Signed.Coloring

/- WindingCheck -/

#print axioms Tame.Winding.common_divisor
#print axioms Tame.Winding.total_one_iff
#print axioms Tame.Winding.Strip.labels_of_divisor
#print axioms Tame.Winding.Strip.total_one
#print axioms Tame.Winding.Strip.witnesses
#print axioms Tame.Signed.local_zero
#print axioms Tame.Signed.degree4
#print axioms Tame.Signed.grid_contradiction
#print axioms Tame.Signed.Mesh.no_labels
#print axioms Tame.Signed.Mesh.total_winding_one
#check Tame.Signed.Mesh.total_winding_one
#print Tame.Signed.Mesh
#print Tame.Winding.Strip
#print axioms Tame.Signed.Coloring.winding_one
#print axioms Tame.Signed.Coloring.Realization.joined_winding_one
#print axioms Tame.Signed.Coloring.Realization.total_of_joined
#check Tame.Signed.Coloring.winding_one
#check Tame.Signed.Coloring.Realization.joined_winding_one
#check Tame.Signed.Coloring.Realization.total_of_joined
#print Tame.Signed.Coloring
#print Tame.Signed.Coloring.Walk
#print Tame.Signed.Coloring.Realization
#print Tame.Winding.Total
