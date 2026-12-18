module

public import OrientedDegree
public import SignedWindingOne
public import Tame.BoxSeparator

@[expose] public section

/-!
# Unit total winding with a finite family of scalar equations

If the available windings do not generate one, a common divisor gives
residue labels on the lifted complement. The oriented seam formula over
the same residue ring rules out these labels.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {ι : Type}

namespace Many

private theorem labels_mod {U : Set (Strip ι)} {d : ℕ}
    (period : ∀ (n : ℤ) (p : Strip ι), p ∈ U → shift n p ∈ U)
    (dvd : ∀ n : ℤ, (∃ p, JoinedIn U p (shift n p)) → (d : ℤ) ∣ n) :
    ∃ k : Strip ι → ZMod d, (∀ p, k (shift 1 p) = k p + 1) ∧
      ∀ p q, JoinedIn U p q → k p = k q := by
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
  let S : Winding.Strip (Strip ι) :=
    ⟨shift,shift_zero,shift_add,J,fun _ => Or.inl rfl,sym,tr,action⟩
  have div (n : ℤ) (hn : S.wind n) : (d : ℤ) ∣ n := by
    obtain ⟨ne,p,hp⟩ := hn
    change p = shift n p ∨ JoinedIn U p (shift n p) at hp
    rcases hp with e|h
    · have a := congrArg Prod.fst e
      change p.1 = p.1 + ↑n at a
      exact (ne (by exact_mod_cast (show (n : ℝ) = 0 by linarith))).elim
    exact dvd n ⟨p,h⟩
  obtain ⟨k,jump,join⟩ := S.labels_of_divisor div
  refine ⟨fun p => (k p : ZMod d),?_,?_⟩
  · intro p
    have e := (ZMod.intCast_eq_intCast_iff' _ _ d).mpr (jump p)
    rw [Int.cast_add, Int.cast_one] at e
    exact e
  · intro p q h
    exact (ZMod.intCast_eq_intCast_iff' _ _ d).mpr (join p q (Or.inr h))

variable [Fintype ι]

private def color {d : ℕ} (a : ℝ) : ZMod d := if a < 0 then 1 else 0

private lemma color_local {d : ℕ} {X : Type} [TopologicalSpace X] {x : X} {g : X → ℝ}
    (c : Continuous g) (ne : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, color (d := d) (g y) = color (g x) := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [(c.tendsto x).eventually_lt_const h] with y hy
    simp only [color,if_pos hy,if_pos h]
  filter_upwards [(c.tendsto x).eventually_const_lt h] with y hy
  simp only [color,if_neg (not_lt.mpr hy.le),if_neg (not_lt.mpr h.le)]

private lemma winding {A B : Set (Sq ι)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (h : Option ι → Sq ι → ℝ) (cont : ∀ j, Continuous (h j))
    (seam : ∀ j y, h j (0,y) = h j (1,y))
    (walls : ∀ j (x : Dir ι → Time),
      (x (some j) = 0 → h j (pack x) < 0) ∧ (x (some j) = 1 → 0 < h j (pack x)))
    (free : ∀ p, (∀ j, h j p = 0) → p ∉ A ∪ B) :
    Winding.Total (fun n => ∃ p : Strip ι,
      JoinedIn {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let U := {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B}
  let W (n : ℤ) := ∃ p : Strip ι, JoinedIn U p (shift n p)
  have negWind (n : ℤ) : W n → W (-n) := by
    rintro ⟨p,hp⟩
    refine ⟨shift n p,?_⟩
    rw [shift_add,add_neg_cancel,shift_zero]
    exact hp.symm
  by_contra no
  obtain ⟨m,hm,div⟩ := Winding.common_divisor negWind no
  let d := m.toNat
  have hd : (d : ℤ) = m := by unfold d; omega
  letI : Fact (1 < d) := ⟨by omega⟩
  have dvd : ∀ n, W n → (d : ℤ) ∣ n := by rw [hd]; exact div
  have period (n : ℤ) (p : Strip ι) (hp : p ∈ U) : shift n p ∈ U := by
    simpa only [U,shift,mem_setOf_eq,wrap_add] using hp
  obtain ⟨k,jump,join⟩ := labels_mod period dvd
  let g : Dir ι → (Dir ι → Time) → ZMod d
    | none => fun x => k (lift (pack x))
    | some j => fun x => color (h j (pack x))
  have faces (x y : Dir ι → Time) (a : x none = 0) (b : y none = 1)
      (eq : ∀ j, j ≠ none → x j = y j) :
      pack x = (0,(pack x).2) ∧ pack y = (1,(pack x).2) := by
    refine ⟨Prod.ext a rfl,Prod.ext b (Prod.ext (eq _ (by simp)).symm ?_)⟩
    funext j
    exact (eq _ (by simp)).symm
  apply Oriented.seam_cube g none
  · rintro (_|j) ne x
    · contradiction
    exact ⟨fun e => if_pos ((walls j x).1 e),
      fun e => if_neg (not_lt.mpr ((walls j x).2 e).le)⟩
  · intro x y a b eq
    have e : lift (pack y) = shift 1 (lift (pack x)) := by
      obtain ⟨ex,ey⟩ := faces x y a b eq
      conv_lhs => rw [ey]
      conv_rhs => rw [ex]
      simp [lift,shift]
    change k (lift (pack y)) = k (lift (pack x)) + 1
    rw [e,jump]
  · rintro x y a b eq (_|j) ne
    · contradiction
    obtain ⟨ex,ey⟩ := faces x y a b eq
    change color (d := d) (h j (pack y)) = color (h j (pack x))
    exact congrArg (color (d := d)) (((congrArg (h j) ey).trans (seam j _).symm).trans
      (congrArg (h j) ex.symm))
  · intro x
    by_cases zero : ∀ j, h j (pack x) = 0
    · let V := pack ⁻¹' (A ∪ B)ᶜ
      have op : IsOpen V := (ha.union hb).isOpen_compl.preimage pack_cont
      have hx : x ∈ V := free _ zero
      have c : Continuous (lift ∘ pack (ι := ι)) :=
        (continuous_fst.subtype_val.prodMk continuous_snd).comp pack_cont
      refine ⟨none,?_⟩
      filter_upwards [Grid.local_join op hx] with y hy
      exact (join _ _ ((hy.map c.continuousOn).mono (image_subset_iff.mpr (fun p hp => up sa sb _ hp)))).symm
    · obtain ⟨j,hj⟩ := not_forall.mp zero
      exact ⟨some j,color_local (d := d) ((cont j).comp pack_cont) hj⟩

end Many

variable [Fintype ι]

/-- Disjointness on the common zero set forces a finite family of paths
in the lifted complement with signed translation numbers summing to one. -/
theorem many_separator {A B : Set (Sq ι)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (low : ∀ x u, (x,0,u) ∈ A) (high : ∀ x u, (x,1,u) ∈ B)
    (f : ι → Sq ι → ℝ) (cf : ∀ i, Continuous (f i))
    (ef : ∀ i y, f i (0,y) = f i (1,y))
    (neg : ∀ i p, p.2.2 i = 0 → f i p < 0)
    (pos : ∀ i p, p.2.2 i = 1 → 0 < f i p)
    (dis : ∀ p ∈ A ∩ B, ¬ ∀ i, f i p = 0) :
    Winding.Total (fun n => ∃ p : Strip ι,
      JoinedIn {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let Z := {p | ∀ i, f i p = 0}
  have cz : IsClosed Z := by
    rw [show Z = ⋂ i, {p | f i p = 0} by ext; simp [Z]]
    exact isClosed_iInter fun i => isClosed_eq (cf i) continuous_const
  have sz : Seam Z := fun y => forall_congr' fun i => by rw [ef i y]
  let L := (A ∩ Z) ∪ {p : Sq ι | p.2.1 = 0}
  let R := (B ∩ Z) ∪ {p : Sq ι | p.2.1 = 1}
  have cl : IsClosed L := (ha.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have cr : IsClosed R := (hb.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have sl : Seam L := fun y => or_congr (and_congr (sa y) (sz y)) Iff.rfl
  have sr : Seam R := fun y => or_congr (and_congr (sb y) (sz y)) Iff.rfl
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨x,y,u⟩ (⟨a,z⟩|lo) (⟨b,zz⟩|hi)
    · exact dis _ ⟨a,b⟩ z
    · change y = 1 at hi
      subst y
      exact dis _ ⟨a,high x u⟩ z
    · change y = 0 at lo
      subst y
      exact dis _ ⟨low x u,b⟩ zz
    · exact zero_ne_one ((show y = 0 from lo).symm.trans hi)
  obtain ⟨d,cd,ed,dl,dr⟩ := coloring cl cr sl sr sep
  let h : Option ι → Sq ι → ℝ := fun j => Option.elim j d f
  apply Many.winding ha hb sa sb h
  · rintro (_|i)
    · exact cd
    exact cf i
  · rintro (_|i)
    · exact ed
    exact ef i
  · rintro (_|i) x
    · exact ⟨fun e => dl _ (Or.inr e),fun e => dr _ (Or.inr e)⟩
    exact ⟨neg i (pack x),pos i (pack x)⟩
  · intro p all
    have z : p ∈ Z := fun i => all (some i)
    have e : d p = 0 := all none
    rintro (a|b)
    · exact (dl p (Or.inl ⟨a,z⟩)).ne e
    · exact (dr p (Or.inl ⟨b,z⟩)).ne e.symm

end
end Tame.Ray.Box
