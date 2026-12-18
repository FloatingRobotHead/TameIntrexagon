module
public import FieldTube

/-!
# Independent transverse interpolation

The two transverse vectors on a chord may be interpolated at different
parameters. Both directions are tangent at the midpoint, since a vanishing
coordinate there vanishes at both ends. Their positive normal pairings
are preserved independently.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    {D : Decomposition K v W Z} {G : Coords V → Coords V}

private theorem tangent_mid {x y A B : V → ℝ} (h : Tangent x A) (g : Tangent y B)
    (hx : x ∈ K.points) (hy : y ∈ K.points) (s : ℝ) :
    Tangent ((1/2 : ℝ) • x + (1/2 : ℝ) • y) ((1-s) • A + s • B) := by
  constructor
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,h.1,g.1,mul_zero,add_zero]
  intro i hi
  have p : 0 < (1/2 : ℝ) := by norm_num
  have z := (add_eq_zero_iff_of_nonneg (mul_nonneg p.le (K.nonneg x hx i))
    (mul_nonneg p.le (K.nonneg y hy i))).mp hi
  have a := h.2 i ((mul_eq_zero.mp z.1).resolve_left p.ne')
  have b := g.2 i ((mul_eq_zero.mp z.2).resolve_left p.ne')
  simp [a,b]

theorem Field.mixed (h : D.Field u G) (inj : u.Coherent K) (i : Pieces K Z) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, vol (combine v (D.b i).1 - combine v (D.a i).1)
      ((1-s) • combine v (G (D.a i)).1 + s • combine v (G (D.b i)).1)
      ((1-t) • combine v (G (D.a i)).2 + t • combine v (G (D.b i)).2) ≠ 0 := by
  intro s hs t ht
  let m := (1/2 : ℝ) • D.a i + (1/2 : ℝ) • D.b i
  let F : Coords V := ((1-s) • (G (D.a i)).1 + s • (G (D.b i)).1,
    (1-t) • (G (D.a i)).2 + t • (G (D.b i)).2)
  have l := h.2.1 i _ (left_mem_segment ..)
  have r := h.2.1 i _ (right_mem_segment ..)
  obtain ⟨ok,a,b,_⟩ := D.data.info i
  have mid : m ∈ facePair K v i.val.1 i.val.2 := by
    rw [D.seg]
    exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have frame : Frame u v i.val.1 i.val.2 m F :=
    ⟨tangent_mid l.1 r.1 (D.left i).1.1 (D.right i).1.1 s,
      tangent_mid l.2.1 r.2.1 (D.left i).2.1.1 (D.right i).2.1.1 t,
      l.2.2.1.mix r.2.2.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _),
      l.2.2.2.mix r.2.2.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩
  have neg := frame_sign D.data.generic ok a b (D.left i) (D.right i) mid frame (D.nz inj i)
  rw [← mix_combine,← mix_combine]
  exact left_ne_zero_of_mul neg.ne

private theorem branch_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (ne : D.sign u i x y ≠ 0) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      D.sign u i x y < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨hx,hy,_⟩ := D.pair_of_ends i _ _ ends
  have mem : x ∈ segment ℝ (D.a i) (D.b i) := (D.seg i) ▸ hx
  exact frame_sign D.data.generic ok s t hx hy hx (h.2.1 i x mem) ne

theorem Field.turn (h : D.Field u G) (inj : u.Coherent K)
    (i j : Pieces K Z) (ne : i ≠ j) (x y z : Coords V)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      vol (combine v z.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) < 0 := by
  have neg := D.adjacent inj i j ne x y z e f
  have p := mul_pos_of_neg_of_neg (branch_sign h i e (left_ne_zero_of_mul neg.ne))
    (branch_sign h j f (right_ne_zero_of_mul neg.ne))
  rw [mul_mul_mul_comm] at p
  exact lt_of_not_ge fun a => p.not_ge (mul_nonpos_of_nonneg_of_nonpos a neg.le)

end
end WeakSakuma.Position.Decomposition
end
