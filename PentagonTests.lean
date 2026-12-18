module

public import MarkerPair
public import MarkerNeighborhood
public import PentagonLate

@[expose] public section

/-!
# From a limiting pentagon to six points of the knot

The two retained parameters need only approach their limiting values.
The signs are tested at the actual parameters. Neither sign needs to be
available in the limit.
-/
namespace Tame.Triangle
open Set Filter Topology Ray.Box.Rear
noncomputable section

def Inserted (b : Bool) (m : ℝ) (p : Fin 5 → ℝ) : Prop :=
  MarkedOrder b (p 0) m (p 1) (p 2) (p 3) (p 4)

def TestSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  ((∃ᶠ s in 𝓝 (p 1), h s < d) ∧ Partner b h d (p 0) (p 2) (p 3) (p 4)) ∨
  Paired h d (p 0) (p 2) (p 3) (p 4)

/-- A successful test using only the two indicated parameters. -/
def PairSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (i j : Fin 5) (p : Fin 5 → ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ, v i = p i → v j = p j → TestSigns b h d v

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {p : Fin 5 → ℝ} {b : Bool} {i j : Fin 5}

theorem Inserted.stable (ord : Inserted b m p) :
    ∀ᶠ v in 𝓝 p, Inserted b m v := by
  let read := fun v : Fin 5 → ℝ =>
    (v 0,if b then m else v 1,if b then v 1 else m,v 2,v 3,v 4)
  have co : Continuous read := by
    cases b <;> simp only [read, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  exact (co.tendsto p).eventually (MarkerOrder.stable ord)

theorem StrictAt.trefoil (pent : StrictAt (K.curve ∘ p) (K.curve m))
    (ord : Inserted b m p) (plane : ∀ a, H (K.curve (p a)) = d)
    (above : d < H (K.curve m)) (signs : TestSigns b (fun x => H (K.curve x)) d p) :
    HasTrefoilHexagon K := by
  obtain ⟨⟨mk⟩,span⟩ := pent
  rcases signs with ⟨nq,partner⟩ | two
  · exact marker_contact (K := K) (m := m) (b := b) (e := p 0) (q := p 1)
      (f := p 2) (g := p 3) (t := p 4) ord mk span (plane 0) (plane 1) (plane 2)
      (plane 3) (plane 4) above nq partner
  · exact paired_marker (K := K) (m := m) (b := b) (e := p 0) (q := p 1)
      (f := p 2) (g := p 3) (t := p 4) ord mk span (plane 0) (plane 1) (plane 2)
      (plane 3) (plane 4) above two

theorem Approximable.test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    (signs : PairSigns b (fun x => H (K.curve x)) d i j p) :
    HasTrefoilHexagon K := by
  obtain ⟨v,hv,hi,hj,plane,pent⟩ := ap {v | Inserted b m v} ord.stable
  exact pent.trefoil hv plane above (signs v hi hj)

theorem Approximable.late_test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    {s : ℕ → Fin 5 → ℝ} (conv : Tendsto s atTop (𝓝 p))
    (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d)
    (signs : ∃ᶠ n in atTop, PairSigns b (fun x => H (K.curve x)) d i j (s n)) :
    HasTrefoilHexagon K := by
  have ready := ap.late conv above.ne' pi pj {v | Inserted b m v} ord.stable
  obtain ⟨n,pass,v,hv,hi,hj,plane,pent⟩ := (signs.and_eventually ready).exists
  exact pent.trefoil hv plane above (pass v hi hj)

theorem test_of_line {X L : Space →ₗ[ℝ] ℝ} {a : ℝ} {n O : Space} {k : Fin 5}
    (ord : Inserted b m p) (above : d < H (K.curve m))
    (pen : Pentagon (K.curve ∘ p))
    (plane : ∀ r, H (K.curve (p r)) = d) (line : ∀ r, X (K.curve (p r)) = a)
    (hn : H n = 0) (xn : X n = 1)
    (ne : L (K.curve (p 2)-K.curve (p 0)) ≠ 0)
    (pair : L (K.curve (p i)) ≠ L (K.curve (p j)))
    (xo : X O = a)
    (str : ∀ r, r ≠ k → r ≠ i → r ≠ j → Straddles K {z | H z=d} O (p r))
    (touch : p k ∈ closure (interior (K.curve ⁻¹' {z | H z=d})))
    (no : ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ¬ MapsTo K.curve U ({z | H z=d} ∩ {z | X z=a}))
    (signs : PairSigns b (fun x => H (K.curve x)) d i j p) :
    HasTrefoilHexagon K := by
  have ap : Approximable K H d (K.curve m) p i j :=
    from_straddling (k := k) pen plane line above.ne' hn xn ne pair xo str touch no
  exact ap.test ord above signs

theorem near_hit_limit (ap : Approximable K H d (K.curve m) p 0 1)
    (order : FiveOrder p) (loc : m ∈ uIoo (p 1) (p 2)) (above : d < H (K.curve m))
    {s : ℕ → Fin 5 → ℝ} (conv : Tendsto s atTop (𝓝 p))
    (pe : ∀ᶠ n in atTop, H (K.curve (s n 0)) = d)
    (pq : ∀ᶠ n in atTop, H (K.curve (s n 1)) = d)
    (signs : ∃ᶠ n in atTop, (∃ᶠ x in 𝓝 (s n 0), d < H (K.curve x)) ∧
        (∃ᶠ x in 𝓝 (s n 1), H (K.curve x) < d)) : HasTrefoilHexagon K := by
  refine ap.late_test (b := false) (order.marked loc) above conv pe pq ?_
  refine signs.mono fun n sn v vi vj => Or.inl ⟨?_,Or.inl ?_⟩
  · rw [vj]; exact sn.2
  · rw [vi]; exact sn.1

end
end Tame.Triangle
