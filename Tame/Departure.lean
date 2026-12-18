module

public import Tame.Four
public import Tame.ImageSpan

@[expose] public section

/-!
# A geometric sufficient condition on the original knot

Three two-sided contacts and a fourth departure suffice at a planar
record of rank two. Which three labels complement the chosen contacts
does not matter. In particular, they may be collinear.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def RankTwo : Prop := ∃ i j k, Transverse R.P R.n i j k

theorem spanExchange (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    (rank : R.RankTwo) : R.SpanExchange := by
  intro i j k l
  exact exchange_transverse hb hd sec R.f R.projection R.injective R.unit R.plane rank

theorem of_three_and_fourth (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {u y z l : Fin 6} (uy : u ≠ y) (uz : u ≠ z) (yz : y ≠ z)
    (ul : u ≠ l) (yl : y ≠ l) (zl : z ≠ l)
    (hu : R.TwoSided u) (hy : R.TwoSided y) (hz : R.TwoSided z)
    {s : ℝ} (hs : s ≠ 0) (hl : R.Offers l s) : HasTrefoilHexagon K := by
  obtain ⟨sg,keep,dep⟩ := choose_signs sec uy uz yz (fun _ => s)
  have D := Classical.choice dep
  have he : sg l = s := keep l ul.symm yl.symm zl.symm
  exact R.four_of_exchange model hb hd sec (R.spanExchange hb hd sec rank) D ul yl zl
    (he.symm ▸ hs) (R.either_sign hu D.su) (R.either_sign hy D.sv)
    (R.either_sign hz D.sw) (he.symm ▸ hl)

/-- In the absence of an inscribed trefoil, three two-sided contacts
force actual planar neighborhoods at every remaining vertex. -/
theorem flat_elsewhere (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (no : ¬ HasTrefoilHexagon K)
    {u y z : Fin 6} (uy : u ≠ y) (uz : u ≠ z) (yz : y ≠ z)
    (hu : R.TwoSided u) (hy : R.TwoSided y) (hz : R.TwoSided z)
    (r : Fin 6) (ur : u ≠ cyclicIndex r) (yr : y ≠ cyclicIndex r) (zr : z ≠ cyclicIndex r) :
    ∀ᶠ x in 𝓝 (R.t r), R.H (K.curve x) = R.a := by
  have noSign (s : ℝ) (hs : s ≠ 0) : ¬ R.Occurs r s := by
    intro h
    apply no
    apply R.of_three_and_fourth model hb hd sec rank uy uz yz ur yr zr hu hy hz hs
    intro k e
    exact cyclicIndex_bijective.1 e ▸ h
  have above := not_frequently.mp (noSign 1 one_ne_zero)
  have below := not_frequently.mp (noSign (-1) (by norm_num))
  filter_upwards [above,below] with x a b
  simp only [mul_one, mul_neg_one, not_lt] at a b
  linarith
end
end Tame.Lift.Record
