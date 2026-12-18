module

public import Tame.Assembly
public import Tame.Exchange
public import Tame.KnotRay

@[expose] public section

/-!
# A fourth departure from the plane

The fixed three vertices may be collinear. The exchange of a signed column
moves one of the old active points into the fixed triple. The two common
fixed points determine the same line in each of the three alternatives.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

theorem injective : Function.Injective R.P := by
  have sep (r s : Fin 6) (hrs : r < s) : K.curve (R.t r) ≠ K.curve (R.t s) :=
    Ray.knot_distinct K (R.ord hrs) (lt_of_le_of_lt (R.ord.monotone (show s ≤ 5 from Fin.le_last s))
      (lt_of_lt_of_le R.width (add_le_add_left (R.ord.monotone (Fin.zero_le r)) _)))
  intro i j eq
  obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 i
  obtain ⟨s,rfl⟩ := cyclicIndex_bijective.2 j
  rw [R.at_time,R.at_time] at eq
  rcases lt_trichotomy r s with e|e|e
  · exact (sep r s e eq).elim
  · rw [e]
  · exact (sep s r e eq.symm).elim

/-- Signs can be specified in column order, independently of cyclic labeling. -/
def Offers (i : Fin 6) (a : ℝ) : Prop := ∀ r, cyclicIndex r = i → R.Occurs r a

def TwoSided (i : Fin 6) : Prop := R.Offers i 1 ∧ R.Offers i (-1)

theorem either_sign {i : Fin 6} (two : R.TwoSided i) {s : ℝ} (ne : s ≠ 0) :
    R.Offers i s := by
  intro r eq
  rcases lt_or_gt_of_ne ne with h|h
  · apply (two.2 r eq).mono
    intro x hx
    simp only [mul_neg_one,neg_pos] at hx
    exact mul_pos_of_neg_of_neg hx h
  · apply (two.1 r eq).mono
    intro x hx
    rw [mul_one] at hx
    exact mul_pos hx h

/-- An explicit statement of the geometric exchange property. -/
def SpanExchange : Prop :=
  ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ Transverse R.P R.n i j k → Transverse R.P R.n i j l

theorem four_of_exchange (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (geom : R.SpanExchange)
    {sg : Fin 6 → ℝ} {u y z l : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    (ul : u ≠ l) (yl : y ≠ l) (zl : z ≠ l) (sl : sg l ≠ 0)
    (su : R.Offers u (sg u)) (sy : R.Offers y (sg y)) (sz : R.Offers z (sg z))
    (so : R.Offers l (sg l)) : HasTrefoilHexagon K := by
  have card : 1 < ({l,u,y,z} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have e := Finset.card_insert_le l ({u,y,z} : Finset (Fin 6))
    have h : ({u,y,z} : Finset (Fin 6)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj
  obtain ⟨il,iu,iy,iz⟩ := hi
  obtain ⟨jl,ju,jy,jz⟩ := hj
  have finish {a c e k : Fin 6} (dep : Dependence (changed p b d v w) sg a c e)
      (sa : R.Offers a (sg a)) (sc : R.Offers c (sg c)) (se : R.Offers e (sg e))
      (disjoint : ∀ x ∈ ({i,j,k} : Set (Fin 6)), x ∉ ({a,c,e} : Set (Fin 6)))
      (span : Transverse R.P R.n i j k) : HasTrefoilHexagon K := by
    refine R.of_dependence model hb hd dep ?_ disjoint span
    intro r mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with h|h|h
    · rw [h]; exact sa r h
    · rw [h]; exact sc r h
    · rw [h]; exact se r h
  have uy := D.uv
  have uz := D.uw
  have yz := D.vw
  by_cases span : Transverse R.P R.n i j l
  · refine finish D su sy sz ?_ span
    simp [iu,iy,iz,ju,jy,jz,ul.symm,yl.symm,zl.symm]
  rcases D.exchange sec ul yl zl sl with d' | d' | d'
  · refine finish (Classical.choice d') su sy so ?_ (geom i j l z ij il iz jl jz zl.symm span)
    simp [iu,iy,il,ju,jy,jl,uz.symm,yz.symm,zl]
  · refine finish (Classical.choice d') sy sz so ?_ (geom i j l u ij il iu jl ju ul.symm span)
    simp [iy,iz,il,jy,jz,jl,uy,uz,ul]
  · refine finish (Classical.choice d') sz su so ?_ (geom i j l y ij il iy jl jy yl.symm span)
    simp [iz,iu,il,jz,ju,jl,yz,uy.symm,yl]

end
end Tame.Lift.Record
