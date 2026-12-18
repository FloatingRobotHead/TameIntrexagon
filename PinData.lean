module

public import GlobalVisit
public import AllTransfer
public import CollapseGap
public import Straddling
public import TestSequence

@[expose] public section

/-! The levels tend to zero inside a nested sequence of compact boxes.
A common plane and connected section are shared by the actual solutions.
The two remaining hit parameters can depend on the level. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

structure PinData (K : Knot) (L : Set (Set Space)) where
  τ : ℝ
  H : ℝ
  ht : 0 < τ
  ht' : τ < 1/4
  hH : 0 < H
  hH' : H < 3/4
  lo : ℕ → ℝ
  pos : ∀ k, 0 < lo k
  bound : ∀ k, lo k ≤ H
  cofinal : ∀ r : ℝ, 0 < r → ∃ k, lo k ≤ r
  W : ℕ → ℝ
  hw : ∀ k, 0 < W k
  hs : ∀ k, W k < 1/2
  trim : ∀ k, W k ≤ lo k
  C : ℕ → Bool → FrameBase τ → ℝ
  cc : ∀ k i, Continuous (C k i)
  sc : ∀ k i d u, C k i (topEdge d,u) = C k i (bottom d,u)
  bc : ∀ k i x, C k i x ∈ Icc (3/4 : ℝ) (5/4)
  compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
    (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y
  T : ℕ → PairLevel
  first : T 0 = fun _ => H
  inside : ∀ n i, T n i ∈ Ioc 0 H
  dense : ∀ k, levelsIn (lo k) H ⊆ closure (range T)
  single : ∀ k n i x, growth K (hw k) (hs k) x i * C k i x = T n i →
    Rear.Straddling K (hw k) (hs k) L x
  sel : ∀ k n x, (∀ i, growth K (hw k) (hs k) x i * C k i x = T n i) →
    Selected K (hw k) (hs k) x
  S : ℕ → PairLevel → Set (TestPoint τ)
  eqs : ∀ k, TestEquations K (hw k) (hs k) (lo k) H (S k) (C k)
  reach : ∀ k, Reaches K (W k) (lo k) H (S k)
  transfer : Transferable K lo W H S
  compact : ∀ k l, l ∈ levelsIn (lo k) H → IsCompact (S k l)
  P : Set Space
  listed : P ∈ Support.planes K
  span : SpannedByArcs K P
  B : Set FourPoints
  sub : B ⊆ InSection K P
  cb : IsCompact B
  conn : IsConnected B
  hits : ∀ k l, l ∈ levelsIn (lo k) H → ∃ z ∈ S k l, vertices K (W k) z.1 ∈ B
  anchor : ∀ z ∈ S 0 (T 0), vertices K (W 0) z.1 ∈ B →
    SparseSix K (timesOf (hw 0) (hs 0) z) P

namespace PinData
variable {K : Knot} {L : Set (Set Space)} (d : PinData K L)

theorem shrink (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x,
      growth K (d.hw a) (d.hs a) x true * d.C a true x = d.T n true →
      growth K (d.hw a) (d.hs a) x false * d.C a false x ∈ Ioo 0 δ →
      gap (d.W a) x false < ε := by
  have small (r : ℝ) (hr : 0 < r) : ∃ k, d.W k ≤ r := by
    obtain ⟨k,hk⟩ := d.cofinal r hr
    exact ⟨k,(d.trim k).trans hk⟩
  exact first_gap_small K d.ht d.hH' d.hw d.hs small d.cc d.bc d.compat
    (d.inside n true).1 (d.inside n true).2
    (fun a x eq => (d.single a n true x eq).good) ε he

theorem corner (k : ℕ) : d.T 0 ∈ levelsIn (d.lo k) d.H := by
  rw [d.first]
  exact fun _ => ⟨d.bound k,le_rfl⟩

theorem truncation {l : PairLevel} (hl : ∀ i, l i ∈ Ioc 0 d.H) :
    ∃ k, l ∈ levelsIn (d.lo k) d.H := by
  obtain ⟨k,hk⟩ := d.cofinal (min (l false) (l true)) (lt_min (hl false).1 (hl true).1)
  refine ⟨k,fun i => ⟨hk.trans ?_,(hl i).2⟩⟩
  cases i
  · exact min_le_left _ _
  exact min_le_right _ _

theorem tiny (ε : ℝ) (he : 0 < ε) :
    ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase d.τ),
      vertices K w x ∈ d.B ∧ ∀ i, growth K hw hs x i < ε := by
  obtain ⟨k,hk⟩ := d.cofinal (ε/2) (half_pos he)
  obtain ⟨z,hz,inB⟩ := d.hits k (fun _ => d.lo k) (fun _ => ⟨le_rfl,d.bound k⟩)
  refine ⟨_,d.hw k,d.hs k,z.1,inB,?_⟩
  intro i
  have h := (d.eqs k _ (show (fun _ => d.lo k) ∈ levelsIn (d.lo k) d.H from
    fun _ => ⟨le_rfl,d.bound k⟩) z hz).1 i
  change growth K (d.hw k) (d.hs k) z.1 i * d.C k i z.1 = d.lo k at h
  by_contra! big
  nlinarith [(d.bc k i z.1).1]

end PinData
end
end Tame.Ray.Box
