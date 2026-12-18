module

public import StraightParts
public import SquarePin

@[expose] public section

/-! Whole squares of levels. The path property is simultaneous with
genericity at any countable list of tests in the same square.
A plane is pinned on this square unless one of the actual six-point
records is collinear. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def LinkedTests (K : Knot) : Prop :=
  ∃ (τ σ c p μ ρ δ : ℝ) (κ : Time) (ν H : ℝ),
    0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧
    κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧ 0 < ρ ∧ 0 < δ ∧
    ∀ lo : ℝ, 0 < lo → lo ≤ H →
    ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2),
    ∀ L : ℕ → Bool → ℝ, (∀ n i, L n i ∈ Icc lo H) →
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) → Selected K hw hs x) ∧
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      let S := fun l => RawTest K hw hs ρ σ c δ p μ κ E C l
      (∀ l ∈ levelsIn lo H, IsCompact (S l) ∧
        (∃ z ∈ S l, ∀ i, gap w z.1 i ∈ Ioo w (1-w)) ∧
        ∀ z ∈ S l, Realized K hw hs σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
                    AheadHits K z.1 z.2.1 z.2.2.1) ∧
      (∀ n, Labelled K hw hs (S (L n))) ∧ Reaches K w lo H S ∧
      (LineTest K hw hs lo H S ∨ PlaneTest K hw hs lo H S)

set_option maxHeartbeats 1000000 in
theorem linked_tests {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) : LinkedTests K := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,hρ,hδ,go⟩ :=
    path_family_forward K h
  refine ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,hρ,hδ,?_⟩
  intro lo hlo loH
  obtain ⟨w,hw,hs,all⟩ := go lo hlo loH
  refine ⟨w,hw,hs,?_⟩
  intro L levels
  obtain ⟨D,count,small,good⟩ := selection_pieces (τ := τ) K hw hs bad
  letI : Countable D := count.to_subtype
  obtain ⟨C,cc,sc,bc,off⟩ := avoid_pair_many K ht hw hs (L := L)
    (fun n i => hlo.trans_le (levels n i).1) (fun i : D => i.val)
    (fun i => small i.val i.property)
  have sel (n x) (e : ∀ i, growth K hw hs x i * C i x = L n i) : Selected K hw hs x :=
    good x (off n x e).1 (fun A ha => (off n x e).2 ⟨A,ha⟩)
  obtain ⟨E,ce,se,be,sp⟩ := level_selection (σ := σ) K ht hw hs hν hc p μ κ no cc sel
  obtain ⟨every,reach⟩ := all E ce se be C cc sc bc
  let S := fun l => RawTest K hw hs ρ σ c δ p μ κ E C l
  have labels (n) : Labelled K hw hs (S (L n)) := by
    obtain ⟨compact,_,sol⟩ := every (L n) (levels n)
    apply labelled_test compact
    · exact fun z hz => sel n z.1 hz.1
    · exact fun z hz => ⟨p,_,_,_,_,(sol z hz).1.fit⟩
    · exact fun z hz => (sol z hz).2
    exact fun z hz => sp n z.1 hz.1 _ _ _ _ (sol z hz).1 (sol z hz).2
  refine ⟨C,cc,sc,bc,sel,E,ce,se,be,every,labels,reach,?_⟩
  apply square_pin (q := L 0) no reach _ (levels 0) (labels 0)
  · exact fun z hz => (sel 0 z.1 hz.1).1
  exact fun l hl z hz => ⟨p,_,_,_,_,((every l hl).2.2 z hz).1.fit⟩

def SixAligned (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5 < t 0 + 1 ∧
    SeparatedTriples K (K.curve ∘ t) ∧ OnLine K t

/-- With no separated six-secant there is a single plane covering
every level of each positive square. The constants in the gap equations
are independent of the lower bound. The weights and plane may depend on it. -/
def PlaneSquares (K : Knot) : Prop :=
  ∃ τ H : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < H ∧
    ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (C : Bool → FrameBase τ → ℝ),
        (∀ i, Continuous (C i)) ∧ (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
        ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
          ∀ l ∈ levelsIn lo H, ∃ (x : FrameBase τ) (a b : Time),
            (∀ i, growth K hw hs x i * C i x = l i) ∧
            HasFit K (orderedTimes hw hs x a b) ∧ AheadHits K x a b ∧
            ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P

theorem LinkedTests.squares {K : Knot} (h : LinkedTests K) (no : ¬ SixAligned K) :
    PlaneSquares K := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,ht',_,_,_,_,_,_,hH,_,_,go⟩ := h
  refine ⟨τ,H,ht,ht',hH,?_⟩
  intro lo pos le
  obtain ⟨w,hw,hs,run⟩ := go lo pos le
  obtain ⟨C,cc,_,bc,_,E,_,_,_,all,_,_,pin⟩ :=
    run (fun _ _ => H) (fun _ _ => ⟨le,le_rfl⟩)
  refine ⟨w,hw,hs,C,cc,bc,?_⟩
  rcases pin with ⟨l,hl,z,hz,line⟩|⟨P,hp,span,hits⟩
  · have fit := ((all l hl).2.2 z hz).1.fit
    exact (no ⟨_,fit.order,fit.width,fit.separated,line⟩).elim
  refine ⟨P,hp,span,?_⟩
  intro l hl
  obtain ⟨z,hz,on⟩ := hits l hl
  obtain ⟨R,ahead⟩ := (all l hl).2.2 z hz
  exact ⟨z.1,z.2.1,z.2.2.1,hz.1,⟨p,_,_,_,_,R.fit⟩,ahead,on⟩

end
end Tame.Ray.Box

namespace Tame
open Set Ray.Box

theorem linked_alternatives (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ (OpenPairs K ∧ SurroundedPairs K ∧ SixAligned K) ∨
    (¬ OpenPairs K ∧ PlaneObstruction K ∧ LinkedTests K ∧ (SixAligned K ∨ PlaneSquares K)) := by
  apply or_iff_not_imp_left.mpr
  intro no
  rcases remaining_geometry (tame.hits weak ne) no with ⟨op,s⟩|⟨bad,planar⟩
  · exact Or.inl ⟨op,s,op.has_six⟩
  have linked := linked_tests (tame.many_hits weak ne _) no bad
  exact Or.inr ⟨bad,planar,linked,or_iff_not_imp_left.mpr linked.squares⟩

theorem square_alternative (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (small : ¬ SixAligned K) : HasTrefoilHexagon K ∨ PlaneSquares K := by
  rcases linked_alternatives weak tame ne with h|⟨_,_,line⟩|⟨_,_,_,alt⟩
  · exact Or.inl h
  · exact (small line).elim
  exact Or.inr (alt.resolve_left small)

end Tame
