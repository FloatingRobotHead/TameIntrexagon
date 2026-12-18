module

public import LevelSelection
public import FixedBase

@[expose] public section

/-! The same trimmed domain, weights and perturbations work for
countably many pairs of levels in a common compact positive range.
Each test retains its entire closed set of solutions. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def Prepared (K : Knot) : Prop :=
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
      ∀ n, let S := RawTest K hw hs ρ σ c δ p μ κ E C (L n)
           IsCompact S ∧ (∃ z ∈ S, ∀ i, gap w z.1 i ∈ Ioo w (1-w)) ∧
           (∀ z ∈ S, Realized K hw hs σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
              AheadHits K z.1 z.2.1 z.2.2.1) ∧ Labelled K hw hs S

set_option maxHeartbeats 1000000 in
theorem prepared {K : Knot} (h : TwoHits K)
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) : Prepared K := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,hρ,hδ,go⟩ :=
    closed_family_forward K h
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
  refine ⟨C,cc,sc,bc,sel,E,ce,se,be,?_⟩
  intro n
  obtain ⟨compact,some,sol⟩ := all E ce se be C cc sc bc (L n) (levels n)
  refine ⟨compact,some,sol,?_⟩
  apply labelled_test compact
  · exact fun z hz => sel n z.1 hz.1
  · exact fun z hz => ⟨p,_,_,_,_,(sol z hz).1.fit⟩
  · exact fun z hz => (sol z hz).2
  exact fun z hz => sp n z.1 hz.1 _ _ _ _ (sol z hz).1 (sol z hz).2

/-- Four parameters have whole neighborhoods in this same proper plane.
The assertion uses the original real parameter, not model coordinates. -/
def FourArcs (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ P : Set Space, IsPlane P ∧ (∀ i, K.curve (t i) ∈ P) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      t i ∈ interior (K.curve ⁻¹' P) ∨ t j ∈ interior (K.curve ⁻¹' P) ∨
      t k ∈ interior (K.curve ⁻¹' P)

theorem Prepared.witness {K : Knot} (h : Prepared K) :
    ∃ t, HasFit K t ∧ FourArcs K t := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,_,_,_,_,_,_,_,_,hH,_,_,go⟩ := h
  obtain ⟨w,hw,hs,all⟩ := go H hH le_rfl
  obtain ⟨C,_,_,_,_,E,_,_,_,solutions⟩ := all (fun _ _ => H) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  obtain ⟨_,⟨z,hz,_⟩,sol,f,_,_,att,allz,_⟩ := solutions 0
  have plane := (att ⟨z.1,mem_image_of_mem _ hz⟩).plane
  obtain ⟨on,sp⟩ := allz ⟨z,hz⟩
  refine ⟨timesOf hw hs z,⟨p,_,_,_,_,(sol z hz).1.fit⟩,_,plane,on,?_⟩
  intro i j k ij ik jk
  by_contra! e
  apply sp i j k ij ik jk
  all_goals
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq plane.closed]
    exact ⟨on _,by tauto⟩

end
end Tame.Ray.Box
