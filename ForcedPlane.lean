module

public import FrameAlternatives
public import RearMany
public import WindingTransfer
public import FullProjection

@[expose] public section

/-! The geometry left after winding. All level pairs from a countable
list share the same weights and the same trimmed box. The perturbations
of the two triples are chosen afterwards. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def ForcedPlanes (K : Knot) : Prop :=
  ∃ (τ σ c p μ : ℝ) (κ : Time) (ν H : ℝ),
    0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧
    κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧
    ∀ lo : ℝ, 0 < lo → lo ≤ H →
    ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2),
    ∀ L : ℕ → Bool → ℝ, (∀ n i, L n i ∈ Icc lo H) →
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) → Selected K hw hs x) ∧
      ∀ n, ∀ E : Errors τ, (∀ i, Continuous (E i).uncurry) →
        (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
        (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) →
        ∃ (x : FrameBase τ) (a b : Time) (r s : ℝ),
          (∀ i, growth K hw hs x i * C i x = L n i) ∧
          (∀ i, gap w x i ∈ Ioo w (1-w)) ∧
          Realized K hw hs σ c p μ κ E x a b r s ∧ AheadHits K x a b ∧
          PlanarPair K (orderedTimes hw hs x a b)

theorem forced_planes {K : Knot} (h : TwoHits K)
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) : ForcedPlanes K := by
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,go⟩ := ordered_family_forward K h
  refine ⟨τ,σ,c,p,μ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,?_⟩
  intro lo hlo loH
  obtain ⟨w,hw,hs,all⟩ := go lo hlo loH
  refine ⟨w,hw,hs,?_⟩
  intro L levels
  obtain ⟨S,count,small,good⟩ := selection_pieces (τ := τ) K hw hs bad
  letI : Countable S := count.to_subtype
  obtain ⟨C,cc,sc,bc,off⟩ := avoid_pair_many K ht hw hs (L := L)
    (fun n i => hlo.trans_le (levels n i).1) (fun i : S => i.val)
    (fun i => small i.val i.property)
  have sel (n x) (e : ∀ i, growth K hw hs x i * C i x = L n i) : Selected K hw hs x :=
    good x (off n x e).1 (fun A ha => (off n x e).2 ⟨A,ha⟩)
  refine ⟨C,cc,sc,bc,sel,?_⟩
  intro n E ce se be
  obtain ⟨x,a,b,r,s,eq,inside,fit,ahead⟩ := all E ce se be C cc sc bc (L n) (levels n)
  exact ⟨x,a,b,r,s,eq,inside,fit,ahead,(sel n x eq).planar fit.fit ahead no⟩

theorem ForcedPlanes.witness {K : Knot} (h : ForcedPlanes K) :
    ∃ t, HasFit K t ∧ PlanarPair K t := by
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,_,_,_,_,_,_,_,hν,hH,go⟩ := h
  obtain ⟨w,hw,hs,all⟩ := go H hH le_rfl
  obtain ⟨C,_,_,_,_,hit⟩ := all (fun _ _ => H) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  obtain ⟨x,a,b,r,s,_,_,fit,_,planar⟩ := hit 0 (fun _ _ _ => 0) (fun _ => continuous_const)
    (fun _ _ _ => rfl) (fun _ _ _ _ => by simpa only [norm_zero] using hν)
  exact ⟨_,⟨p,_,_,_,_,fit.fit⟩,planar⟩

theorem PlanarPair.arc {K : Knot} {t : Fin 6 → ℝ} (h : PlanarPair K t) :
    ¬ NoPlanarArc K := by
  rintro thin
  obtain ⟨H,d,ne,on,i,_,_,hi,_⟩ := h
  have proper : LinearMap.ker H ≠ ⊤ := by simpa using ne
  have eq : {y | H y = d} = {y | y - K.curve (t 0) ∈ LinearMap.ker H} := by
    ext y
    change H y = d ↔ H (y - K.curve (t 0)) = 0
    rw [map_sub,on,sub_eq_zero]
  rw [eq,thin _ _ proper] at hi
  exact hi

theorem geometry {K : Knot} (h : TwoHits K) :
    HasTrefoilHexagon K ∨ OpenPairs K ∨ ForcedPlanes K := by
  by_cases done : HasTrefoilHexagon K
  · exact Or.inl done
  by_cases rich : OpenPairs K
  · exact Or.inr (Or.inl rich)
  exact Or.inr (Or.inr (forced_planes h done rich))

theorem geometry_of_tame (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ OpenPairs K ∨ ForcedPlanes K :=
  geometry (tame.hits weak ne)

theorem intrexagon_of_no_openPairs (weak : WeakSakuma.WindingOnePL) {K : Knot}
    (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (thin : NoPlanarArc K) (small : ¬ OpenPairs K) : HasTrefoilHexagon K := by
  rcases geometry_of_tame weak tame ne with h|h|h
  · exact h
  · exact (small h).elim
  obtain ⟨_,_,planar⟩ := h.witness
  exact (planar.arc thin).elim

end
end Tame.Ray.Box
