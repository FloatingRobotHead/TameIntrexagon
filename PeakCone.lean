module
public import Pyramid
public import PeakModel
public import VertexInj
public import VertexRay

/-!
# Conical charts for closed vertex stars

A parametrization of the opposite face extends by rays to the entire
closed star. The apex is the only collapsed fiber of the parametrization
by a square and a height.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal HalfSquare
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f}

theorem peak_cone (D : H.Triangulation) (v : D.V)
    (b : Box → ↥(D.opposite v)) (eb : IsClosedEmbedding b) (rb : range b = univ) :
    ∃ j : Peak → H.B.X, IsClosedEmbedding j ∧ range j = D.closedStar v ∧
      (∀ x t, j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t) ∧
      ∀ p, j p ∈ D.star v ↔ p.val.1 ≠ 1 := by
  let g : C(Box × I,H.B.X) := ⟨fun p => D.starRay v (b p.1).val (b p.1).property.1 p.2,
    (D.starRay_prod v).comp ((eb.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let r : C(Box × I,Peak) := ⟨fun p => conePoint p.1 p.2,cone_quotient.continuous⟩
  have q : IsQuotientMap r := cone_quotient
  have fact : FactorsThrough g r := by
    rintro ⟨x,t⟩ ⟨y,s⟩ eq
    obtain ⟨rfl,h⟩ := (cone_eq x y t s).mp eq
    by_cases ht : t = 0
    · simp [g,ht]
    rw [h ht]
  let j := q.lift g fact
  have eq (x t) : j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t :=
    DFunLike.congr_fun (q.lift_comp g fact) (x,t)
  refine ⟨j,j.continuous.isClosedEmbedding ?_,?_,eq,?_⟩
  · intro p q h
    obtain ⟨x,t,rfl⟩ := cone_surj p
    obtain ⟨y,s,rfl⟩ := cone_surj q
    rw [eq,eq] at h
    obtain ⟨ts,hxy⟩ := D.starRay_inj v (b x) (b y) t s h
    exact (cone_eq x y t s).mpr ⟨ts,fun nz => eb.injective (hxy nz)⟩
  · ext z
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨x,t,rfl⟩ := cone_surj p
      rw [eq]
      exact D.starRay_mem v _ _ _
    intro hz
    have ne : Nonempty ↥(D.opposite v) := ⟨b ⟨0,by simp⟩⟩
    obtain ⟨u,t,rfl⟩ := D.starRay_exists v ne z hz
    obtain ⟨x,rfl⟩ := (range_eq_univ.mp rb) u
    exact ⟨conePoint x t,eq x t⟩
  · intro p
    obtain ⟨x,t,rfl⟩ := cone_surj p
    rw [eq,D.starRay_in_star]
    exact lt_iff_le_and_ne.trans (and_iff_right t.property.2)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
