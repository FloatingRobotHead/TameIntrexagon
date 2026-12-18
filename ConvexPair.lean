module
public import DoubleBlocks

/-!
# Convex compact pieces of the double locus

A present set of labels belongs to a common simplex. Its barycentric
core is therefore convex. Equality of the two projected points cuts
the product of two cores by a closed linear condition.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

theorem core_convex {K : Tower.Complex V} {S : Finset V} (s : present K S) :
    Convex ℝ (K.core S) := by
  obtain ⟨z,hz,full⟩ := s
  intro x hx y hy a b ha hb ab
  have support (i : V) (hi : i ∉ S) : (a • x + b • y) i = 0 := by
    simp [hx.2 i hi,hy.2 i hi]
  refine ⟨K.face z hz _ ?_ ?_ ?_,support⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (K.nonneg x hx.1 i)) (mul_nonneg hb (K.nonneg y hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,K.total x hx.1,K.total y hy.1,mul_one,ab]
  exact fun i hi => support i (fun h => full i h hi)

theorem facePair_convex {K : Tower.Complex V} {S T : Finset V} (v : V → R3)
    (s : present K S) (t : present K T) : Convex ℝ (facePair K v S T) := by
  intro x hx y hy a b ha hb ab
  have mix (u w : V → ℝ) : combine v (a • u + b • w) =
      a • combine v u + b • combine v w := by
    simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
      Finset.sum_add_distrib,Finset.smul_sum]
  refine ⟨core_convex s hx.1 hy.1 ha hb ab,core_convex t hx.2.1 hy.2.1 ha hb ab,?_⟩
  change combine v (a • x.1 + b • y.1) = combine v (a • x.2 + b • y.2)
  rw [mix,mix,hx.2.2,hy.2.2]

theorem facePair_compact (K : Tower.Complex V) (v : V → R3) (S T : Finset V) :
    IsCompact (facePair K v S T) := by
  have cont : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have cl : IsClosed {z : (V → ℝ) × (V → ℝ) | combine v z.1 = combine v z.2} :=
    isClosed_eq (cont.comp continuous_fst) (cont.comp continuous_snd)
  have eq : facePair K v S T =
      (K.core S ×ˢ K.core T) ∩ {z | combine v z.1 = combine v z.2} := by
    ext z
    exact and_assoc.symm
  rw [eq]
  exact ((K.core_compact S).prod (K.core_compact T)).inter_right cl

end
end WeakSakuma.Position
end
