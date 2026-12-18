module
public import Coherent
public import CrossAlgebra

/-!
# The normal determined by an oriented source triangle

Weight the usual cross product by the orientation weight of the
parameter triangle. Both factors reverse sign under a transposition,
so the resulting vector depends only on the set of three vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open scoped Classical
noncomputable section
variable {V : Type} (u : Orientation V) (v : V → R3)

def weightedNormal (i j k : V) :=
  u.mag i j k • cross3 (v j - v i) (v k - v i)

private theorem weighted_swap (i j k : V) :
    weightedNormal u v i k j = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.swap i j k,cross3_swap (v j - v i) (v k - v i),
    neg_smul,smul_neg,neg_neg]

private theorem weighted_cycle (i j k : V) :
    weightedNormal u v j k i = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.cycle i j k,cross3_cycle (v i) (v j) (v k)]

private theorem weighted_eq (i j k a b c : V)
    (ha : a = i ∨ a = j ∨ a = k) (hb : b = i ∨ b = j ∨ b = k)
    (hc : c = i ∨ c = j ∨ c = k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    weightedNormal u v a b c = weightedNormal u v i j k := by
  have s := weighted_swap u v i j k
  have t := weighted_cycle u v i j k
  have w := (weighted_cycle u v j k i).trans t
  have z := (weighted_swap u v j k i).trans t
  have h := (weighted_swap u v k i j).trans w
  rcases ha with e|e|e <;> subst a <;>
    rcases hb with e|e|e <;> subst b <;>
    rcases hc with e|e|e <;> subst c <;>
    first | contradiction | rfl | assumption

def realizesNormal (S : Finset V) (n : R3) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → n = weightedNormal u v a b c

def normalAt (S : Finset V) : R3 :=
  if h : ∃ n, realizesNormal u v S n then h.choose else 0

theorem normalAt_eq [DecidableEq V] {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    normalAt u v {i,j,k} = u.mag i j k • cross3 (v j - v i) (v k - v i) := by
  have h : ∃ n, realizesNormal u v {i,j,k} n := by
    refine ⟨weightedNormal u v i j k,?_⟩
    intro a ha b hb c hc ab ac bc
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    exact (weighted_eq u v i j k a b c ha hb hc ab ac bc).symm
  rw [normalAt,dif_pos h]
  exact h.choose_spec i (by simp) j (by simp) k (by simp) ij ik jk

end
end WeakSakuma.Position
end
