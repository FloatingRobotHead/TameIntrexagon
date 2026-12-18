module

public import JointData

@[expose] public section

/-!
# Fixed section intervals across a series of tests

The common annulus parameter allows frames in all the tests to be
compared in one space. The lower bound on the weights turns small
levels into small increases, uniformly over the different widths.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

private theorem transport_frame {K : Knot} {τ τ' w : ℝ} (e : τ = τ')
    (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    ∃ y : FrameBase τ', vertices K w y = vertices K w x ∧
      (∀ i, growth K hw hs y i = growth K hw hs x i) ∧
      ∀ I J, WithinIntervals K w y I J → WithinIntervals K w x I J := by
  subst τ'
  exact ⟨x,rfl,fun _ => rfl,fun _ _ h => h⟩

theorem Series.sections {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    (series : Series T R) (tiny : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, T n i < ε)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (hits : ∀ n, (B ∩ (R n).B).Nonempty) :
    ∃ I J : Set Space, SectionInterval K P I ∧ SectionInterval K P J ∧
      (∀ v ∈ B, v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ n, (∀ i, T n i < ε) → ∀ z : (R n).S,
        ((R n).base z).val ∈ B → WithinIntervals K (R n).w z.val.1 I J := by
  have bound {a : ℝ} (ha : 0 < a) (n : ℕ) (low : ∀ i, T n i < a/2)
      (z : (R n).S) (i : Bool) : growth K (R n).hw (R n).hs z.val.1 i < a := by
    have eq := z.property.1 i
    rw [series.levels n] at eq
    by_contra! ge
    nlinarith only [ha,ge,eq,low i,((series.marked n).bc i z.val.1).1]
  have small (a : ℝ) (ha : 0 < a) :
      ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase (R 0).τ),
        vertices K w x ∈ B ∧ ∀ i, growth K hw hs x i < a := by
    obtain ⟨n,low⟩ := tiny (a/2) (half_pos ha)
    obtain ⟨_,hb,_,⟨z,hz,rfl⟩,rfl⟩ := hits n
    obtain ⟨y,ev,eg,_⟩ := transport_frame (K := K) (series.common n).1 (R n).hw (R n).hs z.1
    refine ⟨_,(R n).hw,(R n).hs,y,ev.symm ▸ hb,?_⟩
    exact fun i => (eg i).trans_lt (bound ha n low ⟨z,hz⟩ i)
  obtain ⟨I,J,si,sj,ends,a,ha,arc⟩ := two_intervals (R 0).ht hp sub conn small
  refine ⟨I,J,si,sj,ends,a/2,half_pos ha,?_⟩
  intro n low z hb
  obtain ⟨y,ev,eg,back⟩ := transport_frame (K := K) (series.common n).1 (R n).hw (R n).hs z.val.1
  apply back I J
  intro i
  exact arc _ (R n).hw (R n).hs y (by rw [ev]; exact hb) i
    ((eg i).trans_lt (bound ha n low z i))

end
end Tame.Ray.Box
