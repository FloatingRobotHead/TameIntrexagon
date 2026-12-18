module

public import AxisRequest
public import PicEqStation

@[expose] public section

/-!
# Keeping the nearer color and both selected contacts in a single limit

Each test chooses its own sufficiently rapid exponential decay. The two
indices and the nearer color are finite choices. The common station gap
keeps the selected ordering strict after taking a subsequence.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

private theorem same_color (v : ℕ → Bool) :
    ∃ (ψ : ℕ → ℕ) (b : Bool), StrictMono ψ ∧ ∀ k, v (ψ k) = b := by
  obtain ⟨b,_,φ,mono,conv⟩ := isCompact_univ.tendsto_subseq (x := v) (fun _ => mem_univ _)
  have ev : ∀ᶠ k in atTop, v (φ k) = b :=
    conv.eventually ((isOpen_discrete ({b} : Set Bool)).mem_nhds rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  have tail : StrictMono (fun k : ℕ => N + k) := fun _ _ h => Nat.add_lt_add_left h N
  exact ⟨φ ∘ (fun k => N+k),b,mono.comp tail,fun k => hN _ (Nat.le_add_right _ _)⟩

private theorem mark_sep {m n k : ℕ} (z : (A.test m n k).S) {rev : Bool}
    (lt : A.mark z rev < A.mark z (!rev)) :
    A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) := by
  have sep : (A.R 0).σ ≤ |A.mark z false - A.mark z true| :=
    (A.control.common (cell m n k)).2.1.ge.trans z.property.2.2.1
  cases rev
  · change A.mark z false < A.mark z true at lt
    rw [abs_of_neg (sub_neg.mpr lt)] at sep
    simp only [Bool.not_false]
    linarith only [sep]
  · change A.mark z true < A.mark z false at lt
    rw [abs_of_pos (sub_pos.mpr lt)] at sep
    simp only [Bool.not_true]
    linarith only [sep]

theorem axis_cluster (m n : ℕ) (E : PlaneEquation A.P) :
    ∃ (rev : Bool) (i j : Fin 6) (c : A.Cluster m n E
      (if rev ∧ j ≠ 5 then -1 else 1) (if ¬rev ∧ i ≠ 0 then -1 else 1)),
      c.i = i ∧ c.j = j ∧ c.StationOrder rev := by
  have signed (k) : ∃ (z : (A.test m n k).S) (b : Bool) (p : Fin 6 × Fin 6),
      A.mark z b < A.mark z (!b) ∧
      A.Signed E (if b ∧ p.2 ≠ 5 then -1 else 1) (if ¬b ∧ p.1 ≠ 0 then -1 else 1) p.1 p.2 z := by
    obtain ⟨z,b,i,j,hz,lt,ij,si,sj⟩ := A.axis_request m n k E
    exact ⟨z,b,(i,j),lt,hz,ij,si,sj⟩
  choose z b p hp using signed
  obtain ⟨φ,x,l,mono,cx,cl,front,rear,W,Z,boundary⟩ :=
    A.control.row_limit A.pos A.small m n z
  let t (k) := A.clock6 (z (φ k))
  let r (k) := A.mark (z (φ k))
  have bt (k i) : t k i ∈ Icc (0:ℝ) 3 := by
    unfold t clock6 timesOf orderedTimes
    exact six_bounds (A.test m n (φ k)).ht _ _ _ _ _ _
  have br (k i) : r k i ∈ Icc 0 (lastStation K) := by
    cases i
    · exact (z (φ k)).property.2.2.2.1
    · exact (z (φ k)).property.2.2.2.2.1
  obtain ⟨ψ,⟨i,j⟩,u,v,mon,e,ct,cr⟩ := retain K (p ∘ φ) t r bt br
  obtain ⟨θ,rev,strict,agree⟩ := same_color (b ∘ φ ∘ ψ)
  let χ := φ ∘ ψ ∘ θ
  have cm := (mon.comp strict).tendsto_atTop
  have limit (a) : Tendsto (fun k => A.mark (z (χ k)) a) atTop (𝓝 (v a)) :=
    (cr a).comp strict.tendsto_atTop
  have h (k) := hp (χ k)
  have agree' (k) : b (χ k) = rev := agree k
  have keep (k) : p (χ k) = (i,j) := e (θ k)
  have gap : v rev + (A.R 0).σ ≤ v (!rev) := by
    apply le_of_tendsto_of_tendsto' ((limit rev).add_const _) (limit (!rev))
    intro k
    have ord := (h k).1
    rw [agree' k] at ord
    exact A.mark_sep _ ord
  refine ⟨rev,i,j,⟨z,χ,mono.comp (mon.comp strict),i,j,?_,u,v,ct.comp strict.tendsto_atTop,
    limit,x,l,cx.comp cm,cl.comp cm,front,rear,W,Z,boundary⟩,rfl,rfl,?_⟩
  · intro k
    have sig := (h k).2
    rw [agree' k,keep k] at sig
    exact sig
  · apply Cluster.station_order_iff _ |>.mpr
    exact (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap

end
end Tame.Ray.Box.ScaleArray
