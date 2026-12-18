module

public import ConeReduction

@[expose] public section

/-!
# Passing to a common outer limit

All six times and both station factors belong to a fixed compact box.
The positive separation margin for the factors passes to any simultaneous
limit, even if some of the six times coalesce there.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {a b : ℝ}

private theorem clock_bounds {τ : ℝ} (ht : 0 < τ) (z : Base τ) (a b h j : Time) (i : Fin 6) :
    six z a b h j i ∈ Icc (0:ℝ) 3 := by
  have x := z.1.property
  have y := z.2.property
  fin_cases i <;> simp [six,mem_Icc] <;> constructor <;>
    linarith only [ht,x.1,x.2,y.1,y.2,a.property.1,a.property.2,b.property.1,b.property.2,
      h.property.1,h.property.2,j.property.1,j.property.2]

theorem Cluster.time_bound {m n : ℕ} (c : A.Cluster m n E a b) (i : Fin 6) :
    c.t i ∈ Icc (0:ℝ) 3 := by
  apply isClosed_Icc.mem_of_tendsto (c.time_limit i)
  refine Eventually.of_forall fun k => ?_
  unfold clock6 timesOf orderedTimes
  exact clock_bounds (A.test m n (c.φ k)).ht _ _ _ _ _ _

variable (A : ScaleArray K L) {E : PlaneEquation A.P} {a : ℝ}

theorem array_bounds {b : ℕ → ℝ} (c : ∀ m, A.Cluster m 0 E a (b m)) {φ : ℕ → ℕ} {u v : ℝ}
    (hu : Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r false)) atTop (𝓝 u))
    (hv : Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r true)) atTop (𝓝 v)) :
    u ∈ Icc (1 + A.margin) A.upper ∧ v ∈ Icc (1 + A.margin) A.upper ∧
      A.margin ≤ |u - v| :=
  ⟨isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun j => (c (φ j)).bound false),
   isClosed_Icc.mem_of_tendsto hv (Eventually.of_forall fun j => (c (φ j)).bound true),
   ge_of_tendsto' (hu.sub hv).abs fun j => (c (φ j)).apart⟩

theorem array_limits {b : ℕ → ℝ} (c : ∀ m, A.Cluster m 0 E a (b m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (t : Fin 6 → ℝ) (u v : ℝ),
      Tendsto (fun j => (c (φ j)).t) atTop (𝓝 t) ∧
      Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r false)) atTop (𝓝 u) ∧
      Tendsto (fun j => A.factor (c (φ j)).t ((c (φ j)).r true)) atTop (𝓝 v) ∧
      1 < u ∧ 1 < v ∧ u ≠ v := by
  let B : Set ((Fin 6 → ℝ) × ℝ × ℝ) := Icc 0 (fun _ => 3) ×ˢ
    Icc (1 + A.margin) A.upper ×ˢ Icc (1 + A.margin) A.upper
  let x (m : ℕ) := ((c m).t,A.factor (c m).t ((c m).r false),
    A.factor (c m).t ((c m).r true))
  have compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have mem (m) : x m ∈ B :=
    ⟨⟨fun i => ((c m).time_bound i).1,fun i => ((c m).time_bound i).2⟩,
      (c m).bound false,(c m).bound true⟩
  obtain ⟨⟨t,u,v⟩,_,φ,mono,conv⟩ := compact.tendsto_subseq (x := x) mem
  have hu := conv.snd_nhds.fst_nhds
  have hv := conv.snd_nhds.snd_nhds
  obtain ⟨bu,bv,sep⟩ := A.array_bounds c (φ := φ) hu hv
  have lo := lt_add_of_pos_right (1:ℝ) A.margin_pos
  exact ⟨φ,mono,t,u,v,conv.fst_nhds,hu,hv,lo.trans_le bu.1,lo.trans_le bv.1,
    sub_ne_zero.mp (abs_pos.mp (A.margin_pos.trans_le sep))⟩

end
end Tame.Ray.Box.ScaleArray
