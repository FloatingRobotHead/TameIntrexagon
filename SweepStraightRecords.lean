module

public import SweepStraightCross
public import SweepTripleBounds

@[expose] public section

/-!
# Paired straight records use one fixed coordinate system

Add the oriented axis and transverse index to the finite label.
The two moving contacts can then be measured by fixed linear forms,
even if the original sequence has no preferred limiting direction.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology Set Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {α X : Type*} [Finite α] [PseudoMetricSpace X]
    {z : ℕ → Triple} {b : Bool} {P : Space}

set_option maxHeartbeats 750000 in
theorem straight_records (rate : A.Reciprocal) (color : ℕ → α)
    (fixed : ∀ n, (z n).P = P)
    (straight : Straight (A.p m) b (A.μ m) z P)
    (u : ℕ → X) {S : Set X} (compact : IsCompact S) (mem : ∀ᶠ n in atTop, u n ∈ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (i k : ℕ → ℕ) (a : α) (g : ℕ) (d : ℝ) (D : Space) (j : SideIndex),
      let l := along D
      let x := across D j
      SpacedPairs color (A.μ m) (fun n => slope l x P (z n).V)
        (fun n => slope l x P (z n).G) i k a g d ∧
      (∀ n, label (z (i n)) b = (D,j) ∧ label (z (k n)) b = (D,j)) ∧
      (∀ᶠ n in atTop, dist (u (i n)) (u (k n)) < ε) ∧
      (∃ v ∈ S, ∃ w ∈ S, Tendsto (u ∘ i) atTop (𝓝 v) ∧ Tendsto (u ∘ k) atTop (𝓝 w)) ∧
      ∃ V T : ℝ, 0 < V ∧ V < T ∧
        Tendsto (fun n => l ((z (k n)).V-P)) atTop (𝓝 V) ∧
        Tendsto (fun n => l ((z (i n)).G-P)) atTop (𝓝 T) ∧
        Tendsto (fun n => x ((z (k n)).V-P)) atTop (𝓝 0) ∧
        Tendsto (fun n => x ((z (i n)).G-P)) atTop (𝓝 0) := by
  obtain ⟨labels,bounds,stations⟩ := straight_data (fun n => (A.sizes m n).2.2.1) fixed straight
  letI := labels.fintype
  let R := range fun n => label (z n) b
  let tag (n : ℕ) : α × ↥R := (color n,⟨label (z n) b,n,rfl⟩)
  obtain ⟨c,C,hc,lt,bd⟩ := bounds
  obtain ⟨δ,M,hd,sta⟩ := stations
  obtain ⟨i,k,⟨a,⟨⟨D,j⟩,_⟩⟩,g,d,p,near,limits,V,T,y,hv,ht,cv,ct,_⟩ :=
    rate.straight_slice m tag hc (hc.trans lt) bd hd sta u compact mem he
  let l := along D
  let x := across D j
  have same (n) : label (z (i n)) b = (D,j) ∧ label (z (k n)) b = (D,j) :=
    ⟨congrArg (fun e : α × ↥R => e.2.val) (p.label n).1,
      congrArg (fun e : α × ↥R => e.2.val) (p.label n).2⟩
  have qeq (n) : q (z (k n)) b = slope l x P (z (k n)).V := by
    rw [q,(same n).2,fixed]
  have req (n) : r (z (i n)) b = slope l x P (z (i n)).G := by
    rw [r,(same n).1,fixed]
  have vlim : Tendsto (fun n => l ((z (k n)).V-P)) atTop (𝓝 V) :=
    cv.congr (fun n => by simp only [Function.comp_apply,vm,(same n).2,fixed]; rfl)
  have tlim : Tendsto (fun n => l ((z (i n)).G-P)) atTop (𝓝 T) :=
    ct.congr (fun n => by simp only [Function.comp_apply,tg,(same n).1,fixed]; rfl)
  refine ⟨i,k,a,g,d,D,j,⟨p.first,p.second,p.gap,p.order,fun n =>
    ⟨congrArg Prod.fst (p.label n).1,congrArg Prod.fst (p.label n).2⟩,p.exactScale,
    fun n => (req n) ▸ p.pos n,p.interior,p.limit.congr ?_⟩,same,near,limits,V,T,hv,ht,vlim,tlim,?_,?_⟩
  · exact fun n => by rw [qeq,req]
  all_goals
    have top : Tendsto (fun n => C * A.μ m n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (A.μ_zero m).const_mul C
    have both := bd.mono fun n h =>
      And.intro (le_of_lt ((mul_pos hc (A.sizes m n).2.2.1).trans h.1)) h
    have qlim : Tendsto (fun n => q (z n) b) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
        (both.mono fun _ h => h.1.trans h.2.2.1.le) (bd.mono fun _ h => h.2.2.le)
    have rlim : Tendsto (fun n => r (z n) b) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
        (both.mono fun _ h => h.1) (bd.mono fun _ h => (h.2.1.trans h.2.2).le)
  · have h := (qlim.comp p.second.tendsto_atTop).mul vlim
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [vlim.eventually_const_lt hv] with n hn
    simp only [Function.comp_apply,qeq,slope,x,div_mul_cancel₀ _ hn.ne']
  have h := (rlim.comp p.first.tendsto_atTop).mul tlim
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [tlim.eventually_const_lt (hv.trans ht)] with n hn
  simp only [Function.comp_apply,req,slope,x,div_mul_cancel₀ _ hn.ne']

end
end Tame.Ray.Box.ScaleArray.Sweep
