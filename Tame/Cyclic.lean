module

public import Tame.Statement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
/-! Adapted from Fixed_Return: Trefoil/Relabel and CyclicSourceOrder.
Only periodicity is needed to normalize the starting time. -/
namespace Tame
open Set
private theorem mem_polygon_iff {w : Fin 6 → Space} {x : Space} :
    x ∈ range (polygonMap w) ↔ ∃ i : Fin 6, ∃ s ∈ Icc (0:ℝ) 1, edge (w i) (w (i+1)) s = x := by
  constructor
  · rintro ⟨⟨i,s⟩,rfl⟩
    exact ⟨i,s.val,⟨s.property.1,s.property.2.le⟩,rfl⟩
  · rintro ⟨i,s,hs,rfl⟩
    rcases lt_or_eq_of_le hs.2 with lt | rfl
    · exact ⟨(i,⟨s,hs.1,lt⟩),rfl⟩
    · exact ⟨(i+1,⟨0,by constructor <;> norm_num⟩),by simp [polygonMap,edge]⟩

theorem polygon_range_reverse (w : Fin 6 → Space) :
    range (polygonMap (fun i => w (-i))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) : range (polygonMap (fun i => v (-i))) ⊆ range (polygonMap v) := by
    intro x h
    obtain ⟨i,s,hs,rfl⟩ := mem_polygon_iff.mp h
    refine mem_polygon_iff.mpr ⟨-(i+1),1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
    simp [edge,add_comm]
  exact Subset.antisymm (sub w) (by simpa using sub (fun i => w (-i)))

theorem polygon_range_rotate (w : Fin 6 → Space) (k : Fin 6) :
    range (polygonMap (fun i => w (i+k))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) (j : Fin 6) :
      range (polygonMap (fun i => v (i+j))) ⊆ range (polygonMap v) := by
    rintro _ ⟨⟨i,s⟩,rfl⟩
    exact ⟨(i+j,s),by simp [polygonMap,add_right_comm]⟩
  exact Subset.antisymm (sub w k) (by simpa using sub (fun i => w (i+k)) (-k))

theorem hexagon_of_cyclic_source_order (K : Knot) (t : Fin 6 → ℝ)
    (asc : StrictMono t) (span : t 5<t 0+1)
    (emb : Function.Injective (polygonMap (K.curve ∘ t))) (m : Bool)
    (iso : AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m)) :
    HasTrefoilHexagon K := by
  classical
  let n : ℤ := ⌊t 0⌋
  have low (i : Fin 6) : (n:ℝ) ≤ t i :=
    (Int.floor_le (t 0)).trans (asc.monotone (Fin.zero_le i))
  have hi₀ : t 0<(n:ℝ)+1 := Int.lt_floor_add_one _
  have width (i j : Fin 6) : t i<t j+1 :=
    (asc.monotone (show i≤5 by omega)).trans_lt (span.trans_le
      (add_le_add_left (asc.monotone (Fin.zero_le j)) 1))
  have hi (i : Fin 6) : t i<(n:ℝ)+2 := by linarith [width i 0]
  have per (s : ℝ) (j : ℤ) : K.curve (s-j)=K.curve s := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x:=s) j
  let high := Finset.univ.filter (fun i => (n:ℝ)+1 ≤ t i)
  by_cases present : high.Nonempty
  · let k := high.min' present
    have hk : (n:ℝ)+1≤t k := (Finset.mem_filter.mp (high.min'_mem present)).2
    have below {j : Fin 6} (e : j<k) : t j<(n:ℝ)+1 := by
      by_contra! bad
      exact (not_le_of_gt e) (high.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩))
    let u (i : Fin 6) := if i.val+k.val < 6 then t (i+k)-(n:ℝ)-1 else t (i+k)-(n:ℝ)
    have index (i : Fin 6) : (i+k).val=(i.val+k.val)%6 := Fin.val_add _ _
    have sorted : StrictMono u := by
      intro i j lt
      have ij : i.val<j.val := lt
      by_cases wi : i.val+k.val<6 <;> by_cases wj : j.val+k.val<6
      · simp only [u,wi,wj,if_true]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
      · simp only [u,wi,wj,if_true,if_false]; linarith [width (i+k) (j+k)]
      · omega
      · simp only [u,wi,wj,if_false]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
    have bounds (i) : u i∈Ico (0:ℝ) 1 := by
      by_cases wrap : i.val+k.val<6
      · simp only [u,wrap,if_true]
        have after := hk.trans (asc.monotone (show k ≤ (i+k) from
          (show k.val ≤ (i+k).val by rw [index]; omega)))
        constructor <;> linarith [hi (i+k)]
      · simp only [u,wrap,if_false]
        have before := below (show i+k<k from (show (i+k).val<k.val by rw [index]; omega))
        constructor <;> linarith [low (i+k)]
    have vertices : K.curve ∘ u=fun i => (K.curve ∘ t) (i+k) := by
      funext i
      change K.curve (u i)=K.curve (t (i+k))
      by_cases w : i.val+k.val<6
      · simp only [u,w,if_true]
        rw [show t (i+k)-(n:ℝ)-1=t (i+k)-((n+1:ℤ):ℝ) by push_cast; ring]
        exact per _ _
      · simp only [u,w,if_false]; exact per _ _
    refine ⟨u,sorted,bounds,?_,m,?_⟩
    · rw [vertices]
      rintro ⟨i,s⟩ ⟨j,v⟩ eq
      have h : polygonMap (K.curve ∘ t) (i+k,s) = polygonMap (K.curve ∘ t) (j+k,v) := by
        simpa [polygonMap,add_right_comm] using eq
      have e := emb h
      have e₁ : i+k = j+k := congrArg Prod.fst e
      have e₂ : s=v := congrArg Prod.snd e
      exact Prod.ext (add_right_cancel e₁) e₂
    · rwa [vertices,polygon_range_rotate]
  · let u (i : Fin 6) := t i-(n:ℝ)
    have vertices : K.curve ∘ u=K.curve ∘ t := funext (fun i => per _ n)
    refine ⟨u,fun i j e => sub_lt_sub_right (asc e) _,fun i => ?_,vertices ▸ emb,m,vertices ▸ iso⟩
    have below : t i<(n:ℝ)+1 := by
      apply lt_of_not_ge
      intro ge
      exact present ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩⟩
    exact ⟨sub_nonneg.mpr (low i),by dsimp [u]; linarith⟩


end Tame
