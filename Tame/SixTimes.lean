module

public import Tame.ColorPair
public import Tame.PlaneList
public import Tame.FrameImage

@[expose] public section

/-!
# From the two split-ray equations to an ordered configuration

The times live in a single lifted turn. The definition of Fit retains
the two exact frame equations, including both perturbations, without
presupposing that the frame is spatial.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section
variable {τ w : ℝ} {K : Knot}

def six (z : Base τ) (a b h j : Time) : Fin 6 → ℝ :=
  ![z.1.val, z.1.val + h.val, z.1.val + a.val, z.1.val + z.2.val,
    z.1.val + z.2.val + j.val, z.1.val + b.val]

theorem six_order {z : Base τ} {a b h j : Time} {σ : ℝ}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val) :
    StrictMono (six z a b h j) ∧ six z a b h j 5 < six z a b h j 0 + 1 := by
  obtain ⟨_,av,_,bl⟩ := gaps
  constructor
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> dsimp [six] <;> linarith
  · change z.1.val + b.val < z.1.val + 1
    linarith

theorem six_values (K : Knot) (z : Base τ) (a b h j : Time) :
    K.curve ∘ six z a b h j =
      ![first K z,travel K (z,h),travel K (z,a),second K z,tip K z j,travel K (z,b)] := by
  funext i
  fin_cases i <;> rfl

def frameIndex : Fin 4 → Fin 6 := ![0,1,3,4]

theorem six_frame (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ)
    (a b : Time) (i : Fin 4) :
    K.curve (six x.1 a b (offset hw hw' x false) (offset hw hw' x true) (frameIndex i)) =
    vertices K w x i := by
  fin_cases i <;> rfl

structure Fit (K : Knot) (t : Fin 6 → ℝ) (p B D' : ℝ) (v d : Point) : Prop where
  order : StrictMono t
  width : t 5 < t 0 + 1
  separated : SeparatedTriples K (K.curve ∘ t)
  beyondRed : 1 < B
  beyondBlue : 1 < D'
  sectors : Sectors (changed p B D' v d)
  red : knotFrame K t p (toSpace v) = K.curve (t 2)
  blue : knotFrame K t p (toSpace d) = K.curve (t 5)

theorem fit_of_samples {z : Base τ} {a b h j κ : Time} {σ c r s p μ : ℝ} {e f : Point}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val)
    (sep : SeparatedTriples K ![first K z, travel K (z,h), travel K (z,a), second K z,
      tip K z j, travel K (z,b)])
    (red : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      (1-κ.val) 1 r p μ e = travel K (z,a))
    (blue : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      κ.val (-1) s p μ f = travel K (z,b)) :
    let u := station c (first K z) (travel K (z,h)) (second K z) (1-κ.val) r
    let v := station c (first K z) (travel K (z,h)) (second K z) κ.val s
    1 < u ∧ 1 < v ∧ Sectors (changed p u v (V μ κ.val u + e) (D μ κ.val v + f)) →
    Fit K (six z a b h j) p u v (V μ κ.val u + e) (D μ κ.val v + f) := by
  intro u v good
  obtain ⟨ord,width⟩ := six_order hs gaps ph pj ha jb
  rw [← six_values] at sep
  unfold sample at red blue
  rw [model_red] at red
  rw [model_blue] at blue
  exact ⟨ord,width,sep,good.1,good.2.1,good.2.2,red,blue⟩

variable {t : Fin 6 → ℝ} {p u v : ℝ} {X Y : Point}

theorem Fit.alternative (h : Fit K t p u v X Y) :
    HasTrefoilHexagon K ∨ OnLine K t ∨ ∃ P ∈ Support.planes K, ∀ i, K.curve (t i) ∈ P := by
  by_cases no : HasTrefoilHexagon K
  · exact Or.inl no
  have hu := zero_lt_one.trans h.beyondRed
  have hv := zero_lt_one.trans h.beyondBlue
  obtain ⟨R,eq,_,_⟩ := (hexagon_or_frame_record K t h.order h.width
    (model_trefoil hu hv h.sectors) h.red h.blue).resolve_left no
  have sep : R.NoTriple := by
    apply R.noTriple_of_separated
    intro i j k ij ik jk
    obtain ⟨i,rfl⟩ := cyclicIndex_bijective.surjective i
    obtain ⟨j,rfl⟩ := cyclicIndex_bijective.surjective j
    obtain ⟨k,rfl⟩ := cyclicIndex_bijective.surjective k
    rw [R.at_time,R.at_time,R.at_time,eq]
    exact h.separated i j k (fun e => ij (congrArg _ e)) (fun e => ik (congrArg _ e))
      (fun e => jk (congrArg _ e))
  right
  by_cases rank : R.RankTwo
  · right
    rw [← eq]
    exact R.support_if_few hu hv h.sectors rank
      (R.atMostTwoSided hu hv h.sectors rank sep no)
  left
  rw [← eq]
  exact R.onLine_of_not_rank rank

theorem small_increase {x y l ε : ℝ} (level : x * y = l)
    (hy : y ∈ Icc (3/4 : ℝ) (5/4)) (h : 0 < l) (small : l ≤ ε/2) : |x| < ε := by
  have hp : 0 < x := pos_of_mul_pos_left (level.symm ▸ h) (by linarith [hy.1])
  rw [abs_of_pos hp]
  nlinarith [hy.1]

end
end Tame.Ray.Split
