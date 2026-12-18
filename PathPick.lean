module

public import ConePath
public import ConeTags
public import ConePathLimit

@[expose] public section

/-!
# Picking one prescribed time and field from a path response

The limit of the perturbed records has a label. The glued scalar test
forces all sufficiently late responses to occur at that label's time.
Both ray fields also agree there, at every station in the two records.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem shifted_replace {F G : Field} {ε : ℝ} {z : TestPoint D.τ}
    (hz : z ∈ D.shifted F ε)
    (eq : ∀ i r, F i (vertices K D.w z.1,r) = G i (vertices K D.w z.1,r)) :
    z ∈ D.shifted G ε := by
  obtain ⟨lev,gap,sep,hr,hs,red,blue,prog⟩ := hz
  unfold moved at red blue
  rw [eq] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

theorem path_pick {L : Time → PairLevel} (resp : D.PathResponse L) {ι : Type*}
    (tag : ↥(D.frames L) → ι) (lc : IsLocallyConstant tag) (cl : Continuous L)
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → Field) (cf : ∀ a i, Continuous (F a i)) :
    ∃ (a : ι) (x : (D.atLevel (L (t a))).S),
      tag ⟨(t a,vertices K D.w x.val.1), ((D.atLevel (L (t a))).base x).property⟩ = a ∧
      ∃ (e : ℕ → ℝ) (z : ℕ → TestPoint D.τ), (∀ j, 0 < e j) ∧ Tendsto z atTop (𝓝 x.val) ∧
        ∀ j, z j ∈ (D.atLevel (L (t a))).shifted (F a) (e j) := by
  obtain ⟨G,Q,cG,cQ,neg,pos,agree⟩ := glue_tags (D.frames_compact cl) tag lc t ht F cf
  obtain ⟨e,u,z,b,x,he,_,tu,tz,hz⟩ := resp G cG Q cQ neg pos
  let q : D.frames L := ⟨(b,vertices K D.w x.val.1), ((D.atLevel (L b)).base x).property⟩
  have tq : Tendsto (fun j => (u j,vertices K D.w (z j).1)) atTop (𝓝 q.val) :=
    tu.prodMk_nhds (((vertices_continuous K D.w).tendsto x.val.1).comp tz.fst_nhds)
  have near := tq.eventually (agree q)
  generalize htag : tag q = a at near
  have locked : ∀ᶠ j in atTop, u j = t a ∧
      z j ∈ (D.atLevel (L (t a))).shifted (F a) (e j) := by
    filter_upwards [near] with j hj
    have eq : u j = t a := Subtype.ext (sub_eq_zero.mp (hj.1.symm.trans (hz j).2))
    have hit : z j ∈ (D.atLevel (L (u j))).shifted (F a) (e j) :=
      (D.atLevel (L (u j))).shifted_replace (hz j).1 hj.2
    rw [eq] at hit
    exact ⟨eq,hit⟩
  have hb : b = t a := tendsto_nhds_unique tu
    (tendsto_const_nhds.congr' (locked.mono fun _ h => h.1.symm))
  subst b
  obtain ⟨N,hN⟩ := eventually_atTop.1 locked
  exact ⟨a,x,htag,fun j => e (j+N),fun j => z (j+N),fun j => he (j+N),
    tz.comp (tendsto_add_atTop_nat N),fun j => (hN (j+N) (Nat.le_add_left _ _)).2⟩

end
end Tame.Ray.Box.ConeTest
