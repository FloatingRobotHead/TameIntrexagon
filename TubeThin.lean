module

public import TubePiece

@[expose] public section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

variable {n : ℕ} [NeZero n] {v : Fin n → Space}
namespace Framing
variable (D : Framing v)

/-- Away from the two adjacent corners the compact edge images
are separated, uniformly for transverse coordinates near zero. -/
theorem near_pairs (hv : Injective (polygonMap v)) :
    ∀ᶠ y in 𝓝 (0 : Plane × Plane), ∀ i j : Fin n, ∀ s t : Time,
      D.chart i (s,y.1) = D.chart j (t,y.2) →
      i = j ∨ (j = i+1 ∧ 3/4 < (s:ℝ) ∧ (t:ℝ) < 1/4) ∨
        (i = j+1 ∧ 3/4 < (t:ℝ) ∧ (s:ℝ) < 1/4) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let S := {p : (Time × Time) × Plane × Plane |
    D.chart i (p.1.1,p.2.1) ≠ D.chart j (p.1.2,p.2.2) ∨
    i = j ∨ (j = i+1 ∧ 3/4 < (p.1.1:ℝ) ∧ (p.1.2:ℝ) < 1/4) ∨
      (i = j+1 ∧ 3/4 < (p.1.2:ℝ) ∧ (p.1.1:ℝ) < 1/4)}
  have op : IsOpen S := by
    unfold S
    simp only [setOf_or,setOf_and]
    refine (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
      ((isOpen_const).union (((isOpen_const).inter ((isOpen_lt continuous_const
        (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))).union
        ((isOpen_const).inter ((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt (by fun_prop) continuous_const)))))
  have core : (univ : Set (Time × Time)) ×ˢ ({0} : Set (Plane × Plane)) ⊆ S := by
    rintro ⟨⟨s,t⟩,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    simp only [S,mem_setOf_eq,Prod.fst_zero,Prod.snd_zero,center]
    apply or_iff_not_imp_left.mpr
    intro e
    replace e := not_not.mp e
    rcases s.property.2.eq_or_lt with hs|hs <;> rcases t.property.2.eq_or_lt with ht|ht
    · rw [hs,ht,edge_one,edge_one] at e
      exact .inl (add_right_cancel (vertices_distinct hv e))
    · rw [hs,edge_one] at e
      have h := hv (a₁ := (i+1,⟨0,by constructor <;> norm_num⟩))
        (a₂ := (j,⟨t,t.property.1,ht⟩)) ((polygonMap_vertices v _).trans e)
      have z := congrArg (fun p : Fin n × EdgeTime => (p.2:ℝ)) h
      change 0 = (t:ℝ) at z
      exact .inr (.inl ⟨(congrArg Prod.fst h).symm, by linarith, by linarith⟩)
    · rw [ht,edge_one] at e
      have h := hv (a₁ := (j+1,⟨0,by constructor <;> norm_num⟩))
        (a₂ := (i,⟨s,s.property.1,hs⟩)) ((polygonMap_vertices v _).trans e.symm)
      have z := congrArg (fun p : Fin n × EdgeTime => (p.2:ℝ)) h
      change 0 = (s:ℝ) at z
      exact .inr (.inr ⟨(congrArg Prod.fst h).symm, by linarith, by linarith⟩)
    · exact .inl (congrArg Prod.fst (hv (a₁ := (i,⟨s,s.property.1,hs⟩))
        (a₂ := (j,⟨t,t.property.1,ht⟩)) e))
  obtain ⟨U,V,_,vo,u,z,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op core
  filter_upwards [vo.mem_nhds (z (mem_singleton _))] with y hy
  intro s t eq
  exact (h (show ((s,t),y) ∈ U ×ˢ V from ⟨u (mem_univ _),hy⟩)).resolve_left
    (fun ne => ne eq)

def Valid (r : ℝ) : Prop :=
  (∀ p, ‖p‖ ≤ r → D.Small p) ∧
  ∀ (i j : Fin n) (s t : EdgeTime) (p q : Plane), ‖p‖ ≤ r → ‖q‖ ≤ r →
    D.chart i (s,p) = D.chart j (t,q) → i = j

theorem thin (hv : Injective (polygonMap v)) : ∃ r : ℝ, 0 < r ∧ D.Valid r := by
  obtain ⟨δ,hd,sm⟩ := Metric.eventually_nhds_iff.mp D.near_small
  obtain ⟨η,he,cl⟩ := Metric.eventually_nhds_iff.mp (D.near_pairs hv)
  let r := min δ η / 2
  have sm' (p : Plane) (h : ‖p‖ ≤ r) : D.Small p := by
    apply sm
    rw [dist_zero_right]
    unfold r at h
    linarith [min_le_left δ η]
  refine ⟨r, by unfold r; positivity,sm',?_⟩
  intro i j s t p q hp hq eq
  have near : dist (p,q) (0:Plane × Plane) < η := by
    rw [dist_zero_right,Prod.norm_def,max_lt_iff]
    unfold r at hp hq
    constructor <;> linarith [min_le_right δ η]
  rcases cl near i j ⟨s,s.property.1,s.property.2.le⟩ ⟨t,t.property.1,t.property.2.le⟩ eq with
    h|⟨rfl,hs,ht⟩|⟨rfl,ht,hs⟩
  · exact h
  · exact (D.separate (sm' p hp) (sm' q hq) i hs.le ht.le s.property.2 t.property.1 eq).elim
  · exact (D.separate (sm' q hq) (sm' p hp) j ht.le hs.le t.property.2 s.property.1 eq.symm).elim

/-- The open square tube is open even on transverse squares through vertices.
The incident edges cover the two closed half-neighborhoods there. -/
theorem open_pieces {r : ℝ} (good : D.Valid r) (U : Set Space)
    (cover : ∀ i (s : ℝ) p, s ∈ Icc 0 1 → ‖p‖ < r → D.chart i (s,p) ∈ U)
    (i : Fin n) (s : EdgeTime) (p : Plane) (hp : ‖p‖ < r) :
    U ∈ 𝓝 (D.chart i (s,p)) := by
  rcases s.property.1.eq_or_lt with hs|hs
  · let j := i-1
    have e : i = j+1 := (sub_add_cancel i 1).symm
    rw [← hs,e]
    have plus : D.chart (j+1) '' {x : R3 | x.1 < 1/4 ∧ ‖x.2‖ < r} ∈
        𝓝 (D.chart (j+1) (0,p)) := by
      apply (D.chart (j+1)).isOpenMap.image_mem_nhds
      have ho : IsOpen {x : R3 | x.1 < 1/4 ∧ ‖x.2‖ < r} :=
        (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
      exact ho.mem_nhds (show (0,p) ∈ {x : R3 | x.1 < 1/4 ∧ ‖x.2‖ < r} from ⟨by norm_num,hp⟩)
    have minus : D.chart j '' {x : R3 | 3/4 < x.1 ∧ ‖x.2‖ < r} ∈
        𝓝 (D.chart (j+1) (0,p)) := by
      rw [← D.seam (good.1 p hp.le) j]
      apply (D.chart j).isOpenMap.image_mem_nhds
      have ho : IsOpen {x : R3 | 3/4 < x.1 ∧ ‖x.2‖ < r} :=
        (isOpen_lt (continuous_const (y := (3/4:ℝ))) (continuous_fst (X := ℝ) (Y := Plane))).inter (isOpen_lt continuous_snd.norm (continuous_const (y := r)))
      exact ho.mem_nhds (show (1,p) ∈ {x : R3 | 3/4 < x.1 ∧ ‖x.2‖ < r} from ⟨by norm_num,hp⟩)
    filter_upwards [plus,minus] with x h k
    rcases le_total 0 (D.side (j+1) x) with pos|neg
    · obtain ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩ := h
      change t < 1/4 at ht
      rw [D.outgoing (good.1 q hq.le) _ ht.le] at pos
      exact cover _ _ _ ⟨pos,by linarith⟩ hq
    · obtain ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩ := k
      change 3/4 < t at ht
      rw [D.incoming (good.1 q hq.le) _ ht.le] at neg
      exact cover _ _ _ ⟨by linarith, by
        by_contra! h
        exact (not_lt.mpr neg) (mul_pos (sub_pos.mpr h) (D.sign j))⟩ hq
  · apply mem_of_superset ((D.chart i).isOpenMap.image_mem_nhds
      (s := {x : R3 | x.1 ∈ Ioo 0 1 ∧ ‖x.2‖ < r})
      (((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_snd.norm
        continuous_const)).mem_nhds ⟨⟨hs,s.property.2⟩,hp⟩))
    rintro _ ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩
    exact cover _ _ _ (Ioo_subset_Icc_self ht) hq

end Framing
end
end Tame.Tubular
