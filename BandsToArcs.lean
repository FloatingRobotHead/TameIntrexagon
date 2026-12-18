module

public import SeparatedBands
public import FullSurround

@[expose] public section

/-!
# Closed surrounding arcs in disjoint station bands

Fix the orientation by placing the two middle time intervals on opposite
sides of a single cut. Both intervals may then be closed before extracting
the rectangle of completing secants.
-/

namespace Tame.Directions
open Set Filter Topology Tame.Ray Tame.Ray.Box

private theorem closed_interval_inside {x : ℝ} {I : Set ℝ} (h : I ∈ 𝓝 x) :
    ∃ p q : ℝ, Icc p q ∈ 𝓝 x ∧ Icc p q ⊆ I := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at sub
  exact ⟨x-r,x+r,Icc_mem_nhds (sub_lt_self x hr) (lt_add_of_pos_right x hr),sub⟩

private theorem middle_intervals {b c : ℝ} {IB IC : Set ℝ} (hb : IB ∈ 𝓝 b)
    (hc : IC ∈ 𝓝 c) (bc : b ≠ c) :
    ∃ (b₁ b₂ c₁ c₂ : ℝ) (asc : Bool),
      Icc b₁ b₂ ∈ 𝓝 b ∧ Icc b₁ b₂ ⊆ IB ∧ Icc c₁ c₂ ∈ 𝓝 c ∧ Icc c₁ c₂ ⊆ IC ∧
      ∀ u ∈ Icc b₁ b₂, ∀ w ∈ Icc c₁ c₂, if asc then u < w else w < u := by
  rcases bc.lt_or_gt with lt | gt
  · obtain ⟨r,br,rc⟩ := exists_between lt
    obtain ⟨p,q,bn,bs⟩ := closed_interval_inside (inter_mem hb (Iio_mem_nhds br))
    obtain ⟨s,t,cn,cs⟩ := closed_interval_inside (inter_mem hc (Ioi_mem_nhds rc))
    refine ⟨p,q,s,t,true,bn,bs.trans inter_subset_left,cn,cs.trans inter_subset_left,?_⟩
    intro u hu w hw
    exact lt_trans (bs hu).2 (cs hw).2
  · obtain ⟨r,cr,rb⟩ := exists_between gt
    obtain ⟨p,q,bn,bs⟩ := closed_interval_inside (inter_mem hb (Ioi_mem_nhds rb))
    obtain ⟨s,t,cn,cs⟩ := closed_interval_inside (inter_mem hc (Iio_mem_nhds cr))
    refine ⟨p,q,s,t,false,bn,bs.trans inter_subset_left,cn,cs.trans inter_subset_left,?_⟩
    intro u hu w hw
    exact lt_trans (cs hw).2 (bs hu).2

private theorem enlarge_surrounds {K : Knot} {a c : ℝ} {I J : Set ℝ}
    (h : Surrounds K a c I) (sub : I ⊆ J) : Surrounds K a c J := by
  intro H unit eq
  obtain ⟨t,ht,lt⟩ := h H unit eq
  exact ⟨t,sub ht,lt⟩

theorem bands_to_arcs {K : Knot} (h : SurroundedPairs K) :
    ∃ (S : Space →ₗ[ℝ] ℝ) (m n b₁ b₂ c₁ c₂ : ℝ) (U V : Set ℝ) (asc : Bool),
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ Icc c₁ c₂ ∧
      (∀ W ⊆ U ∪ V, IsOpen W → W.Nonempty → ∀ P q : Space,
        ¬ MapsTo K.curve W (axisLine P q)) ∧
      (∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
        ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ∀ r : ℝ, ¬ ∀ t ∈ W ∪ Z, H (K.curve t) = r) ∧
      (∀ A ∈ U, ∀ t ∈ Icc c₁ c₂, S (K.curve A) < S (K.curve t) ∧ S (K.curve t) < m) ∧
      (∀ t ∈ Icc b₁ b₂, m < S (K.curve t) ∧ S (K.curve t) < n) ∧
      ∀ A ∈ U, ∀ C ∈ V, Surrounds K A C (Icc c₁ c₂) ∧ Surrounds K A C (Icc b₁ b₂) ∧
        ∃ D : ℝ, n < S (K.curve D) ∧
          (∃ r : ℝ, K.curve D = K.curve C + r • (K.curve C - K.curve A)) ∧
          ∀ u ∈ Icc b₁ b₂, ∀ w ∈ Icc c₁ c₂,
            if asc then A < u ∧ u < w ∧ w < D ∧ D < A+1
            else A < D ∧ D < w ∧ w < u ∧ u < A+1 := by
  obtain ⟨a,c,b,d,alt,rect⟩ := h
  obtain ⟨S,l,m,n,_,_,IA,ha,IB,hb,IC,hc,ID,hd,sa,sc,sb,sd,order⟩ :=
    separated_bands (K := K) alt.1 alt.2
  have bc : b ≠ c := alt.2.elim (fun h => h.2.1.ne) (fun h => h.2.2.1.ne')
  obtain ⟨b₁,b₂,c₁,c₂,asc,bn,bs,cn,cs,before⟩ := middle_intervals hb hc bc
  obtain ⟨U,hu,V,hv,F,sf,G,sg,ou,ov,su,sv,_,_,pair,noline,noplane⟩ :=
    rect IA ha _ cn _ bn ID hd
  refine ⟨S,m,n,b₁,b₂,c₁,c₂,U,V,asc,ou,⟨a,mem_of_mem_nhds hu⟩,
    ov,⟨c,mem_of_mem_nhds hv⟩,sv,noline,noplane,?_,fun t ht => sb t (bs ht),?_⟩
  · intro A hA t ht
    exact ⟨(sa A (su hA)).trans (sc t (cs ht)).1,(sc t (cs ht)).2⟩
  intro A hA C hC
  obtain ⟨f,g,B,_,D,hD,⟨_,v,_,_,_,eq⟩,_⟩ := pair A hA C hC
  refine ⟨enlarge_surrounds f sf,enlarge_surrounds g sg,D,sd D hD,⟨v,eq⟩,?_⟩
  intro u hU w hW
  have ord := order A (su hA) u (bs hU) w (cs hW) D hD
  have uw := before u hU w hW
  split at uw
  · rw [if_pos ‹asc = true›]
    exact ord.resolve_right (fun r => (not_lt_of_ge uw.le) r.2.2.1)
  · rw [if_neg ‹¬ asc = true›]
    exact ord.resolve_left (fun r => (not_lt_of_ge uw.le) r.2.1)

end Tame.Directions
