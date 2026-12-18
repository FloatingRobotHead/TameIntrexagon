module

public import FullSupport
public import GridRectangle
public import AlternatingArc

@[expose] public section

/-!
# Alternating quadrisecants with fixed transverse witnesses

For each of the two middle contacts choose an arbitrarily short neighborhood.
Finitely many times in each neighborhood suffice to witness strict excursions
on both sides of every plane through the secant. The same finite witnesses work
for a whole rectangle of alternating quadrisecants on the given knot.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

/-- Each oriented plane through the line has a witness strictly below it.
Applying the assertion to the negative functional gives the other side. -/
def Surrounds (K : Knot) (A C : ℝ) (I : Set ℝ) : Prop :=
  ∀ H : Space →L[ℝ] ℝ, ‖H‖ = 1 → H (K.curve A) = H (K.curve C) →
    ∃ t ∈ I, H (K.curve t) < H (K.curve A)

/-- Stability for fixed witnesses. No compactness assumption on their index set is needed. -/
theorem open_surrounds (K : Knot) (I : Set ℝ) :
    IsOpen {p : ℝ × ℝ | Surrounds K p.1 p.2 I} := by
  let E := Metric.sphere (0 : Space →L[ℝ] ℝ) 1
  letI : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let L (q : X) := q.2.val (K.curve q.1.1)
  let R (q : X) := q.2.val (K.curve q.1.2)
  have c : Continuous (fun q : X => q.2.val) := continuous_snd.subtype_val
  have cl : Continuous L := c.clm_apply (K.continuous.comp continuous_fst.fst)
  have cr : Continuous R := c.clm_apply (K.continuous.comp continuous_fst.snd)
  let Bad := {q : X | L q = R q} ∩ ⋂ t ∈ I, {q : X | L q ≤ q.2.val (K.curve t)}
  have cb : IsClosed Bad := (isClosed_eq cl cr).inter
    (isClosed_biInter fun t _ => isClosed_le cl (c.clm_apply continuous_const))
  have e : {p : ℝ × ℝ | Surrounds K p.1 p.2 I} = (Prod.fst '' Bad)ᶜ := by
    ext p
    constructor
    · rintro good ⟨⟨q,h⟩,⟨eq,no⟩,rfl⟩
      have hn : ‖h.val‖ = 1 := by simp [E]
      obtain ⟨t,ht,lt⟩ := good h.val hn eq
      exact (not_lt.mpr (mem_iInter₂.mp no t ht)) lt
    · intro no H hn eq
      by_contra! miss
      have he : H ∈ E := by simp [E,hn]
      exact no ⟨(p,⟨H,he⟩),⟨eq,mem_iInter₂.mpr miss⟩,rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace Bad cb).isOpen_compl

theorem Surrounds.finite {K : Knot} {A C : ℝ} {I : Set ℝ}
    (s : Surrounds K A C I) :
    ∃ F ⊆ I, F.Finite ∧ Surrounds K A C F := by
  let E := Metric.sphere (0 : Space →L[ℝ] ℝ) 1 ∩
    {H | H (K.curve A) = H (K.curve C)}
  have idc : Continuous (fun H : Space →L[ℝ] ℝ => H) := continuous_id
  have ce : IsCompact E := (isCompact_sphere _ _).inter_right
    (isClosed_eq (idc.clm_apply continuous_const) (idc.clm_apply continuous_const))
  let U (t : ℝ) := {H : Space →L[ℝ] ℝ | H (K.curve t) < H (K.curve A)}
  have ou (t) (_ : t ∈ I) : IsOpen (U t) :=
    isOpen_lt (idc.clm_apply continuous_const) (idc.clm_apply continuous_const)
  have cover : E ⊆ ⋃ t ∈ I, U t := by
    intro H h
    have hn : ‖H‖ = 1 := by simpa [Metric.mem_sphere] using h.1
    obtain ⟨t,ht,lt⟩ := s H hn h.2
    exact mem_biUnion ht lt
  obtain ⟨F,sub,fin,all⟩ := ce.elim_finite_subcover_image ou cover
  refine ⟨F,sub,fin,?_⟩
  intro H hn eq
  obtain ⟨t,ht,lt⟩ := mem_iUnion₂.mp (all ⟨by simpa [Metric.mem_sphere] using hn,eq⟩)
  exact ⟨t,ht,lt⟩

variable {τ w : ℝ} {K : Knot} {S : Set (FullBase τ)} {x : FullBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem FullFamily.surrounds (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) (i : Fin 6)
    {I : Set ℝ} (hi : I ∈ 𝓝 (orderedTimes hw hs x.1 x.2.1 x.2.2 i)) :
    Surrounds K (clock w x.1 0) (clock w x.1 2) I := by
  intro H hn eq
  have nz : H.toLinearMap ≠ 0 := by
    intro e
    have hz : H = 0 := ContinuousLinearMap.coe_injective e
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  have hEq := eq
  rw [clock_vertices,clock_vertices] at hEq
  have a (j) := K.activeImage_subset (axisLine_closed _ _) (R.active x hx j)
  have e := chord_line (a 0) (a 2)
    ((R.complete x hx).forget.completed.distinct.ne (by decide))
  have plane (j) : H.toLinearMap (vertices K w x.1 j) = H (K.curve (clock w x.1 0)) := by
    rw [clock_vertices]
    have inc := a j
    rw [← e] at inc
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp inc
    change H (vertices K w x.1 j) = _
    apply sub_eq_zero.mp
    rw [← map_sub,← hr,map_smul,map_sub,hEq,sub_self,smul_zero]
  have low := (R.both_signs hx reg H.toLinearMap _ nz plane i).1
  by_contra miss
  apply low
  filter_upwards [hi] with t ht ht'
  exact miss ⟨t,ht,ht'⟩


/-- All assertions concern the same curve. The outer quantifiers allow
one to choose the two middle arcs after seeing the reference configuration. -/
def SurroundedPairs (K : Knot) : Prop :=
  ∃ a c b d : ℝ, AlternatesAt K a c b d ∧
    ∀ IA ∈ 𝓝 a, ∀ IC ∈ 𝓝 c, ∀ IB ∈ 𝓝 b, ∀ ID ∈ 𝓝 d,
      ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 c, ∃ F ⊆ IC, ∃ G ⊆ IB,
        IsOpen U ∧ IsOpen V ∧ U ⊆ IA ∧ V ⊆ IC ∧ F.Finite ∧ G.Finite ∧
        (∀ A ∈ U, ∀ C ∈ V, Surrounds K A C F ∧ Surrounds K A C G ∧
          ∃ B ∈ IB, ∃ D ∈ ID, AlternatesAt K A C B D) ∧
        (∀ W ⊆ U ∪ V, IsOpen W → W.Nonempty → ∀ P n : Space,
          ¬ MapsTo K.curve W (axisLine P n)) ∧
        (∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
          ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ∀ d : ℝ, ¬ ∀ t ∈ W ∪ Z, H (K.curve t) = d)

theorem FullFamily.surrounded (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) : SurroundedPairs K := by
  obtain ⟨i,alt,lift⟩ := reg.fixed_hit_rectangle R hx
  let a := clock w x.1 0
  let c := clock w x.1 2
  refine ⟨a,c,hitTime x i,hitTime x (!i),alt,?_⟩
  intro IA ha IC hc IB hb ID hd
  have sC := R.surrounds hx reg 3 hc
  have sB : Surrounds K a c IB := by
    cases i
    · exact R.surrounds hx reg 2 hb
    · exact R.surrounds hx reg 5 hb
  obtain ⟨F,fc,ff,sf⟩ := sC.finite
  obtain ⟨G,gb,gf,sg⟩ := sB.finite
  let N := {y : FullBase τ | hitTime y i ∈ IB ∧ hitTime y (!i) ∈ ID}
  have nh : N ∈ 𝓝 x := by
    have h₁ : (fun y : FullBase τ => hitTime y i) ⁻¹' IB ∈ 𝓝 x := (hitTime_continuous i).continuousAt hb
    have h₂ : (fun y : FullBase τ => hitTime y (!i)) ⁻¹' ID ∈ 𝓝 x := (hitTime_continuous (!i)).continuousAt hd
    exact inter_mem h₁ h₂
  obtain ⟨U₀,hu,V₀,hv,all⟩ := lift N nh
  obtain ⟨P,hp,Q,hq,sub⟩ := (mem_nhds_prod_iff (x := a) (y := c)).mp
    (((open_surrounds K F).inter (open_surrounds K G)).mem_nhds ⟨sf,sg⟩)
  obtain ⟨U,su,ou,au⟩ := mem_nhds_iff.mp (inter_mem ha (inter_mem hu hp))
  obtain ⟨V,sv,ov,cv⟩ := mem_nhds_iff.mp (inter_mem hc (inter_mem hv hq))
  refine ⟨U,ou.mem_nhds au,V,ov.mem_nhds cv,F,fc,G,gb,ou,ov,
    fun _ h => (su h).1,fun _ h => (sv h).1,ff,gf,?_,?_⟩
  · intro A hA C hC
    obtain ⟨y,hy,_,_,a'⟩ := all A (su hA).2.1 C (sv hC).2.1
    obtain ⟨sf',sg'⟩ := sub (show (A,C) ∈ P ×ˢ Q from ⟨(su hA).2.2,(sv hC).2.2⟩)
    exact ⟨sf',sg',_,hy.1.1,_,hy.1.2,a'⟩
  · let p : FramePair := ⟨(0,2),by decide⟩
    apply R.project.rectangle p ⟨a,au⟩ ⟨c,cv⟩ ou ov
    rintro ⟨A,C⟩ ⟨hA,hC⟩
    obtain ⟨y,hy,ay,cy,_⟩ := all A (su hA).2.1 C (sv hC).2.1
    exact ⟨y.1,mem_image_of_mem Prod.fst hy.2,Prod.ext ay cy⟩

theorem OpenPairs.surrounding (h : OpenPairs K) : SurroundedPairs K := by
  obtain ⟨τ,w,hw,hs,S,R⟩ := h
  letI : Nonempty S := R.nonempty.to_subtype
  obtain ⟨x,reg⟩ := R.regular.nonempty
  exact R.surrounded x.property reg

end
end Tame.Ray.Box
