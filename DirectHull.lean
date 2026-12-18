module

public import Arbitrary

@[expose] public section
namespace Tame.Hull
open Set Filter Topology
theorem segment_transfer {K : Knot} {t : Fin 6 → ℝ}
    (ord : StrictMono t) (width : t 5 < t 0 + 1)
    {P Q : Space} (w : Witness (K.curve ∘ t) P Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ secondHull K := by
  rintro u ⟨lo,hi⟩ H ne
  apply transfer ord width
  apply w.2 H _ ne
  simp only [edge,map_add,map_smul,smul_eq_mul]
  have pos := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (H P - H Q))
  linarith only [pos]


theorem of_six_points {K : Knot} (h : HasTrefoilHexagon K) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5 < t 0 + 1 ∧ TrefoilHexagon (K.curve ∘ t) ∧
      ∃ P Q : Space, Witness (K.curve ∘ t) P Q ∧
        ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ secondHull K := by
  obtain ⟨t,o,m,tr⟩ := h
  obtain ⟨P,Q,w⟩ := Direct.arbitrary_hexagon tr
  have width : t 5 < t 0 + 1 := by linarith [(m 0).1,(m 5).2]
  exact ⟨t,o,width,tr,P,Q,w,segment_transfer o width w⟩

theorem from_statement (main : MainClaim) (K : Knot) (tame : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) : (secondHull K).Nonempty := by
  obtain ⟨_,_,_,_,P,Q,_,seg⟩ := of_six_points (main K tame ne)
  exact ⟨P,by simpa only [edge_zero] using seg 0 ⟨le_rfl,zero_le_one⟩⟩

#print axioms of_six_points
#print axioms from_statement
end Tame.Hull
namespace Tame.Hull
open Set

/-- Two separate excursions into one open half-space in a single period.
The middle contacts may coincide at a tangency, as may the outer contacts
after identifying the ends of a period. -/
def Excursions (g : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b ≤ c ∧ c < d ∧ d ≤ a+1 ∧
    g a = 0 ∧ g b = 0 ∧ g c = 0 ∧ g d = 0 ∧
    (∀ t ∈ Ioo a b, 0 < g t) ∧ (∀ t ∈ Ioo c d, 0 < g t)

private theorem isolate {g : ℝ → ℝ} (cg : Continuous g) {x y z : ℝ}
    (xy : x < y) (yz : y < z) (hx : g x ≤ 0) (hy : 0 < g y) (hz : g z ≤ 0) :
    ∃ a b, x ≤ a ∧ a < y ∧ y < b ∧ b ≤ z ∧ g a = 0 ∧ g b = 0 ∧
      ∀ t ∈ Ioo a b, 0 < g t := by
  have cl : IsClosed {t | g t = 0} := isClosed_eq cg continuous_const
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc xy.le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g x) (g y) from ⟨hx,hy.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' yz.le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g z) (g y) from ⟨hz,hy.le⟩)
  obtain ⟨a,⟨⟨xa,ay⟩,ea⟩,last⟩ := (isCompact_Icc.inter_right cl).exists_isGreatest
    (show (Icc x y ∩ {t | g t = 0}).Nonempty from ⟨l,hl,el⟩)
  obtain ⟨b,⟨⟨yb,bz⟩,eb⟩,first⟩ := (isCompact_Icc.inter_right cl).exists_isLeast
    (show (Icc y z ∩ {t | g t = 0}).Nonempty from ⟨r,hr,er⟩)
  change g a = 0 at ea
  change g b = 0 at eb
  refine ⟨a,b,xa,ay.lt_of_ne (by rintro rfl; exact hy.ne' ea),
    yb.lt_of_ne (by rintro rfl; exact hy.ne' eb),bz,ea,eb,?_⟩
  rintro t ⟨at',tb⟩
  by_contra! bad
  rcases le_total t y with le|le
  · obtain ⟨s,⟨ts,sy⟩,eq⟩ := intermediate_value_Icc le cg.continuousOn
      (show (0 : ℝ) ∈ Icc (g t) (g y) from ⟨bad,hy.le⟩)
    exact (at'.trans_le ts).not_ge (last ⟨⟨xa.trans (at'.le.trans ts),sy⟩,eq⟩)
  obtain ⟨s,⟨ys,st⟩,eq⟩ := intermediate_value_Icc' le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g t) (g y) from ⟨bad,hy.le⟩)
  exact (st.trans_lt tb).not_ge (first ⟨⟨ys,st.trans (tb.le.trans bz)⟩,eq⟩)

private theorem two {g : ℝ → ℝ} (cg : Continuous g) (per : Function.Periodic g 1)
    {a b c d : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a+1)
    (A : g a ≤ 0) (B : 0 < g b) (C : g c ≤ 0) (D : 0 < g d) : Excursions g := by
  obtain ⟨l,r,al,lb,br,rc,el,er,p⟩ := isolate cg ab bc A B C
  obtain ⟨u,v,cu,ud,dv,va,eu,ev,q⟩ := isolate cg cd da C D (by rwa [per a])
  exact ⟨l,r,u,v,lb.trans br,rc.trans cu,ud.trans dv,by linarith,el,er,eu,ev,p,q⟩

theorem actual_contacts {K : Knot} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (cuts : FourCuts K H s) :
    Excursions (fun t => H (K.curve t)-s) ∨ Excursions (fun t => s-H (K.curve t)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,da,w⟩ := cuts
  have cg := (H.continuous_of_finiteDimensional.comp K.continuous).sub (continuous_const (y:=s))
  have ch := (continuous_const (y:=s)).sub (H.continuous_of_finiteDimensional.comp K.continuous)
  have pg : Function.Periodic (fun t => H (K.curve t)-s) 1 := fun x => by simp only [K.periodic x]
  have ph : Function.Periodic (fun t => s-H (K.curve t)) 1 := fun x => by simp only [K.periodic x]
  have loop : a+1 < b+1 := by linarith
  rcases w with ⟨A,B,C,D⟩|⟨A,B,C,D⟩|⟨A,B,C,D⟩|⟨A,B,C,D⟩
  · exact Or.inl (two cg pg bc cd da loop B C D (by rwa [K.periodic a]))
  · right
    apply two ch ph ab bc cd da <;> simp only [Pi.sub_apply,Function.comp_apply] <;> linarith
  · right
    apply two ch ph bc cd da loop <;> simp only [Pi.sub_apply,Function.comp_apply,K.periodic a] <;> linarith
  · exact Or.inl (two cg pg ab bc cd da A B C D)
end Tame.Hull

namespace Tame.Hull
open Set

/-- An endpoint stated using actual zeros of every plane equation. -/
theorem second_hull_contacts (main : MainClaim) {K : Knot} (tame : IsTame K)
    (ne : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
        Excursions (fun t => H (K.curve t) - H (edge P Q u)) ∨
        Excursions (fun t => H (edge P Q u) - H (K.curve t)) := by
  obtain ⟨_,_,_,_,P,Q,w,seg⟩ := of_six_points (main K tame ne)
  exact ⟨P,Q,w.1,fun u hu H h => actual_contacts (seg u hu H h)⟩

#print axioms second_hull_contacts
end Tame.Hull
