module

public import HeightCorollaries

@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct Hull
noncomputable section

/-- Moving the level slightly turns a glancing four-cut witness into four strict signs. -/
private lemma strictLevel {a b c d : ℝ} (w : Wave a b c d) :
    ∃ l h : ℝ, l < h ∧ ∀ s ∈ Ioo l h,
      (s<a ∧ b<s ∧ s<c ∧ d<s) ∨ (a<s ∧ s<b ∧ c<s ∧ s<d) := by
  rcases w with ⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩
  · exact ⟨0,min a c,lt_min a0 c0,fun _ hs => .inl ⟨hs.2.trans_le (min_le_left _ _),b0.trans_lt hs.1,hs.2.trans_le (min_le_right _ _),d0.trans_lt hs.1⟩⟩
  · exact ⟨max b d,0,max_lt b0 d0,fun _ hs => .inl ⟨hs.2.trans_le a0,(le_max_left _ _).trans_lt hs.1,hs.2.trans_le c0,(le_max_right _ _).trans_lt hs.1⟩⟩
  · exact ⟨max a c,0,max_lt a0 c0,fun _ hs => .inr ⟨(le_max_left _ _).trans_lt hs.1,hs.2.trans_le b0,(le_max_right _ _).trans_lt hs.1,hs.2.trans_le d0⟩⟩
  exact ⟨0,min b d,lt_min b0 d0,fun _ hs => .inr ⟨a0.trans_lt hs.1,hs.2.trans_le (min_le_left _ _),c0.trans_lt hs.1,hs.2.trans_le (min_le_right _ _)⟩⟩

/-- Every direction admits an open interval of levels crossed on four separate arcs. -/
theorem milnor_four_cuts_every_direction (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve))
    (H : Form) (ne : H≠0) :
    ∃ a b c d l h : ℝ, a<b ∧ b<c ∧ c<d ∧ d<a+1 ∧ l<h ∧ ∀ s ∈ Ioo l h,
      (s<H (K.curve a) ∧ H (K.curve b)<s ∧ s<H (K.curve c) ∧ H (K.curve d)<s) ∨
      (H (K.curve a)<s ∧ s<H (K.curve b) ∧ H (K.curve c)<s ∧ s<H (K.curve d)) := by
  obtain ⟨P,hp⟩ := second_hull K ta kn
  obtain ⟨a,b,c,d,ab,bc,cd,da,w⟩ := hp H ne
  obtain ⟨l,h,lt,test⟩ := strictLevel w
  refine ⟨a,b,c,d,l+H P,h+H P,ab,bc,cd,da,by linarith,?_⟩
  intro s hs
  rcases test (s-H P) ⟨by linarith [hs.1],by linarith [hs.2]⟩ with ⟨p,q,r,t⟩|⟨p,q,r,t⟩
  · left; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  right; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Hull monotonicity under a surjective linear projection, including all plane projections. -/
theorem project_second_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Knot}
    {P : Space} (hp : P ∈ secondHull K) (L : Space →ₗ[ℝ] E) (onto : Function.Surjective L)
    (H : E →ₗ[ℝ] ℝ) (ne : H≠0) :
    ∃ a b c d : ℝ, a<b ∧ b<c ∧ c<d ∧ d<a+1 ∧
      Wave (H (L (K.curve a))-H (L P)) (H (L (K.curve b))-H (L P))
        (H (L (K.curve c))-H (L P)) (H (L (K.curve d))-H (L P)) := by
  apply hp (H.comp L)
  intro e
  apply ne
  ext x
  obtain ⟨y,rfl⟩ := onto x
  exact LinearMap.congr_fun e y
end
end Tame.ClassicalKnots
