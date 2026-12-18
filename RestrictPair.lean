module

public import ReflectCone
public import ForcedSigns

@[expose] public section

/-! A restricted cone containing the displacement (1,-1) supplies two
ordered columns. The signs of both coefficients agree with the
prescribed restrictions, including when a restriction is zero. -/
namespace Tame.Ray.Box.ConeTest
open Set Split Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem sorted_cover {p q : Vertex → Prop} (h : TwoActive p q) :
    ∃ i j : Vertex, i < j ∧ Covers p q i j := by
  obtain ⟨i,j,ne,cover⟩ := h
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨i,j,lt,cover⟩
  exact ⟨j,i,gt,fun k hk => (cover k hk).symm⟩

theorem restricted_pair (reg : D.Regular) {P : Set Space} {E : PlaneEquation P}
    {z : D.S} {σ : Heights} (on : ∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs z.val) P)
    (hit : D.restrictedCone E z.val σ (1,-1)) :
    ∃ i j : Fin 6, i < j ∧ D.side E.H E.d z.val i (1*Model.orient i) ∧
      D.side E.H E.d z.val j (-1*Model.orient j) ∧
      0 ≤ σ i * Model.orient i ∧ 0 ≤ σ j * (-Model.orient j) := by
  obtain ⟨i,j,lt,cov⟩ := sorted_cover
    (cone_two_active E.plane on sp modelToCyclic modelToCyclic_injective)
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ (c := c) (fun k =>
    ⟨fun h => ((hc k).1 h).1,fun h => ((hc k).2 h).1⟩)] at eq
  obtain ⟨pi,pj⟩ := pair_signs (reg.real _ z.property).fit.sectors lt one_ne_zero eq
  have signed (k : Fin 6) (s : ℝ) (pos : 0 < s * c k) :
      D.side E.H E.d z.val k s ∧ 0 ≤ σ k * s := by
    rcases mul_pos_iff.mp pos with ⟨hs,hk⟩ | ⟨hs,hk⟩
    · obtain ⟨up,sp⟩ := (hc k).1 hk
      exact ⟨closure_mono (fun _ h => mul_pos hs h) up,mul_nonneg sp hs.le⟩
    obtain ⟨down,sn⟩ := (hc k).2 hk
    exact ⟨closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) down,
      mul_nonneg_of_nonpos_of_nonpos sn hs.le⟩
  obtain ⟨si,ci⟩ := signed i _ pi
  obtain ⟨sj,cj⟩ := signed j _ pj
  exact ⟨i,j,lt,si,sj,by simpa using ci,by simpa using cj⟩

end
end Tame.Ray.Box.ConeTest
