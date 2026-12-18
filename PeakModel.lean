module
public import Pyramid

/-! # The cone on the square as a compact quotient -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

theorem cone_surj (p : Peak) : ∃ x t, conePoint x t = p := by
  have h : ‖p.val.2‖ ≤ p.val.1 := p.property.1
  have n : 0 ≤ p.val.1 := (norm_nonneg _).trans h
  let t : I := ⟨p.val.1,n,p.property.2⟩
  rcases n.eq_or_lt with e|pos
  · have eq : p.val.2 = 0 := norm_le_zero_iff.mp (h.trans_eq e.symm)
    refine ⟨⟨0,by simp⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
    change t.val • (0 : Plane) = p.val.2
    rw [smul_zero,eq]
  have ok : p.val.1⁻¹ • p.val.2 ∈ Metric.closedBall (0:Plane) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact h
  refine ⟨⟨_,ok⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
  exact smul_inv_smul₀ pos.ne' _

theorem cone_eq (x y : Box) (t s : I) :
    conePoint x t = conePoint y s ↔ t = s ∧ (t ≠ 0 → x = y) := by
  constructor
  · intro h
    have e : t = s := Subtype.ext (congrArg (fun z : Peak => z.val.1) h)
    subst s
    refine ⟨rfl,fun nz => Subtype.ext ?_⟩
    have ne : t.val ≠ 0 := fun eq => nz (Subtype.ext eq)
    have k : t.val • x.val = t.val • y.val := congrArg (fun z : Peak => z.val.2) h
    rw [← inv_smul_smul₀ ne x.val,k,inv_smul_smul₀ ne]
  rintro ⟨rfl,imp⟩
  by_cases e : t = 0
  · apply Subtype.ext
    rw [e]
    simp [conePoint]
  rw [imp e]

theorem cone_quotient : IsQuotientMap (fun p : Box × I => conePoint p.1 p.2) := by
  have c : Continuous (fun p : Box × I => conePoint p.1 p.2) :=
    (continuous_snd.subtype_val.prodMk
      (continuous_snd.subtype_val.smul continuous_fst.subtype_val)).subtype_mk _
  refine c.isClosedMap.isQuotientMap c (fun p => ?_)
  obtain ⟨x,t,e⟩ := cone_surj p
  exact ⟨(x,t),e⟩

instance peakCompact : CompactSpace Peak :=
  isCompact_univ_iff.mp (cone_quotient.surjective.range_eq ▸ isCompact_range cone_quotient.continuous)

end
end WeakSakuma
end
