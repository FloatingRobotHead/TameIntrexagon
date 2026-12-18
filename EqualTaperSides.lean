module

public import EqualTaperWindow

@[expose] public section

/-! Reading the prescribed signs on any lift of the same endpoint. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r : ℝ} {I : Set Space} {f : Space → ℝ}

theorem taper_sides (la : l < a) (br : b < r) (rl : r < l+1)
    (eq : I = K.curve '' Icc a b)
    (lo : ∀ s ∈ Icc l b, 0 ≤ f (K.curve s)) (hi : ∀ s ∈ Icc a r, f (K.curve s) ≤ 0) :
    (∀ {t}, (∃ s > t, ∀ u ∈ Icc t s, K.curve u ∈ I) → ∀ᶠ v in 𝓝 t, 0 ≤ f (K.curve v)) ∧
    (∀ {t}, (∃ s < t, ∀ u ∈ Icc s t, K.curve u ∈ I) → ∀ᶠ v in 𝓝 t, f (K.curve v) ≤ 0) := by
  have uniq {x : ℝ} (hx : x ∈ Icc l r) (mem : K.curve x ∈ I) : x ∈ Icc a b := by
    rw [eq] at mem
    obtain ⟨y,⟨ay,yb⟩,e⟩ := mem
    rcases lt_trichotomy x y with lt|e|gt
    · exact (knot_distinct K lt (by linarith [hx.1]) e.symm).elim
    · exact e.symm ▸ And.intro ay yb
    exact (knot_distinct K gt (by linarith [hx.2]) e).elim
  have shift {x t : ℝ} (e : K.curve x = K.curve t) (v : ℝ) :
      K.curve (x+(v-t)) = K.curve v := by
    rw [taper_translate e,add_sub_cancel]
  constructor
  · rintro t ⟨s,ts,arc⟩
    have mem := arc t (left_mem_Icc.mpr ts.le)
    rw [eq] at mem
    obtain ⟨x,⟨ax,xb⟩,e⟩ := mem
    have lt : x < b := by
      obtain ⟨v,tv,vs⟩ := exists_between (lt_min ts (show t < r-x+t by linarith))
      have hv := (lt_min_iff.mp vs)
      have j := uniq (show x+(v-t) ∈ Icc l r from ⟨by linarith,by linarith [hv.2]⟩)
        (by rw [shift e]; exact arc _ ⟨tv.le,hv.1.le⟩)
      linarith [j.2]
    filter_upwards [Ioo_mem_nhds (show l-x+t < t by linarith) (show t < b-x+t by linarith)]
      with v hv
    rw [← shift e v]
    exact lo _ ⟨by linarith [hv.1],by linarith [hv.2]⟩
  rintro t ⟨s,st,arc⟩
  have mem := arc t (right_mem_Icc.mpr st.le)
  rw [eq] at mem
  obtain ⟨x,⟨ax,xb⟩,e⟩ := mem
  have lt : a < x := by
    obtain ⟨v,sv,vt⟩ := exists_between (max_lt st (show l-x+t < t by linarith))
    have hv := max_lt_iff.mp sv
    have j := uniq (show x+(v-t) ∈ Icc l r from ⟨by linarith [hv.2],by linarith⟩)
      (by rw [shift e]; exact arc _ ⟨hv.1.le,vt.le⟩)
    linarith [j.1]
  filter_upwards [Ioo_mem_nhds (show a-x+t < t by linarith) (show t < r-x+t by linarith)]
    with v hv
  rw [← shift e v]
  exact hi _ ⟨by linarith [hv.1],by linarith [hv.2]⟩

end
end Tame.Ray.Box.Common
