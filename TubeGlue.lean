module

public import TubeThin
public import TubeParam

@[expose] public section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

/- Gluing the edge prisms. Half-open edges define a function without
a seam convention. Closed edges prove continuity by compact descent. -/
variable {n : ℕ} [NeZero n] {v : Fin n → Space}

def label (n : ℕ) [NeZero n] (t : T) : Fin n × EdgeTime :=
  Classical.choose (show ∃ q : Fin n × EdgeTime, station q.1 q.2 = t by
    obtain ⟨i,s,e⟩ := station_surj (n:=n) t
    exact ⟨(i,s),e⟩)

theorem label_eq (i : Fin n) (s : EdgeTime) : label n (station i s) = (i,s) := by
  unfold label
  generalize_proofs H
  have h := station_unique (Classical.choose_spec H)
  exact Prod.ext h.1 h.2

def quotient (p : Fin n × Time × Metric.closedBall (0:Plane) 2) : ↥DoubleTube :=
  ⟨(station p.1 p.2.1,p.2.2), by
    change ‖p.2.2.val‖ ≤ 2
    simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.2.property⟩

theorem descend : IsQuotientMap (quotient (n:=n)) := by
  have c : Continuous (quotient (n:=n)) := by
    unfold quotient station
    have ci : Continuous (fun p : Fin n × Time × Metric.closedBall (0:Plane) 2 =>
        (p.1.val:ℝ)) :=
      (continuous_of_discreteTopology (f:=fun i : Fin n => (i.val:ℝ))).comp continuous_fst
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (AddCircle.continuous_mk' (1:ℝ)).comp ((ci.add
        (continuous_subtype_val.comp continuous_snd.fst)).div_const _)
    · fun_prop
  apply c.isClosedMap.isQuotientMap c
  rintro ⟨⟨t,p⟩,hp⟩
  obtain ⟨i,s,e⟩ := station_surj (n:=n) t
  have h : p ∈ Metric.closedBall (0:Plane) 2 := by
    change ‖p‖ ≤ 2 at hp
    simpa only [Metric.mem_closedBall,dist_zero_right] using hp
  exact ⟨(i,⟨s,s.property.1,s.property.2.le⟩,⟨p,h⟩),Subtype.ext (Prod.ext e rfl)⟩

namespace Framing
variable (D : Framing v) {r : ℝ}

def raw (r : ℝ) (x : Domain) : Space :=
  D.chart (label n x.1).1 ((label n x.1).2, (r/2) • x.2)

theorem raw_label (r : ℝ) (i : Fin n) (s : EdgeTime) (p : Plane) :
    D.raw r (station i s,p) = D.chart i (s,(r/2) • p) := by
  simp only [raw,label_eq i s]

theorem scale_le (hr : 0 < r) {p : Plane} (hp : ‖p‖ ≤ 2) : ‖(r/2) • p‖ ≤ r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
  nlinarith

theorem raw_closed (hr : 0 < r) (good : D.Valid r)
    (i : Fin n) (s : ℝ) (hs : s ∈ Icc 0 1) (p : Plane) (hp : ‖p‖ ≤ 2) :
    D.raw r (station i s,p) = D.chart i (s,(r/2) • p) := by
  rcases hs.2.eq_or_lt with e|lt
  · subst s
    rw [station_end, D.seam (good.1 _ (scale_le hr hp))]
    exact D.raw_label r _ ⟨0,by simp⟩ p
  · exact D.raw_label r _ ⟨s,hs.1,lt⟩ p

theorem continuous_raw (hr : 0 < r) (good : D.Valid r) :
    Continuous (DoubleTube.domRestrict (D.raw r)) := by
  rw [descend (n:=n) |>.continuous_iff]
  let f (q : Fin n × Time × Metric.closedBall (0:Plane) 2) :=
    D.chart q.1 (q.2.1,(r/2) • q.2.2.val)
  have e : DoubleTube.domRestrict (D.raw r) ∘ quotient (n:=n) = f := by
    funext q
    exact D.raw_closed hr good q.1 _ q.2.1.property _ (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using q.2.2.property)
  rw [e,continuous_iff_continuousAt]
  intro q
  have c : Continuous (fun p : Fin n × Time × Metric.closedBall (0:Plane) 2 =>
      D.chart q.1 (p.2.1,(r/2) • p.2.2.val)) := by fun_prop
  apply c.continuousAt.congr
  have h : ∀ᶠ p in 𝓝 q, p.1 = q.1 := continuous_fst.continuousAt.eventually
    ((isOpen_discrete ({q.1} : Set (Fin n))).mem_nhds (mem_singleton _))
  filter_upwards [h] with p hp
  simp only [f,hp]

theorem raw_injective (hr : 0 < r) (good : D.Valid r) : InjOn (D.raw r) DoubleTube := by
  rintro ⟨u,p⟩ hp ⟨t,q⟩ hq eq
  obtain ⟨i,s,rfl⟩ := station_surj (n:=n) u
  obtain ⟨j,l,rfl⟩ := station_surj (n:=n) t
  rw [D.raw_label,D.raw_label] at eq
  have e := good.2 i j s l _ _ (scale_le hr hp) (scale_le hr hq) eq
  subst j
  have keys := (D.chart i).injective eq
  have h : s = l := Subtype.ext (congrArg Prod.fst keys)
  have k : p = q := smul_right_injective Plane (by positivity : r/2 ≠ 0) (congrArg Prod.snd keys)
  rw [h,k]

theorem raw_open (hr : 0 < r) (good : D.Valid r) : IsOpen (D.raw r '' OpenDouble) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨t,p⟩,hp,rfl⟩
  change ‖p‖ < 2 at hp
  obtain ⟨i,s,rfl⟩ := station_surj (n:=n) t
  rw [D.raw_label]
  apply D.open_pieces good
  · intro j u q hu hq
    let w := (r/2)⁻¹ • q
    have hw : ‖w‖ < 2 := by
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (r/2)⁻¹),
        inv_mul_lt_iff₀ (by positivity : 0 < r/2)]
      linarith
    exact ⟨(station j u,w),hw,(D.raw_closed hr good j u hu w hw.le).trans
      (by rw [show (r/2) • w = q from smul_inv_smul₀ (by positivity) q])⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
    nlinarith

theorem raw_core (r : ℝ) : core (D.raw r) = range (polygonMap v) := by
  ext x
  constructor
  · rintro ⟨⟨t,p⟩,hp,rfl⟩
    change p = 0 at hp
    subst p
    obtain ⟨i,s,rfl⟩ := station_surj (n:=n) t
    rw [D.raw_label,smul_zero,D.center]
    exact ⟨(i,s),rfl⟩
  · rintro ⟨⟨i,s⟩,rfl⟩
    exact ⟨(station i s,0),rfl,by rw [D.raw_label,smul_zero,D.center]; rfl⟩

end Framing
end
end Tame.Tubular
