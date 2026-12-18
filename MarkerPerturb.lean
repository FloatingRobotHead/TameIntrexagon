module

public import Tame.FiveContacts

@[expose] public section

/-!
# Perturbing a strict planar pentagon with a marker

First move Q below the plane, fixing the marker M above it. This makes
the signed coefficient at M strictly positive in the first row and leaves
it zero in the second. All required minors except the one decided by the
second-row sign are now strict. The other four vertices may approach from
weakly prescribed sides provided that at least one leaves the plane.
-/

namespace Tame.Triangle
open Filter Topology

def tailPos (v : Coeff) : Prop :=
  0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2

def markerCore (v d : Coeff) : Prop :=
  tailPos v ∧ tailPos d ∧ v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧
    v.2.1*d.2.2.2 > v.2.2.2*d.2.1 ∧ v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1

private def markerReady (v d : Coeff) : Prop :=
  markerCore v d ∧ 0 < v.1 ∧ v.1*d.2.1 > d.1*v.2.1 ∧
    v.1*d.2.2.1 > d.1*v.2.2.1 ∧ v.1*d.2.2.2 > d.1*v.2.2.2

theorem core_open : IsOpen {p : Coeff × Coeff | markerCore p.1 p.2} := by
  simp only [markerCore, tailPos, gt_iff_lt, Set.setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

private theorem ready_open : IsOpen {p : Coeff × Coeff | markerReady p.1 p.2} := by
  simp only [markerReady, gt_iff_lt, Set.setOf_and]
  exact core_open.inter (by
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop)

theorem nominal_core {a z w t l m : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hw : 0 < w) (ht : 0 < t) (hl : 0 < l) (hm : 0 < m) :
    markerCore (nomV a z w 0 t l m) (nomD a z w) := by
  simp only [markerCore, tailPos, nomV, nomD]
  refine ⟨⟨by positivity,by positivity,mul_pos ht ha⟩, ⟨hz,hw,ha⟩,
    sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩
  · convert mul_pos hl hw using 1
    ring
  · convert mul_pos (show 0 < l + m*(z/(z+w)) by positivity) ha using 1
    ring
  · convert mul_pos (show 0 < m*(w/(z+w)) by positivity) ha using 1
    ring

private theorem ready_of_height {v d : Coeff} (core : markerCore v d)
    (pos : 0 < v.1) (zero : d.1 = 0) : markerReady v d := by
  obtain ⟨dz,dw,da⟩ := core.2.1
  refine ⟨core,pos,?_⟩
  rw [zero,zero_mul,zero_mul,zero_mul]
  exact ⟨mul_pos pos dz,mul_pos pos dw,mul_pos pos da⟩

private theorem tip_pos {d : Coeff} {E F G T M s : ℝ} (hd : tailPos d)
    (hm : s < M)
    (val : T-s = -d.1*(M-s) + d.2.1*(G-s) + d.2.2.1*(F-s) - d.2.2.2*(E-s))
    (signs : E ≤ s ∧ s ≤ F ∧ s ≤ G ∧ T ≤ s)
    (diff : E ≠ s ∨ F ≠ s ∨ G ≠ s ∨ T ≠ s) : 0 < d.1 := by
  obtain ⟨dz,dw,da⟩ := hd
  obtain ⟨e,f,g,t⟩ := signs
  have eg := mul_nonneg dz.le (sub_nonneg.mpr g)
  have ef := mul_nonneg dw.le (sub_nonneg.mpr f)
  have ee := mul_nonpos_of_nonneg_of_nonpos da.le (sub_nonpos.mpr e)
  apply pos_of_mul_pos_left _ (sub_pos.mpr hm).le
  rcases diff with h|h|h|h
  · have u := mul_neg_of_pos_of_neg da (sub_neg.mpr (lt_of_le_of_ne e h))
    linarith only [val,u,eg,ef,t]
  · have u := mul_pos dw (sub_pos.mpr (lt_of_le_of_ne f (Ne.symm h)))
    linarith only [val,u,eg,ee,t]
  · have u := mul_pos dz (sub_pos.mpr (lt_of_le_of_ne g (Ne.symm h)))
    linarith only [val,u,ef,ee,t]
  · linarith only [val,eg,ef,ee,lt_of_le_of_ne t h]

private theorem tip_neg {d : Coeff} {E F G T M s : ℝ} (hd : tailPos d)
    (hm : s < M)
    (val : T-s = -d.1*(M-s) + d.2.1*(G-s) + d.2.2.1*(F-s) - d.2.2.2*(E-s))
    (signs : s ≤ E ∧ F ≤ s ∧ G ≤ s ∧ s ≤ T)
    (diff : E ≠ s ∨ F ≠ s ∨ G ≠ s ∨ T ≠ s) : d.1 < 0 := by
  let d' : Coeff := (-d.1,d.2)
  apply neg_pos.mp
  apply tip_pos (d := d') (E := 2*s-E) (F := 2*s-F) (G := 2*s-G)
    (T := 2*s-T) (M := M) (s := s) hd hm
  · dsimp only [d']
    linear_combination -val
  · obtain ⟨e,f,g,t⟩ := signs
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · contrapose! diff
    obtain ⟨e,f,g,t⟩ := diff
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩


theorem marker_perturb {E M Q F G T : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (mk : Marker E Q F G T) (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤)
    (he : H E = s) (_hq : H Q = s) (hf : H F = s) (hg : H G = s) (_ht : H T = s) (hm : s < H M) :
    ∀ᶠ Q' in 𝓝 Q, H Q' < s →
      ∀ᶠ p : Space × Space × Space × Space in 𝓝 (E,F,G,T),
        let E' := p.1
        let F' := p.2.1
        let G' := p.2.2.1
        let T' := p.2.2.2
        ((H E' ≤ s ∧ s ≤ H F' ∧ s ≤ H G' ∧ H T' ≤ s) →
          (H E' ≠ s ∨ H F' ≠ s ∨ H G' ≠ s ∨ H T' ≠ s) →
          TrefoilHexagon ![E',M,Q',F',G',T']) ∧
        ((s ≤ H E' ∧ H F' ≤ s ∧ H G' ≤ s ∧ s ≤ H T') →
          (H E' ≠ s ∨ H F' ≠ s ∨ H G' ≠ s ∨ H T' ≠ s) →
          TrefoilHexagon ![E',Q',M,F',G',T']) := by
  obtain ⟨eqv,eqd⟩ := nom_eq (C := 0) (t := mk.t) (l := mk.l) (m := mk.m)
    (V := Q) span mk.hz mk.hw mk.sumd (by simpa using mk.sumq) mk.tip (by simpa using mk.inside)
  have core : markerCore (coeff E M F G Q) (coeff E M F G T) := by
    rw [eqv,eqd]
    exact nominal_core mk.ha mk.hz mk.hw mk.ht mk.hl mk.hm
  have v₀ := tendsto_coeff span tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds (tendsto_id (x := 𝓝 Q))
  have close : ∀ᶠ Q' in 𝓝 Q, markerCore (coeff E M F G Q') (coeff E M F G T) :=
    (v₀.prodMk_nhds (tendsto_const_nhds (x := coeff E M F G T))) (core_open.mem_nhds core)
  filter_upwards [close] with Q' core' low
  have pos : 0 < (coeff E M F G Q').1 := by
    have val := value_of_point (A := E) (U := M) (W := F) (Z := G)
      H s (coeff_normal E M F G Q')
    rw [point_coeff span,he,hf,hg,sub_self,mul_zero,mul_zero,mul_zero,
      add_zero,add_zero,sub_zero] at val
    apply pos_of_mul_pos_left _ (sub_pos.mpr hm).le
    linarith only [val,low]
  have ready := ready_of_height core' pos (by rw [eqd]; rfl)
  have h := tendsto_id (x := 𝓝 (E,F,G,T))
  have ce := h.fst_nhds
  have cf := h.snd_nhds.fst_nhds
  have cg := h.snd_nhds.snd_nhds.fst_nhds
  have ct := h.snd_nhds.snd_nhds.snd_nhds
  have vv := tendsto_coeff span ce tendsto_const_nhds cf cg (tendsto_const_nhds (x := Q'))
  have dd := tendsto_coeff span ce tendsto_const_nhds cf cg ct
  have frame := ce.prodMk_nhds ((tendsto_const_nhds (x := M)).prodMk_nhds (cf.prodMk_nhds cg))
  have nearby : ∀ᶠ p : Space × Space × Space × Space in 𝓝 (E,F,G,T),
      markerReady (coeff p.1 M p.2.1 p.2.2.1 Q') (coeff p.1 M p.2.1 p.2.2.1 p.2.2.2) :=
    (vv.prodMk_nhds dd) (ready_open.mem_nhds ready)
  filter_upwards [frame.eventually (eventually_span span),nearby] with p sp ok
  let v := coeff p.1 M p.2.1 p.2.2.1 Q'
  let d := coeff p.1 M p.2.1 p.2.2.1 p.2.2.2
  have nv : Normal v := coeff_normal _ _ _ _ _
  have nd : Normal d := coeff_normal _ _ _ _ _
  have pv : point p.1 M p.2.1 p.2.2.1 v = Q' := point_coeff sp
  have pd : point p.1 M p.2.1 p.2.2.1 d = p.2.2.2 := point_coeff sp
  have val := value_of_point (A := p.1) (U := M) (W := p.2.1) (Z := p.2.2.1) H s nd
  rw [pd] at val
  obtain ⟨⟨vp,dp,minors⟩,u,extra⟩ := ok
  constructor
  · intro sides diff
    have sign := tip_pos (d := d) dp hm val sides diff
    exact coefficient_trefoil sp nv nd (direct_order u sign vp dp minors extra) pv.symm pd.symm
  · intro sides diff
    have sign := tip_neg (d := d) dp hm val sides diff
    exact swap_trefoil sp pv.symm pd.symm nv nd u.ne' (swap_order u sign vp dp minors)

end Tame.Triangle
