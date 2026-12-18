module

public import ArcContacts
public import ArcLift
public import ArcRealize

@[expose] public section

/-!
# Replacing an endpoint along a planar arc

Only the first and last contacts of [R,S] with the reference line
are tested. Their existence, and the choice of the side from which to
approach one of them, come from continuity. The zero set can contain
intervals and have arbitrarily many components.
-/
namespace Tame.Arc
open Set Filter Topology
noncomputable section

def Across (w r s t u v : ℝ) : Prop :=
  (w < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
  (v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < w ∧ w < v+1)

theorem Across.between {w r s t u v : ℝ} (h : Across w r s t u v) :
    r ≠ s ∧ t ∈ uIcc w u ∧ s ∈ uIcc w u ∧ uIoo r s ⊆ uIcc w u ∧
    ∀ z ∈ uIoo r s, Across w z s t u v := by
  rcases h with ⟨wr,rs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sr,rw,wv⟩
  · rw [uIoo_of_lt rs,uIcc_of_le (show w ≤ u by linarith)]
    exact ⟨rs.ne,⟨by linarith,tu.le⟩,⟨by linarith,by linarith⟩,
      fun i hi => ⟨(wr.trans hi.1).le,(hi.2.trans (st.trans tu)).le⟩,
      fun z hz => Or.inl ⟨wr.trans hz.1,hz.2,st,tu,uv,vw⟩⟩
  · rw [uIoo_comm r s,uIoo_of_lt sr,uIcc_of_ge (show u ≤ w by linarith)]
    exact ⟨sr.ne',⟨ut.le,by linarith⟩,⟨by linarith,by linarith⟩,
      fun i hi => ⟨((ut.trans ts).trans hi.1).le,(hi.2.trans rw).le⟩,
      fun z hz => Or.inr ⟨vu,ut,ts,hz.1,hz.2.trans rw,wv⟩⟩

def coord (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u t : ℝ) : ℝ :=
  L (K.curve t - K.curve u)

theorem coord_continuous (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u : ℝ) :
    Continuous (coord K L u) :=
  L.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)

/-- The two endpoints of the planar arc admit positive departures, and the
outside point V admits negative departures. Reversing the normal reverses
all three signs. F measures station and X measures the side of UV. -/
structure Ends (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d w u v : ℝ) : Prop where
  planar : ∀ i ∈ uIcc w u, H (K.curve i) = d
  planeV : H (K.curve v) = d
  posW : ∃ᶠ i in 𝓝 w, d < H (K.curve i)
  posU : ∃ᶠ i in 𝓝 u, d < H (K.curve i)
  negV : ∃ᶠ i in 𝓝 v, H (K.curve i) < d

/-- Extremal contacts on the line have stations strictly between U and
the crossing of ST. This condition does not require isolation of a zero. -/
def EndContacts (x f : ℝ → ℝ) (r s m : ℝ) : Prop :=
  ∀ z ∈ uIcc r s, x z = 0 →
    ((∀ i ∈ uIcc r z, i ≠ z → x i ≠ 0) ∨ (∀ i ∈ uIcc z s, i ≠ z → x i ≠ 0)) →
    0 < f z ∧ f z < m

theorem replacement {K : Knot} {H X F : Space →ₗ[ℝ] ℝ} {d w u v r s t m : ℝ}
    (ends : Ends K H d w u v) (ord : Across w r s t u v)
    (fv : coord K F u v = 1) (xv : coord K X u v = 0)
    (pr : 0 < coord K X u r) (ns : coord K X u s < 0)
    (pt : 0 < coord K X u t) (hm : m < 1)
    (st : (coord K F u t - m)*coord K X u s = (coord K F u s - m)*coord K X u t)
    (contact : EndContacts (coord K X u) (coord K F u) r s m) :
    HasTrefoilHexagon K := by
  let x := coord K X u
  let f := coord K F u
  let c := (f t-m)/x t
  have ct : f t - c*x t = m := by
    rw [show c = (f t-m)/x t from rfl,div_mul_cancel₀ _ pt.ne']
    ring
  have cs : f s - c*x s = m := by
    have e : c*x s = f s-m := by
      apply mul_right_cancel₀ pt.ne'
      change c*x s*x t = (f s-m)*x t
      rw [mul_right_comm,show c = (f t-m)/x t from rfl,div_mul_cancel₀ _ pt.ne']
      exact st
    rw [e]; ring
  obtain ⟨rs,ht,hs,sub,order⟩ := ord.between
  obtain ⟨z,hz,β,pb,b1,cx,hy,ym,sz,ap⟩ := contacts_unordered x f
    (coord_continuous K X u) (coord_continuous K F u) rs pr ns contact (f w) (x w) c
  have hu := ends.planar u right_mem_uIcc
  have hw := ends.planar w left_mem_uIcc
  have hn : H ≠ 0 := by
    intro zero
    obtain ⟨i,hi⟩ := ends.posU.exists
    rw [zero,LinearMap.zero_apply] at hu hi
    exact hi.ne hu.symm
  have hv : H (K.curve v - K.curve u) = 0 := by rw [map_sub,ends.planeV,hu,sub_self]
  have ht' : H (K.curve t - K.curve u) = 0 := by rw [map_sub,ends.planar t ht,hu,sub_self]
  obtain ⟨n,hn',xn,fn,sep⟩ := axes (X := X) (F := F) hn hv ht' xv pt fv
  obtain ⟨a,b,pa,nb,z',hz',hex⟩ := lifted (f := K.curve) (J := uIoo r s)
    K.continuous hz sep hu (ends.planar t ht) (ends.planar s hs)
    (ends.planar z (sub hz)) hw ends.planeV hn' fn xn fv xv pt ns ct cs sz
    hy ym hm pb b1 rfl cx ap
  exact realize (w := w) (z := z') (s := s) (t := t) (u := u) (v := v)
    (order z' hz') H d n hn' hw (ends.planar z' (sub hz')) (ends.planar s hs)
    (ends.planar t ht) hu ends.planeV ends.posW ends.posU ends.negV pa nb zero_lt_one
    (by simpa only [one_smul] using hex)

end
end Tame.Arc
