module

public import MarkerContact
public import MarkerBalance
public import MarkerRates
public import MarkerIncrements

@[expose] public section

/-!
# The second marker test

A marker M above the plane can occur on either side of the near hit Q
in time. Keep M and Q fixed, and use two of the four other vertices.
The balanced rates put one coefficient at zero to first order. A small
change in the rates, preserving all prescribed signs, selects its sign
according to the order of M and Q.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

private theorem first_rate {E M F G Q : Space} {H : Space →ₗ[ℝ] ℝ}
    {s e f g q r : ℝ} {v : Coeff}
    (ev : point E M F G v = Q) (nv : Normal v)
    (hm : s < H M) (he : H E - s = r*e) (hf : H F - s = r*f)
    (hg : H G - s = r*g) (hq : H Q - s = r*q) :
    v.1 = r/(H M-s) * (rate e f g v - q) := by
  have h := value_of_point (A := E) (U := M) (W := F) (Z := G) H s nv
  rw [ev,he,hf,hg,hq] at h
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hm).ne']
  unfold rate
  linear_combination h

private theorem pair_rows {E M Q F G T : Space} {H : Space →ₗ[ℝ] ℝ}
    {s e f g t : ℝ} (before : Bool)
    (mk : Marker E Q F G T) (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤)
    (hm : s < H M) (hq : H Q = s)
    (near : ∀ᶠ p : Coeff × Coeff in 𝓝 (nomV mk.a mk.z mk.w 0 mk.t mk.l mk.m,nomD mk.a mk.z mk.w),
      ∀ ε : ℝ, 0 < ε → p.1.1 = ε * rate e f g p.1 →
        p.2.1 = ε * (rate e f g p.2 - t) → 0 < p.1.1 ∧
          (if before then Model.Ordered (cols p.1 p.2)
           else Model.Ordered (cols (swapV p.1) (swapD p.1 p.2)))) :
    ∀ᶠ p : Space × Space × Space × Space in 𝓝 (E,F,G,T),
      ∀ r : ℝ, 0 < r → H p.1 - s = r*e → H p.2.1 - s = r*f →
        H p.2.2.1 - s = r*g → H p.2.2.2 - s = r*t →
        TrefoilHexagon ![p.1,(if before then M else Q),(if before then Q else M),
          p.2.1,p.2.2.1,p.2.2.2] := by
  obtain ⟨eqv,eqd⟩ := nom_eq (C := 0) (t := mk.t) (l := mk.l) (m := mk.m)
    (V := Q) span mk.hz mk.hw mk.sumd (by simpa using mk.sumq) mk.tip (by simpa using mk.inside)
  have h := tendsto_id (x := 𝓝 (E,F,G,T))
  have vv := tendsto_coeff (V := Q) span h.fst_nhds tendsto_const_nhds
    h.snd_nhds.fst_nhds h.snd_nhds.snd_nhds.fst_nhds tendsto_const_nhds
  have dd := tendsto_coeff span h.fst_nhds tendsto_const_nhds
    h.snd_nhds.fst_nhds h.snd_nhds.snd_nhds.fst_nhds h.snd_nhds.snd_nhds.snd_nhds
  rw [eqv] at vv
  rw [eqd] at dd
  have fr := h.fst_nhds.prodMk_nhds ((tendsto_const_nhds (x := M)).prodMk_nhds
    (h.snd_nhds.fst_nhds.prodMk_nhds h.snd_nhds.snd_nhds.fst_nhds))
  filter_upwards [fr.eventually (eventually_span span),(vv.prodMk_nhds dd).eventually near]
    with p sp ord r hr he hf hg ht
  let v := coeff p.1 M p.2.1 p.2.2.1 Q
  let d := coeff p.1 M p.2.1 p.2.2.1 p.2.2.2
  have nv : Normal v := coeff_normal _ _ _ _ _
  have nd : Normal d := coeff_normal _ _ _ _ _
  have pv : point p.1 M p.2.1 p.2.2.1 v = Q := point_coeff sp
  have pd : point p.1 M p.2.1 p.2.2.1 d = p.2.2.2 := point_coeff sp
  have qi : H Q - s = r*0 := by rw [hq,sub_self,mul_zero]
  have ev := first_rate pv nv hm he hf hg qi
  rw [sub_zero] at ev
  have ed := first_rate pd nd hm he hf hg ht
  obtain ⟨pos,good⟩ := ord _ (div_pos hr (sub_pos.mpr hm)) ev ed
  cases before
  · exact swap_trefoil sp pv.symm pd.symm nv nd pos.ne' good
  · exact coefficient_trefoil sp nv nd good pv.symm pd.symm

theorem paired_marker {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d e m q f g t : ℝ} {b : Bool}
    (ord : MarkedOrder b e m q f g t)
    (mk : Marker (K.curve e) (K.curve q) (K.curve f) (K.curve g) (K.curve t))
    (span : Submodule.span ℝ {K.curve m-K.curve e,K.curve f-K.curve e,K.curve g-K.curve e}=⊤)
    (he : H (K.curve e) = d) (hq : H (K.curve q) = d) (hf : H (K.curve f) = d)
    (hg : H (K.curve g) = d) (ht : H (K.curve t) = d)
    (hm : d < H (K.curve m)) (p : Paired (fun x => H (K.curve x)) d e f g t) :
    HasTrefoilHexagon K := by
  obtain ⟨e₀,f₀,g₀,t₀,ae,af,ag,at',zero,good⟩ :=
    p.balance mk.ha mk.hz mk.hw mk.ht mk.hl mk.hm
  obtain ⟨E,F,G,T,avail,rates⟩ := rates_near (e := e₀) (f := f₀) (g := g₀) (u := t₀)
    mk.ha mk.hz mk.hw mk.ht mk.hl mk.hm zero good b
  let h := fun x => H (K.curve x)
  have ch : Continuous h := H.continuous_of_finiteDimensional.comp K.continuous
  obtain ⟨aE,aF,aG,aT⟩ := avail h d e f g t ae af ag at'
  let pts := fun y : ℝ × ℝ × ℝ × ℝ =>
    (K.curve y.1,K.curve y.2.1,K.curve y.2.2.1,K.curve y.2.2.2)
  have cc := K.continuous
  have cp : Continuous pts := by unfold pts; fun_prop
  have near := (cp.tendsto (e,f,g,t)).eventually (pair_rows b mk span hm hq rates)
  let P := fun (y : ℝ × ℝ × ℝ × ℝ) (_ : ℝ) =>
    TrefoilHexagon ![K.curve y.1,K.curve (if b then m else q),K.curve (if b then q else m),
      K.curve y.2.1,K.curve y.2.2.1,K.curve y.2.2.2]
  have use : ∀ᶠ y : ℝ × ℝ × ℝ × ℝ in 𝓝 (e,f,g,t), ∀ r : ℝ, 0 < r →
      h y.1 - d = r*E → h y.2.1 - d = r*F → h y.2.2.1 - d = r*G →
      h y.2.2.2 - d = r*T → P y r := by
    filter_upwards [near] with y hy r hr a b' c d'
    unfold P
    rw [apply_ite K.curve,apply_ite K.curve]
    exact hy r hr a b' c d'
  obtain ⟨y,_,o,tre⟩ := vary_four ch ord he hf hg ht aE aF aG aT P use
  exact read_marker (K := K) o tre

end
end Tame.Triangle
