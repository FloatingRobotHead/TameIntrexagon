module

public import Tame.Statement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A coherently oriented frame for every embedded polygon

Choose one transverse vector outside the span of each consecutive pair of edges.
At a vertex the second transverse vector has prescribed signed volume with both
adjacent edges. On a straight run the two prescriptions agree because an
embedded polygon cannot double back. Thus the quotient of the transverse
vectors at the two ends of any edge is constant modulo its direction and the
common transverse vector.
-/
namespace Tame.Tubular
open Set Module Function
noncomputable section

private theorem pair_dense (x y : Space) : Dense (↑(Submodule.span ℝ {x,y}) : Set Space)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have low : Submodule.span ℝ {x, y} < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    have b := finrank_range_le_card (R := ℝ) ![x,y]
    rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at b
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact lt_of_le_of_lt b (by decide)
  exact low.ne (Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.mpr h))

private theorem common_transverse {n : ℕ} [NeZero n] (d : Fin n → Space) :
    ∃ u : Space, ∀ i, u ∉ Submodule.span ℝ {d i, d (i+1)} := by
  have h : Dense (⋂ i, (↑(Submodule.span ℝ {d i,d (i+1)}) : Set Space)ᶜ) :=
    dense_iInter_of_isOpen (fun i => (Submodule.closed_of_finiteDimensional _).isOpen_compl)
      (fun i => pair_dense _ _)
  obtain ⟨u,hu⟩ := h.nonempty
  exact ⟨u,mem_iInter.mp hu⟩

private def B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
private def vol (u x y : Space) : ℝ := B.det ![u,x,y]

private theorem nonzero_of_ind {u x y : Space} (hi : LinearIndependent ℝ ![u,x,y]) :
    vol u x y ≠ 0 := by
  have ht := hi.span_eq_top_of_card_eq_finrank (by simp)
  exact isUnit_iff_ne_zero.mp (B.is_basis_iff_det.mp ⟨hi,ht⟩)

private theorem vol_swap (u x y : Space) : vol u x y = - vol u y x := by
  have he : ![u,x,y] = ![u,y,x] ∘ Equiv.swap (1:Fin 3) 2 := by
    funext i
    fin_cases i <;> rfl
  unfold vol
  rw [he,B.det.map_swap _ (by decide : (1:Fin 3) ≠ 2)]

private theorem vol_same (u x : Space) : vol u x x = 0 :=
  B.det.map_eq_zero_of_eq (i:=1) (j:=2) ![u,x,x] rfl (by decide : (1:Fin 3) ≠ 2)

private theorem vol_last (u x : Space) : vol u x u = 0 :=
  B.det.map_eq_zero_of_eq (i:=0) (j:=2) ![u,x,u] rfl (by decide : (0:Fin 3) ≠ 2)

private theorem update_1 (u x y : Space) :
    update ![u,(0:Space),y] 1 x = ![u,x,y] := by
  funext i
  fin_cases i <;> simp [update]

private theorem vol_add (u x z y : Space) : vol u (x + z) y = vol u x y + vol u z y := by
  simpa only [vol,update_1] using B.det.map_update_add ![u,(0:Space),y] 1 x z

private theorem vol_scale (u : Space) (c : ℝ) (x y : Space) :
    vol u (c • x) y = c * vol u x y := by
  simpa only [vol,update_1,smul_eq_mul] using B.det.map_update_smul ![u,(0:Space),y] 1 c x

private theorem vol_add' (u x y z : Space) :
    vol u x (y + z) = vol u x y + vol u x z := by
  rw [vol_swap,vol_add,neg_add,← vol_swap,← vol_swap]

private theorem vol_scale' (u x : Space) (c : ℝ) (y : Space) :
    vol u x (c • y) = c * vol u x y := by
  rw [vol_swap,vol_scale,← mul_neg,← vol_swap]

private theorem single_normal {u x : Space} (hx : x ≠ 0)
    (hu : u ∉ Submodule.span ℝ {x}) : ∃ w : Space, vol u w x = ‖x‖ := by
  have hi : LinearIndependent ℝ ![u,x] :=
    linearIndependent_fin2.mpr ⟨hx, fun a h => hu (Submodule.mem_span_singleton.mpr ⟨a,h⟩)⟩
  obtain ⟨y,hy⟩ := (pair_dense u x).nonempty
  have hi' : LinearIndependent ℝ ![y,u,x] := hi.finCons (by
    rw [Matrix.range_cons_cons_empty]; exact hy)
  have nz := nonzero_of_ind hi'
  have he : ![u,y,x] = ![y,u,x] ∘ Equiv.swap (0:Fin 3) 1 := by
    funext i
    fin_cases i <;> rfl
  have n : vol u y x ≠ 0 := by
    unfold vol
    rw [he,B.det.map_swap _ (by decide : (0:Fin 3) ≠ 1)]
    exact neg_ne_zero.mpr nz
  exact ⟨(‖x‖ / vol u y x) • y, by rw [vol_scale,div_mul_cancel₀ _ n]⟩

private theorem corner {u x y : Space} (hx : x ≠ 0)
    (hu : u ∉ Submodule.span ℝ {x,y}) (straight : ∀ c : ℝ, c • x = y → 0 < c) :
    ∃ w, vol u w x = ‖x‖ ∧ vol u w y = ‖y‖ := by
  by_cases h : ∃ c : ℝ, c • x = y
  · obtain ⟨c,hc⟩ := h
    obtain ⟨w,hw⟩ := single_normal hx (u:=u) (fun hh => hu (Submodule.span_mono
      (by simp : ({x} : Set Space) ⊆ {x,y}) hh))
    refine ⟨w,hw,?_⟩
    have cp := straight c hc
    rw [← hc,vol_scale',hw,norm_smul,Real.norm_eq_abs,abs_of_pos cp]
  · have hi : LinearIndependent ℝ ![y,x] :=
      linearIndependent_fin2.mpr ⟨hx, fun c hc => h ⟨c,hc⟩⟩
    have hi' : LinearIndependent ℝ ![u,y,x] :=
      hi.finCons (by rw [Matrix.range_cons_cons_empty,Set.pair_comm]; exact hu)
    have nz := nonzero_of_ind hi'
    have nz' : vol u x y ≠ 0 := by rw [vol_swap]; exact neg_ne_zero.mpr nz
    refine ⟨(‖x‖ / vol u y x) • y + (‖y‖ / vol u x y) • x,?_,?_⟩
    · rw [vol_add,vol_scale,vol_scale,vol_same,mul_zero,add_zero,div_mul_cancel₀ _ nz]
    · rw [vol_add,vol_scale,vol_scale,vol_same,mul_zero,zero_add,div_mul_cancel₀ _ nz']

private theorem directed {n : ℕ} [NeZero n] {v : Fin n → Space}
    (hv : Injective (polygonMap v)) (hn : 3 ≤ n) :
    (∀ i, v (i+1) - v i ≠ 0) ∧
      (∀ i (c : ℝ), c • (v (i+1) - v i) = v (i+1+1) - v (i+1) → 0 < c) := by
  have one : (1:Fin n) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at h'
    omega
  have sep (i : Fin n) : i+1 ≠ i := fun h => one (add_left_cancel (h.trans (add_zero i).symm))
  have nv (i : Fin n) : v (i+1) - v i ≠ 0 :=
    sub_ne_zero.mpr (fun h => sep i (vertices_distinct hv h))
  refine ⟨nv, fun i c hc => ?_⟩
  rcases lt_trichotomy c 0 with neg | rfl | pos
  · let t : ℝ := 1/(1-c)
    have pos : 0 < 1-c := by linarith
    have ht : t ∈ Ico 0 1 := by
      unfold t
      exact ⟨by positivity, (div_lt_iff₀ pos).mpr (by linarith)⟩
    have eq : t-1 = t*c := by
      have ha : t * (1-c) = 1 := div_mul_cancel₀ _ pos.ne'
      linarith
    have h : polygonMap v (i,⟨t,ht⟩) = polygonMap v (i+1,⟨t,ht⟩) := by
      change edge (v i) (v (i+1)) t = edge (v (i+1)) (v (i+1+1)) t
      calc
        _ = v (i+1) + (t-1) • (v (i+1) - v i) := by unfold edge; module
        _ = v (i+1) + t • (v (i+1+1) - v (i+1)) := by rw [eq,mul_smul,hc]
        _ = _ := by unfold edge; module
    exact (sep i (congrArg Prod.fst (hv h).symm)).elim
  · exact (nv (i+1) (hc.symm.trans (zero_smul _ _))).elim
  · exact pos

private theorem edge_basis {u x w : Space} (hx : x ≠ 0) (hw : vol u w x = ‖x‖) :
    ∃ e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] Space,
      ∀ s y z : ℝ, e (s,y,z) = s • x + y • w + z • u := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] Space :=
    { toFun := fun p => p.1 • x + p.2.1 • w + p.2.2 • u
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add]; module
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        RingHom.id_apply]; module }
  have nz : vol u w x ≠ 0 := hw.trans_ne (norm_ne_zero_iff.mpr hx)
  have sp := (B.is_basis_iff_det (v:=![u,w,x])).mpr (isUnit_iff_ne_zero.mpr nz)
  have surj : Surjective L := by
    intro y
    have ym : y ∈ Submodule.span ℝ (range ![u,w,x]) := by rw [sp.2]; exact Submodule.mem_top
    rw [Matrix.range_cons,Matrix.range_cons_cons_empty,Set.singleton_union] at ym
    obtain ⟨a,z,hz,eq⟩ := Submodule.mem_span_insert.mp ym
    obtain ⟨b,c,he⟩ := Submodule.mem_span_pair.mp hz
    refine ⟨(c,b,a),?_⟩
    change c • x + b • w + a • u = y
    rw [eq,← he]
    abel
  have hinj : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod] : finrank ℝ (ℝ × ℝ × ℝ) = finrank ℝ Space)).mpr surj
  exact ⟨LinearEquiv.ofBijective L ⟨hinj,surj⟩,fun _ _ _ => rfl⟩

private theorem chart_coeff {u x w : Space} {e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] Space}
    (hw : vol u w x = ‖x‖) (he : ∀ s y z : ℝ, e (s,y,z) = s • x + y • w + z • u)
    (p : Space) :
    vol u w p = (e.symm p).1 * ‖x‖ ∧ vol u p x = (e.symm p).2.1 * ‖x‖ := by
  have form : p = (e.symm p).1 • x + (e.symm p).2.1 • w + (e.symm p).2.2 • u :=
    (e.apply_symm_apply p).symm.trans (he _ _ _)
  constructor
  · conv_lhs => rw [form]
    rw [vol_add',vol_add',vol_scale',vol_scale',vol_scale',vol_last,vol_same,hw]
    ring
  · conv_lhs => rw [form]
    rw [vol_add,vol_add,vol_scale,vol_scale,vol_scale,vol_same,hw,vol_swap u u x,vol_last]
    ring

/-- One vector is fixed globally. At each corner the incoming edge has
positive first coordinate in the outgoing basis. Along each edge the two
remaining transverse vectors differ by a combination of the edge and the
globally fixed vector. -/
theorem frames {n : ℕ} [NeZero n] {v : Fin n → Space} (hv : Function.Injective (polygonMap v))
    (hn : 3 ≤ n) :
    ∃ (u : Space) (w : Fin n → Space) (a b : Fin n → ℝ)
      (e : Fin n → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] Space),
      (∀ i (s y z : ℝ), e i (s, y, z) = s • (v (i+1) - v i) + y • w i + z • u) ∧
      (∀ i, w (i+1) = w i + a i • (v (i+1) - v i) + b i • u) ∧
      (∀ i, 0 < ((e (i+1)).symm (v (i+1) - v i)).1) := by
  let d (i : Fin n) := v (i+1) - v i
  obtain ⟨hne,hdir⟩ := directed hv hn
  obtain ⟨u,hu⟩ := common_transverse d
  choose W hw using fun i => corner (hne i) (hu i) (hdir i)
  let w (i : Fin n) := W (i-1)
  have incoming (i : Fin n) : vol u (w (i+1)) (d i) = ‖d i‖ := by
    simpa only [w,add_sub_cancel_right] using (hw i).1
  have own (i : Fin n) : vol u (w i) (d i) = ‖d i‖ := by
    simpa only [sub_add_cancel,w,d] using (hw (i-1)).2
  choose e he using fun i => edge_basis (hne i) (own i)
  let coord (i : Fin n) := (e i).symm (w (i+1))
  refine ⟨u,w,fun i => (coord i).1,fun i => (coord i).2.2,e,he,?_,?_⟩
  · intro i
    have sc : (coord i).2.1 * ‖d i‖ = ‖d i‖ :=
      (chart_coeff (own i) (he i) (w (i+1))).2.symm.trans (incoming i)
    have val : (coord i).2.1 = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr (hne i))
      (sc.trans (one_mul _).symm)
    have eq : w (i+1) = e i (coord i) := ((e i).apply_symm_apply _).symm
    rw [eq,show coord i = ((coord i).1, (coord i).2.1, (coord i).2.2) from rfl,
      he,val,one_smul,add_comm ((coord i).1 • _)]
  · intro i
    have pos : 0 < ((e (i+1)).symm (d i)).1 * ‖d (i+1)‖ :=
      ((chart_coeff (own (i+1)) (he (i+1)) (d i)).1.symm.trans (incoming i)).symm ▸
      (norm_pos_iff.mpr (hne i))
    exact pos_of_mul_pos_left pos (norm_nonneg _)

end
end Tame.Tubular

