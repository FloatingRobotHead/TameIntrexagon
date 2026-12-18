module

public import Tame.Assembly

@[expose] public section

/-!
# A single reference model suffices

Use the reciprocals of the nominal stations and the three normalized
coordinates s/b, (ps+x)/b, y/b at each hit. The column inequalities are
linear in these variables. The interpolation allows unequal stations and
arbitrary perturbations satisfying the sector certificate.
-/

namespace Tame.Lift
open Model
noncomputable section

def ChamberEmbedding : Prop :=
  ∀ {p b d : ℝ} {v w : Point}, b ≠ 0 → d ≠ 0 →
    Sectors (changed p b d v w) →
    Function.Injective (polygonMap (fun i => modelSpaceVertex p v w (cyclicIndex i)))

namespace Chamber

def mix (t : Time) (x y : ℝ) := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mix_lt (t : Time) {a b c d : ℝ} (ac : a < c) (bd : b < d) :
    mix t a b < mix t c d := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|l
  · simpa [← e] using ac
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ac.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left bd l)

theorem mix_pos (t : Time) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mix t x y := by
  simpa [mix] using mix_lt t hx hy

def blend (t : Time) (f g : Fin 6 → ℝ × ℝ) (i : Fin 6) :=
  (mix t (f i).1 (g i).1, mix t (f i).2 (g i).2)

theorem blend_sec (t : Time) {f g : Fin 6 → ℝ × ℝ} (a : Sectors f) (b : Sectors g) :
    Sectors (blend t f g) := by
  constructor
  · exact mix_pos t a.Vx b.Vx
  · simp [blend, mix, a.Vy, b.Vy]
  · exact mix_pos t a.Uy b.Uy
  · convert mix_lt t a.U b.U using 1 <;> simp [blend, mix] <;> ring
  · convert mix_lt t a.Zlo b.Zlo using 1 <;> simp [blend, mix] <;> ring
  · exact mix_lt t a.Zhi b.Zhi
  · exact mix_lt t a.Wlo b.Wlo
  · convert mix_lt t a.Whi b.Whi using 1 <;> simp [blend, mix] <;> ring
  · exact mix_pos t a.Ax b.Ax
  · convert mix_lt t a.A b.A using 1 <;> simp [blend, mix] <;> ring
  · simp [blend, mix, a.Dx, b.Dx]
  · exact mix_pos t a.Dy b.Dy

abbrev Data := ℝ × Point

def encode (p b : ℝ) (v : Point) : Data :=
  (1 / b, v.1 / b, (p*v.1 + v.2.1) / b, v.2.2 / b)

def decode (p : ℝ) (u : Data) : Point :=
  (u.2.1 / u.1, (u.2.2.1 - p*u.2.1) / u.1, u.2.2.2 / u.1)

theorem decode_encode (p b : ℝ) (v : Point) (hb : b ≠ 0) :
    decode p (encode p b v) = v := by
  ext <;> simp only [decode, encode] <;> field_simp; ring

def cols (u z : Data) : Fin 6 → ℝ × ℝ
  | 0 => (u.1, 0)
  | 1 => ((u.2.1-u.1+u.2.2.2)/2, (z.2.1-z.1+z.2.2.2)/2)
  | 2 => (u.2.2.1, z.2.2.1)
  | 3 => (u.2.1-u.2.2.1, z.2.1-z.2.2.1)
  | 4 => ((u.2.1-u.1-u.2.2.2)/2, (z.2.1-z.1-z.2.2.2)/2)
  | 5 => (0,z.1)

theorem cols_encode (p : ℝ) {b d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (v w : Point) :
    cols (encode p b v) (encode p d w) = changed p b d v w := by
  funext i
  fin_cases i <;> ext <;> simp [cols,encode,changed] <;> field_simp <;> ring

theorem cols_decode (p : ℝ) {u z : Data} (hu : u.1 ≠ 0) (hz : z.1 ≠ 0) :
    cols u z = changed p (1/u.1) (1/z.1) (decode p u) (decode p z) := by
  funext i
  fin_cases i <;> ext <;> simp [cols,decode,changed] <;> field_simp <;> ring

def path (t : Time) (u z : Data) : Data :=
  (mix t u.1 z.1, mix t u.2.1 z.2.1, mix t u.2.2.1 z.2.2.1, mix t u.2.2.2 z.2.2.2)

theorem cols_path (t : Time) (u z u' z' : Data) :
    cols (path t u u') (path t z z') = blend t (cols u z) (cols u' z') := by
  funext i
  fin_cases i <;> ext <;> simp [cols,path,mix,blend] <;> ring

def hex (p : ℝ) (u z : Data) (i : Fin 6) :=
  modelSpaceVertex p (decode p u) (decode p z) (cyclicIndex i)

theorem cont_space : Continuous toSpace := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem cont_hex {p : Time → ℝ} {u z : Time → Data}
    (cp : Continuous p) (cu : Continuous u) (cz : Continuous z)
    (hu : ∀ t, (u t).1 ≠ 0) (hz : ∀ t, (z t).1 ≠ 0) :
    Continuous (fun t => hex (p t) (u t) (z t)) := by
  have du : Continuous (fun t => decode (p t) (u t)) := by
    unfold decode
    fun_prop (disch := exact hu)
  have dz : Continuous (fun t => decode (p t) (z t)) := by
    unfold decode
    fun_prop (disch := exact hz)
  apply continuous_pi
  intro i
  unfold hex modelSpaceVertex
  apply cont_space.comp
  cases h : cyclicIndex i using Fin.cases with
  | zero => exact du
  | succ j =>
    fin_cases j <;> first | exact dz | (simp [vertex]; (repeat' apply And.intro) <;> fun_prop)

theorem transfer (emb : ChamberEmbedding) (p q : ℝ) {u z u' z' : Data}
    (hu : 0 < u.1) (hz : 0 < z.1) (hu' : 0 < u'.1) (hz' : 0 < z'.1)
    (a : Sectors (cols u z)) (b : Sectors (cols u' z'))
    (ref : TrefoilHexagon (hex q u' z')) : TrefoilHexagon (hex p u z) := by
  let F := fun t => hex (mix t p q) (path t u u') (path t z z')
  have ru (t) : (path t u u').1 ≠ 0 := (mix_pos t hu hu').ne'
  have rz (t) : (path t z z').1 ≠ 0 := (mix_pos t hz hz').ne'
  have cf : Continuous F := by
    apply cont_hex _ _ _ ru rz <;> simp only [path, mix] <;> fun_prop
  have ef (t) : Function.Injective (polygonMap (F t)) := by
    have sec := blend_sec t a b
    rw [← cols_path, cols_decode (mix t p q) (ru t) (rz t)] at sec
    exact emb (one_div_ne_zero (ru t)) (one_div_ne_zero (rz t)) sec
  have e0 : F 0 = hex p u z := by simp [F,path,mix]
  have e1 : F 1 = hex q u' z' := by simp [F,path,mix]
  have iso := embedded_hexagon_path F cf ef
  rw [e0,e1] at iso
  obtain ⟨_,m,hm⟩ := ref
  exact ⟨e0 ▸ ef 0, m, iso.trans hm⟩

theorem hex_encode (p : ℝ) {b d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (v w : Point) :
    hex p (encode p b v) (encode p d w) =
      fun i => modelSpaceVertex p v w (cyclicIndex i) := by
  funext i
  rw [hex, decode_encode p b v hb, decode_encode p d w hd]

end Chamber
open Chamber

theorem chamber (emb : ChamberEmbedding)
    (ref : ModelTrefoil (1/2) (V (1/10) (1/20) 2) (D (1/10) (1/20) 2))
    {p b d : ℝ} {v w : Point} (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) : ModelTrefoil p v w := by
  have two : (0:ℝ) < 2 := by norm_num
  have cert : Sectors (changed (1/2) 2 2 (V (1/10) (1/20) 2) (D (1/10) (1/20) 2)) := by
    rw [changed_nominal _ _ _ _ _ two.ne' two.ne']
    apply sectors <;> norm_num
  unfold ModelTrefoil at ref ⊢
  rw [← hex_encode _ hb.ne' hd.ne']
  rw [← hex_encode _ two.ne' two.ne'] at ref
  rw [← cols_encode _ hb.ne' hd.ne'] at sec
  rw [← cols_encode _ two.ne' two.ne'] at cert
  exact transfer emb _ _ (one_div_pos.mpr hb) (one_div_pos.mpr hd)
    (one_div_pos.mpr two) (one_div_pos.mpr two) sec cert ref

end
end Tame.Lift
