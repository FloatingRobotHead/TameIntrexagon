module

public import FullArcOrder
public import CommonFar
public import CommonRestriction

@[expose] public section

/-! The lifted vertices in a marked record give the order and signs
of the arc replacement theorem with fixed endpoints in either direction. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b ε : ℝ} {rev : Bool} {m n k : ℕ} {z : (A.test m n k).S}

def LiftedRecord (A : ScaleArray K L) (E : PlaneEquation A.P) (a b : ℝ) (rev : Bool)
    (z : (A.test m n k).S) (r s t v : ℝ) : Prop :=
  let q := A.clock6 z
  let w := initialTime rev a b
  let u := finalTime rev a b
  Arc.Ends K E.H E.d w u v ∧ Arc.Across w r s t u v ∧
  K.curve r = K.curve (if rev then q 4 else q 3) ∧
  K.curve s = K.curve (if rev then q 3 else q 4) ∧
  K.curve t = K.curve (if rev then q 2 else q 5) ∧
  K.curve u = K.curve (if rev then q 0 else q 1) ∧
  K.curve v = K.curve (if rev then q 5 else q 2)

theorem Marked.lifted (h : Marked A E rev z) (same : A.I = A.J)
    (full : FullArc K A.P A.I E a b) :
    ∃ r s t v, LiftedRecord A E a b rev z r s t v := by
  let q := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono q := fit.order
  have len : q 5 < q 0 + 1 := fit.width
  have au := ord (by decide : (0:Fin 6) < 1)
  have uv := ord (by decide : (1:Fin 6) < 2)
  have vr := ord (by decide : (2:Fin 6) < 3)
  have rs := ord (by decide : (3:Fin 6) < 4)
  have st := ord (by decide : (4:Fin 6) < 5)
  cases rev
  · obtain ⟨hr,ia,hu,inc,out,on,neg⟩ := h.data same
    obtain ⟨r,s,t,v,ends,order,er,es,et,eu,ev⟩ := full.across (rev := false)
      (r := q 3-1) (s := q 4-1) (t := q 5-1) (u := q 1) (v := q 2) A.pin.left
      (by rw [K.periodic.sub_eq]; exact hr) (by rw [K.periodic.sub_eq]; exact ia)
      hu inc out on neg (by simp only [Bool.false_eq_true,↓reduceIte]; exact
        ⟨by linarith,by linarith,by linarith,uv,by linarith⟩)
    rw [K.periodic.sub_eq] at er es et
    exact ⟨r,s,t,v,ends,order,er,es,et,eu,ev⟩
  obtain ⟨hr,ia,hu,inc,out,on,neg⟩ := h.data same
  obtain ⟨r,s,t,v,ends,order,er,es,et,eu,ev⟩ := full.across (rev := true)
    (r := q 4) (s := q 3) (t := q 2) (u := q 0) (v := q 5-1) A.pin.left
    hr ia hu inc (by rw [K.periodic.sub_eq]; exact out) (by rw [K.periodic.sub_eq]; exact on)
    (by rw [K.periodic.sub_eq]; exact neg) ⟨by linarith,au.trans uv,vr,rs,by linarith⟩
  rw [K.periodic.sub_eq] at ev
  exact ⟨r,s,t,v,ends,order,er,es,et,eu,ev⟩

def FarRecord (A : ScaleArray K L) (E : PlaneEquation A.P) (a b ε : ℝ) (rev : Bool)
    (z : (A.test m n k).S) : Prop :=
  Marked A E rev z ∧ A.mark z (!rev) < A.mark z rev ∧
    (if rev then A.Resolved E (-1) 1 ε false 4 5 (A.projectFive z false 4 5)
      else A.Resolved E 1 (-1) ε true 0 1 (A.projectFive z true 0 1)) ∧
    ∃ r s t v, LiftedRecord A E a b rev z r s t v

def FarRows (A : ScaleArray K L) (E : PlaneEquation A.P) (a b : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ n, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∃ rev : Bool, (∀ z : (A.test m n k).S,
       (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
       Band K A.I (A.clock6 z) rev) ∧ ∃ z : (A.test m n k).S, FarRecord A E a b ε rev z

theorem far_rows (same : A.I = A.J) (no : ¬ HasTrefoilHexagon K)
    (full : FullArc K A.P A.I E a b)
    (tests : ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Test A E m n k) : FarRows A E a b := by
  filter_upwards [A.ready,tests] with m ready hm n ε he
  filter_upwards [hm n,far_recovery (ready.recovery no n) E he] with k pass all
  obtain ⟨rev,band,z,hz⟩ := pass
  obtain ⟨lt,re⟩ := all rev z hz
  exact ⟨rev,band,z,hz,lt,re,hz.lifted same full⟩

end
end Tame.Ray.Box.Common
