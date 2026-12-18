module

public import SectionSeparate

@[expose] public section

/-!
# Five fitted contacts on one section

If both pairs of frame endpoints belong to one section component, then
one of the other two contacts belongs to it too. Cut at a point outside
the plane and use the interval between the two lifted anchor coordinates.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem fifth_contact (hits : UniformManyHits K) (eq : A.I = A.J)
    (n : ℕ) (z : (A.R n).S) (hz : (A.R n).base z ∈ connectedComponent (A.b n)) :
    let t := timesOf (A.R n).hw (A.R n).hs z.val
    K.curve (t 2) ∈ A.I ∨ K.curve (t 5) ∈ A.I := by
  intro t
  obtain ⟨E⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  have out : ∃ x, K.curve x ∉ A.P := by
    by_contra! sub
    exact hits.not_planar A.pin.span.1 (by rintro _ ⟨x,rfl⟩; exact sub x)
  obtain ⟨x,off⟩ := out
  obtain ⟨f,cf,coords⟩ := section_order A.pin.span.1 off
  have fit := ((A.control.marked n).reg.real z.val z.property).fit
  have on : ∀ i, K.curve (t i) ∈ A.P := ((A.pin.universal n E).1 z hz).1
  obtain ⟨conn,sub⟩ := A.pin.left.part
  let r (i : Fin 6) := f (K.curve (t i))
  have inside {i j k : Fin 6} (li : K.curve (t i) ∈ A.I) (lk : K.curve (t k) ∈ A.I)
      (lo : r i < r j) (hi : r j < r k) : K.curve (t j) ∈ A.I := by
    obtain ⟨y,hy,e⟩ := conn.intermediate_value li lk (cf.mono sub) ⟨lo.le,hi.le⟩
    obtain ⟨⟨v,rfl⟩,hv⟩ := sub hy
    have e' : K.curve v = K.curve (t j) := ((coords v hv).2.2.1).symm.trans
      ((congrArg K.curve e).trans (coords _ (on j)).2.2.1)
    exact e' ▸ hy
  obtain ⟨l,_,g,_⟩ := A.pin.ends n _ hz
  rw [← eq] at g
  have left : K.curve (t 0) ∈ A.I := l
  have right : K.curve (t 3) ∈ A.I := g
  have order := section_coord_order coords on fit.order fit.width
  rcases lt_trichotomy (r 0) (r 3) with lt|same|gt
  · obtain ⟨a,b,c⟩ := order.1 lt
    exact .inl (inside left right (a.trans b) c)
  · have e : K.curve (t 0) = K.curve (t 3) := ((coords _ (on 0)).2.2.1).symm.trans
      ((congrArg K.curve same).trans (coords _ (on 3)).2.2.1)
    exact (knot_distinct K (fit.order (by decide : (0:Fin 6)<3))
      ((fit.order (by decide : (3:Fin 6)<5)).trans fit.width) e).elim
  obtain ⟨a,b,c,_⟩ := order.2 gt
  exact .inr (inside right left (a.trans b) c)

theorem five_in_section (hits : UniformManyHits K) (eq : A.I = A.J) :
    ∃ t : Fin 6 → ℝ, HasFit K t ∧ K.curve (t 0) ∈ A.I ∧ K.curve (t 1) ∈ A.I ∧
      K.curve (t 3) ∈ A.I ∧ K.curve (t 4) ∈ A.I ∧
      (K.curve (t 2) ∈ A.I ∨ K.curve (t 5) ∈ A.I) := by
  obtain ⟨E⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  obtain ⟨z,hz,_⟩ := A.both 0 E 1 one_ne_zero
  obtain ⟨l,u,g,w⟩ := A.pin.ends 0 _ hz
  rw [← eq] at g w
  have fit := ((A.control.marked 0).reg.real z.val z.property).fit
  exact ⟨timesOf (A.R 0).hw (A.R 0).hs z.val,⟨_,_,_,_,_,fit⟩,
    l,u,g,w,A.fifth_contact hits eq 0 z hz⟩

end
end Tame.Ray.Box.ScaleArray
