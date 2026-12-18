module

public import MarkerOrder
public import MarkerPerturb
public import MarkerSigns

@[expose] public section

/-!
# A marker before or after the near contact

The positive marker stays fixed throughout. First choose a sufficiently
close negative point near Q, then vary just one of the four partners.
The permitted sign depends on which side of Q contains the marker.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

def MarkedOrder (b : Bool) (e m q f g t : ℝ) : Prop :=
  MarkerOrder e (if b then m else q) (if b then q else m) f g t

private theorem MarkedOrder.vary {b : Bool} {e m q f g t : ℝ} (h : MarkedOrder b e m q f g t) :
    ∀ᶠ q' in 𝓝 q, ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (e,f,g,t),
       MarkedOrder b p.1 m q' p.2.1 p.2.2.1 p.2.2.2 := by
  let pull := fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    (z.2.1,if b then m else z.1,if b then z.1 else m,z.2.2.1,z.2.2.2.1,z.2.2.2.2)
  have cp : Continuous pull := by cases b <;> simp only [pull, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have ev := (cp.tendsto (q,e,f,g,t)).eventually (MarkerOrder.stable h)
  rw [nhds_prod_eq] at ev
  exact ev.curry

theorem marker_contact {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d e m q f g t : ℝ} {b : Bool}
    (ord : MarkedOrder b e m q f g t)
    (mk : Marker (K.curve e) (K.curve q) (K.curve f) (K.curve g) (K.curve t))
    (span : Submodule.span ℝ {K.curve m-K.curve e,K.curve f-K.curve e,K.curve g-K.curve e}=⊤)
    (he : H (K.curve e) = d) (hq : H (K.curve q) = d) (hf : H (K.curve f) = d)
    (hg : H (K.curve g) = d) (ht : H (K.curve t) = d)
    (hm : d < H (K.curve m)) (nq : ∃ᶠ x in 𝓝 q, H (K.curve x) < d)
    (p : Partner b (fun x => H (K.curve x)) d e f g t) :
    HasTrefoilHexagon K := by
  have test := (K.continuous.tendsto q).eventually (marker_perturb mk span he hq hf hg ht hm)
  obtain ⟨x,hx,ready,order⟩ := (nq.and_eventually (test.and ord.vary)).exists
  let points := fun y : ℝ × ℝ × ℝ × ℝ =>
    (K.curve y.1,K.curve y.2.1,K.curve y.2.2.1,K.curve y.2.2.2)
  have cc := K.continuous
  have cont : Continuous points := by unfold points; fun_prop
  obtain ⟨y,⟨sign,one⟩,hex,ord'⟩ := ((p.frequency he hf hg ht).and_eventually
    (((cont.tendsto (e,f,g,t)).eventually (ready hx)).and order)).exists
  cases b
  · exact read_marker (K := K) (i := x) (j := m) ord' (hex.2 sign one)
  · exact read_marker (K := K) (i := m) (j := x) ord' (hex.1 sign one)

/-- In the coincident interval case the nearer hit Q is followed by a
positive marker, and E admits positive departures. -/
theorem near_hit {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d e m q f g t : ℝ}
    (ord : MarkerOrder e q m f g t)
    (mk : Marker (K.curve e) (K.curve q) (K.curve f) (K.curve g) (K.curve t))
    (span : Submodule.span ℝ {K.curve m-K.curve e,K.curve f-K.curve e,K.curve g-K.curve e}=⊤)
    (he : H (K.curve e) = d) (hq : H (K.curve q) = d) (hf : H (K.curve f) = d)
    (hg : H (K.curve g) = d) (ht : H (K.curve t) = d)
    (hm : d < H (K.curve m)) (nq : ∃ᶠ x in 𝓝 q, H (K.curve x) < d)
    (pe : ∃ᶠ x in 𝓝 e, d < H (K.curve x)) :
    HasTrefoilHexagon K :=
  marker_contact (b := false) (e := e) (m := m) (q := q) (f := f) (g := g) (t := t)
    ord mk span he hq hf hg ht hm nq (Or.inl pe)

end
end Tame.Triangle
