module

public import GlobalVisit
public import JoinGaps
public import ShortArcs
public import SectionLift

@[expose] public section

/-! Two fixed intervals in a plane section for a connected family of frames.
The intervals may coincide. The bound for containing the whole intervening
arc is uniform in the choice of box and of frame. -/
namespace Tame.Ray.Box
open Set

def SectionInterval (K : Knot) (P I : Set Space) : Prop :=
  ∃ t : ℝ, K.curve t ∈ P ∧ I = K.curve '' connectedComponentIn (K.curve ⁻¹' P) t ∧
    I = connectedComponentIn (range K.curve ∩ P) (K.curve t) ∧ ¬ I.Subsingleton

private theorem color_interval {K : Knot} {τ : ℝ} (ht : 0 < τ)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (small : ∀ ε : ℝ, 0 < ε → ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
      vertices K w x ∈ B ∧ ∀ i, growth K hw hs x i < ε)
    (i : Bool) (j k : Fin 4)
    (left : ∀ w (x : FrameBase τ), vertices K w x j = K.curve (start x i))
    (right : ∀ w (x : FrameBase τ), vertices K w x k = K.curve (start x i + gap w x i)) :
    ∃ I : Set Space, SectionInterval K P I ∧ (∀ v ∈ B, v j ∈ I ∧ v k ∈ I) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
        vertices K w x ∈ B → growth K hw hs x i < ε →
        ∀ u ∈ Icc (start x i) (start x i + gap w x i), K.curve u ∈ I := by
  obtain ⟨w₀,hw₀,hs₀,x₀,h₀,_⟩ := small 1 one_pos
  let A := range K.curve ∩ P
  let p := vertices K w₀ x₀
  let D (a : Fin 4) := connectedComponentIn A (p a)
  -- Projection keeps each vertex in one connected component.
  have fixed (a : Fin 4) (v : FourPoints) (hv : v ∈ B) : v a ∈ D a := by
    have inside : (fun z : FourPoints => z a) '' B ⊆ A := by
      rintro _ ⟨z,hz,rfl⟩
      exact sub hz a
    have pc := conn.2.image (fun z => z a) (continuous_apply a).continuousOn
    exact pc.subset_connectedComponentIn (mem_image_of_mem _ h₀) inside (mem_image_of_mem _ hv)
  have a : p j ∈ A := sub h₀ j
  have b : p k ∈ A := sub h₀ k
  have bound (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
      gap w x i ∈ Icc (0 : ℝ) 1 := by
    have h := gap_mem hs x i
    exact ⟨hw.le.trans h.1,h.2.trans (sub_le_self _ hw.le)⟩
  -- Arbitrarily small increases rule out two distinct components.
  have same : D j = D k := by
    by_contra ne
    obtain ⟨ε,he,low⟩ := join_gaps hp a b ne
    obtain ⟨w,hw,hs,x,hx,tiny⟩ := small ε he
    have l := fixed j _ hx
    have r := fixed k _ hx
    rw [left] at l
    rw [right] at r
    exact (tiny i).not_ge
      (low (wz K hw hs x) _ (start_mem ht x i) _ (bound w hw hs x) l r)
  have endpoints (v : FourPoints) (hv : v ∈ B) : v j ∈ D j ∧ v k ∈ D j :=
    ⟨fixed j v hv,same.symm ▸ fixed k v hv⟩
  refine ⟨D j,?_,endpoints,?_⟩
  · have e : p j = K.curve (start x₀ i) := left w₀ x₀
    have mem : K.curve (start x₀ i) ∈ P := e ▸ a.2
    have eq : D j = connectedComponentIn A (K.curve (start x₀ i)) := by rw [← e]
    refine ⟨start x₀ i,mem,eq.trans (K.section_lift (listed_closed hp) mem),eq,?_⟩
    intro one
    have pair := endpoints _ h₀
    have h := one pair.1 pair.2
    rw [left,right] at h
    have g := gap_mem hs₀ x₀ i
    exact knot_distinct K (lt_add_of_pos_right _ (hw₀.trans_le g.1))
      (add_lt_add_right (g.2.trans_lt (sub_lt_self _ hw₀)) _) h
  obtain ⟨ε,he,arc⟩ := short_arcs hp a
  refine ⟨ε,he,?_⟩
  intro w hw hs x hx tiny
  obtain ⟨l,r⟩ := endpoints _ hx
  rw [left] at l
  rw [right] at r
  exact arc (wz K hw hs x) _ (start_mem ht x i) _ (bound w hw hs x) l r tiny

theorem two_intervals {K : Knot} {τ : ℝ} (ht : 0 < τ)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (small : ∀ ε : ℝ, 0 < ε → ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
      vertices K w x ∈ B ∧ ∀ i, growth K hw hs x i < ε) :
    ∃ I J : Set Space, SectionInterval K P I ∧ SectionInterval K P J ∧
      (∀ v ∈ B, v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
        vertices K w x ∈ B → ∀ i, growth K hw hs x i < ε →
        ∀ u ∈ Icc (start x i) (start x i + gap w x i), K.curve u ∈ (if i then J else I) := by
  obtain ⟨I,si,red,a,ha,arcI⟩ := color_interval ht hp sub conn small false 0 1
    (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨J,sj,blue,b,hb,arcJ⟩ := color_interval ht hp sub conn small true 2 3
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨I,J,si,sj,fun v hv => ⟨(red v hv).1,(red v hv).2,blue v hv⟩,
    min a b,lt_min ha hb,?_⟩
  intro w hw hs x hx i tiny
  cases i with
  | false => exact arcI w hw hs x hx (tiny.trans_le (min_le_left _ _))
  | true => exact arcJ w hw hs x hx (tiny.trans_le (min_le_right _ _))

end Tame.Ray.Box
