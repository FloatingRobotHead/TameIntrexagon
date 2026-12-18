module
public import FaceTests

/-!
# Orientation of a crossing segment

If a nonzero displacement in the plane of u and v lies in the second
plane, the ordered scalar triple product of the two normals and the
displacement has a sign determined by the coefficient of v and the
oriented edge u. The length factor below uses the Euclidean sum of
squares, independently of the choice of norm for the topology.
-/
@[expose] public section
namespace WeakSakuma.Position
noncomputable section

def cross3 (u v : R3) : R3 :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1 - u.1*v.2.2, u.1*v.2.1 - u.2.1*v.1)

def normSq (u : R3) : ℝ := u.1^2 + u.2.1^2 + u.2.2^2

theorem normSq_pos {u : R3} (ne : u ≠ 0) : 0 < normSq u := by
  by_contra! h
  unfold normSq at h
  have a : u.1^2 = 0 := by linarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2]
  have b : u.2.1^2 = 0 := by linarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2]
  have c : u.2.2^2 = 0 := by linarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2]
  exact ne (Prod.ext (sq_eq_zero_iff.mp a) (Prod.ext (sq_eq_zero_iff.mp b) (sq_eq_zero_iff.mp c)))

theorem cross3_swap (u v : R3) : cross3 v u = -cross3 u v := by
  apply Prod.ext
  · simp [cross3]; ring
  apply Prod.ext <;> simp [cross3] <;> ring

theorem cross3_cycle (a b c : R3) : cross3 (c-b) (a-b) = cross3 (b-a) (c-a) := by
  apply Prod.ext
  · simp [cross3]; ring
  apply Prod.ext <;> simp [cross3] <;> ring

private def dot3 (u v : R3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private theorem cross3_dot (u v a b w : R3) :
    vol (cross3 u v) (cross3 a b) w =
      vol a b u * dot3 v w - vol a b v * dot3 u w := by
  simp only [vol,cross3,dot3]
  ring

theorem cross3_motion (u v a b : R3) (r t : ℝ) (flat : vol a b (r • u + t • v) = 0) :
    t * vol (cross3 u v) (cross3 a b) (r • u + t • v) =
      vol a b u * normSq (r • u + t • v) := by
  have eq : r * vol a b u + t * vol a b v = 0 := by
    rw [← flat]
    simp only [vol,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have norm : normSq (r • u + t • v) =
      r * dot3 u (r • u + t • v) + t * dot3 v (r • u + t • v) := by
    simp only [normSq,dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [cross3_dot,norm]
  linear_combination -dot3 u (r • u + t • v) * eq

end
end WeakSakuma.Position
end
