import RealTail
import RealDen

namespace RealPeaks

noncomputable def B (p : ℝ) : ℕ := ⌈p*(p-1)/(4*(1-3*p/(2^p-1)))⌉₊

theorem cutoff {p : ℝ} (hp : 4 ≤ p) {r : ℕ} (hr : B p ≤ r+1) :
    p*(p-1)*(2^p-1) ≤ 2*(2*((r:ℝ)+1))*(2^p-1-3*p) := by
  have e := qbig hp
  have g : 0 < (2:ℝ)^p-1 := by linarith
  have h : 0 < 4*(1-3*p/(2^p-1)) :=
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one g).mpr (by linarith)))
  unfold B at hr
  have b := (div_le_iff₀ h).mp (Nat.ceil_le.mp hr)
  rw [Nat.cast_add,Nat.cast_one] at b
  field_simp at b
  linarith only [b]

private theorem combine_bounds (p q s X a b : ℝ)
    (hp : 4 ≤ p) (hq : 1 < q) (hs : 0 < s) (hx : 0 < X)
    (cut : p*(p-1)*(q-1) ≤ 2*s*(q-1-3*p))
    (tail : s*q*(q-1)*a ≤ (s*(q-1)^2+p*(2*q+1))*X)
    (last : 2*s^2*b ≤ (2*s^2-2*p*s+p*(p-1))*q*a) :
    s*(X+b) < (s-(p-1))*q*X := by
  let T := 2*s^2-2*p*s+p*(p-1)
  have t : 0 ≤ T := by
    unfold T
    nlinarith only [sq_nonneg (2*s-p), mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p-2)]
  have u : T ≤ 2*s^2 := by
    have h : p*(p-1) ≤ 2*s := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < q-1)
      nlinarith only [cut, mul_pos hs (by linarith : 0 < p)]
    unfold T
    nlinarith only [h,mul_nonneg hs.le (by linarith : 0 ≤ p-1)]
  have g := mul_le_mul_of_nonneg_left tail t
  have j := mul_le_mul_of_nonneg_left last (mul_pos hs (by linarith : 0 < q-1)).le
  have k := mul_le_mul_of_nonneg_right u (mul_nonneg
    (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ 2*q+1)) hx.le)
  have l := mul_le_mul_of_nonneg_right cut (mul_pos (mul_pos hs (by linarith : 0 < q)) hx).le
  have z := mul_pos (mul_pos (mul_pos (mul_pos (by linarith : 0 < p)
    (by linarith : 0 < p-1)) hs) (by linarith : 0 < q-1)) hx
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*s^2*(q-1) from
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (by linarith))
  unfold T at g k
  linarith only [g,j,k,l,z]


theorem boundary_falls (p : ℝ) (hp : 4 ≤ p) (r : ℕ) (hr : B p ≤ r+1) :
    N p (3*r+1) (r+1)*D p r < N p (3*r+1) r*D p (r+1) := by
  let m := 3*r+1
  have q := qbig hp
  have h := combine_bounds p (2^p) (2*((r:ℝ)+1)) (N p m r) (W p m r)
    (W p m (r+1)) hp (by linarith) (by positivity) (np _ _ _) (cutoff hp hr)
    (by unfold m; linarith only [(tailPrefix p r r hp (by omega)).2]) (last p hp r)
  have d := (den_bounds p r hp).2
  have z : 0 < D p r := np p r r
  rw [N.eq_2 p (3*r+1) r]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*((r:ℝ)+1))
  unfold m at h
  linarith only [mul_lt_mul_of_pos_right h z, mul_le_mul_of_nonneg_right d (np p (3*r+1) r).le]
#print axioms boundary_falls
end RealPeaks
