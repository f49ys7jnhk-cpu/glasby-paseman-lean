import TailSum
import Denominator
import Threshold

theorem cutoff_condition {p r : ℕ} (hp : 4 ≤ p) (hu : p ≤ 100)
    (hr : threshold p ≤ r+1) :
    (p:ℤ)*(p-1)*((2:ℤ)^p-1) ≤ 2*(2*((r:ℤ)+1))*((2:ℤ)^p-1-3*p) := by
  have a := ceiling_valid p hp hu
  have b := le_trans a.2.2.2 (Nat.mul_le_mul_right (divisorB p) hr)
  have c := a.1
  unfold divisorB at c b
  unfold dividendB at b
  have d : ((p*(p-1)*(2^p-1) : ℕ) : ℤ) ≤ (((r+1)*(4*(2^p-1-3*p)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr b
  have hp2 : 3*p ≤ 2^p - 1 := by omega
  have hp1 : 1 ≤ 2^p := by omega
  simp only [Int.natCast_mul, Int.natCast_sub hp2, Int.natCast_sub hp1,
    Int.natCast_sub (by omega : 1 ≤ p), Int.natCast_pow, Int.natCast_add,
    Int.natCast_one, Nat.cast_ofNat] at d
  linarith only [d]

private theorem combine_bounds (p q s X a b : ℤ)
    (hp : 4 ≤ p) (hq : 1 < q) (hs : 0 < s) (hx : 0 < X)
    (cut : p*(p-1)*(q-1) ≤ 2*s*(q-1-3*p))
    (tail : s*q*(q-1)*a ≤ (s*(q-1)^2+p*(2*q+1))*X)
    (last : 2*s^2*b ≤ (2*s^2-2*p*s+p*(p-1))*q*a) :
    s*(X+b) < (s-(p-1))*q*X := by
  let T := 2*s^2-2*p*s+p*(p-1)
  have t : 0 ≤ T := by
    unfold T
    nlinarith only [sq_nonneg (2*s-p), mul_nonneg (by omega : 0 ≤ p) (by omega : 0 ≤ p-2)]
  have u : T ≤ 2*s^2 := by
    have h : p*(p-1) ≤ 2*s := by
      apply le_of_mul_le_mul_right _ (by omega : 0 < q-1)
      nlinarith only [cut, mul_pos hs (by omega : 0 < p)]
    unfold T
    nlinarith only [h,mul_nonneg hs.le (by omega : 0 ≤ p-1)]
  have g := mul_le_mul_of_nonneg_left tail t
  have j := mul_le_mul_of_nonneg_left last (mul_pos hs (by omega : 0 < q-1)).le
  have k := mul_le_mul_of_nonneg_right u (mul_nonneg
    (mul_nonneg (by omega : 0 ≤ p) (by omega : 0 ≤ 2*q+1)) hx.le)
  have l := mul_le_mul_of_nonneg_right cut (mul_pos (mul_pos hs (by omega : 0 < q)) hx).le
  have z := mul_pos (mul_pos (mul_pos (mul_pos (by omega : 0 < p)
    (by omega : 0 < p-1)) hs) (by omega : 0 < q-1)) hx
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*s^2*(q-1) from
    mul_nonneg (mul_nonneg (by decide) (sq_nonneg s)) (by omega))
  unfold T at g k
  linarith only [g,j,k,l,z]

theorem analytic_fall {p r : ℕ} (hp : 4 ≤ p) (hu : p ≤ 100)
    (hr : threshold p ≤ r+1) : falls p (3*r+1) r := by
  let m := 3*r+1
  have pos (a b : ℕ) : 0 < (numer p a b : ℤ) := by
    rw [Int.natCast_pos, numer_sum]; exact sum_pos _ _ _
  have hq : (1:ℤ) < 2^p := by
    exact one_lt_pow₀ (by decide) (by omega)
  have h := combine_bounds p (2^p) (2*((r:ℤ)+1)) (numer p m r) (wgt p m r)
    (wgt p m (r+1)) (by omega) hq (by omega) (pos _ _)
    (cutoff_condition hp hu hr) (tail_sum p r hp) (end_term p r)
  have d := denominator_bound p r hp
  have z : 0 < (denom p r : ℤ) := pos r r
  have e : (numer p m (r+1) : ℤ) = (numer p m r : ℤ)+wgt p m (r+1) := by
    rw [numer.eq_2, Int.natCast_add, Int.natCast_pow]; rfl
  rw [← e] at h
  have f : (numer p m (r+1) : ℤ)*denom p r < (numer p m r : ℤ)*denom p (r+1) := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ 2*((r:ℤ)+1))
    linarith only [mul_lt_mul_of_pos_right h z, mul_le_mul_of_nonneg_right d (pos m r).le]
  unfold falls
  exact_mod_cast f
#print axioms analytic_fall
