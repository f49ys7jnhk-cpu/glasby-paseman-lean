import Bounds
import Finite

theorem next_double (m r : ℕ) (hm : 3*r+2 ≤ m) :
    2 * binom m r ≤ binom m (r+1) := by
  rw [binom_choose, binom_choose]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1)
  rw [Nat.choose_succ_right_eq]
  have h := Nat.mul_le_mul_left (m.choose r) (by omega : 2*(r+1) ≤ m-r)
  nlinarith only [h]

theorem numer_left (p m r : ℕ) (hm : 3*r+2 ≤ m) :
    2^p * numer p m r < numer p m (r+1) := by
  have a := Nat.pow_le_pow_left (next_double m r hm) p
  rw [Nat.mul_pow] at a
  rw [numer.eq_2 p m r]
  cases r with
  | zero =>
    simp only [numer, binom, one_pow, Nat.mul_one] at a ⊢
    omega
  | succ r =>
    have b := numer_left p m r (by omega)
    have c := congrArg (fun z => 2^p * z) (numer.eq_2 p m r)
    nlinarith only [a,b,c]
termination_by r

theorem left_rises (p m r : ℕ) (hp : 0 < p) (hr : r < center m) : grows p m r := by
  unfold center at hr
  have d : 0 < denom p r := by
    unfold denom
    rw [numer_sum]
    exact sum_pos p r r
  have a := Nat.mul_le_mul_left (numer p m r) (denom_bounds p r hp).2
  have b := Nat.mul_lt_mul_of_pos_right (numer_left p m r (by omega)) d
  unfold grows
  nlinarith only [a,b]

theorem right_falls (p m r : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (hr : m ≤ 2*r+1) :
    falls p m r := by
  have step : binom m (r+1) ≤ binom m r := by
    rw [binom_choose, binom_choose]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  have b : binom m (r+1)^p < numer p m r := by
    cases r with
    | zero => omega
    | succ r =>
      have d : 0 < numer p m r := by rw [numer_sum]; exact sum_pos _ _ _
      rw [numer.eq_2 p m r]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left step p) (by omega)
  have c : numer p m (r+1) < 2 * numer p m r := by rw [numer.eq_2 p m r]; omega
  have d : 0 < denom p r := by unfold denom; rw [numer_sum]; exact sum_pos _ _ _
  unfold falls
  nlinarith only [Nat.mul_lt_mul_of_pos_right c d,
    Nat.mul_le_mul_left (numer p m r) (denom_bounds p r hp).1]
#print axioms left_rises
#print axioms right_falls
