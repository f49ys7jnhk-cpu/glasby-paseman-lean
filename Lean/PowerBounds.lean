import Moment

/-- Homogeneous Bernoulli inequality, with an explicit error allowance. -/
theorem bern (a b s t : ℤ) (p : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) (ht : 0 ≤ t) (h : (s-t)*a ≤ s*b) :
    (s-(p:ℤ)*t)*a^p ≤ s*b^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Int.natCast_succ,pow_succ,pow_succ]
    by_cases e : s-(p:ℤ)*t ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (pow_nonneg ha _) ha))
        (mul_nonneg hs.le (mul_nonneg (pow_nonneg hb _) hb))
    apply le_of_mul_le_mul_left _ hs
    have pos : 0 ≤ s-(p:ℤ)*t := by omega
    have err := mul_nonneg (mul_nonneg (Int.natCast_nonneg p) (sq_nonneg t)) (pow_nonneg ha (p+1))
    rw [pow_succ a p] at err
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg pos (pow_nonneg ha p)),
      mul_le_mul_of_nonneg_right ih (mul_nonneg hs.le hb),err]

theorem taylor (s : ℤ) (hs : 1 ≤ s) (p : ℕ) :
    2*s^2*(s-1)^p ≤ (2*s^2-2*p*s+(p:ℤ)*(p-1))*s^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := bern s (s-1) s 1 p (by omega) (by omega) (by omega) (by decide) (by nlinarith)
    rw [Int.natCast_succ, pow_succ (s-1) p, pow_succ s p]
    nlinarith only [mul_le_mul_of_nonneg_right ih (by omega : (0:ℤ) ≤ s),
      mul_le_mul_of_nonneg_left h (by omega : (0:ℤ) ≤ 2*s)]

theorem end_term (p r : ℕ) :
    let s := 2*((r:ℤ)+1)
    2*s^2*wgt p (3*r+1) (r+1) ≤
      (2*s^2-2*p*s+(p:ℤ)*(p-1))*2^p*wgt p (3*r+1) r := by
  let s := 2*((r:ℤ)+1)
  let a : ℤ := binom (3*r+1) r
  let b : ℤ := binom (3*r+1) (r+1)
  have e : b*((r:ℤ)+1) = a*(s-1) := by
    have h := Nat.choose_succ_right_eq (3*r+1) r
    rw [show 3*r+1-r = 2*r+1 by omega, ← binom_choose, ← binom_choose] at h
    unfold a b
    rw [show s-1 = 2*(r:ℤ)+1 by unfold s; omega]
    exact_mod_cast h
  have h := taylor s (by unfold s; omega) p
  have g := congrArg (fun z => z^p) (show b*s = 2*a*(s-1) by unfold s at *; nlinarith only [e])
  simp only [mul_pow] at g
  change 2*s^2*b^p ≤ (2*s^2-2*p*s+(p:ℤ)*(p-1))*2^p*a^p
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < s by unfold s; omega) p)
  have pos : 0 ≤ (2:ℤ)^p * a^p :=
    mul_nonneg (pow_nonneg (by decide) _) (pow_nonneg (Int.natCast_nonneg _) _)
  nlinarith only [mul_le_mul_of_nonneg_right h pos, congrArg (fun z => 2*s^2*z) g]
#print axioms end_term
