import Moment

/- Telescoping the first moment. All calculations here take place in ℤ. -/
theorem partial_moment (p r k : ℕ) (hp : 4 ≤ p) :
    let n := (r:ℤ)+1
    let x := (numer p r k : ℤ)
    let y := (numer p (r+1) k : ℤ)
    2*n*2^p*(2*x - wgt p r k) ≤
      4*n*y + ((p:ℤ)-1)*2^p*(2*x - (2*(k:ℤ)+2-n)*wgt p r k) := by
  induction k with
  | zero =>
    simp only [numer, wgt, binom, Int.natCast_zero, Int.natCast_one, one_pow]
    have a : (0:ℤ) ≤ ((r:ℤ)+1) * 2^p := mul_nonneg (by omega) (pow_nonneg (by decide) _)
    nlinarith only [mul_nonneg (show (0:ℤ) ≤ (p:ℤ)-3 by omega) a,
      show (0:ℤ) ≤ (r:ℤ)+1 by omega]
  | succ k ih =>
    have h := cell_bound p r k
    dsimp only at ih h ⊢
    rw [numer.eq_2 p r k, numer.eq_2 p (r+1) k]
    simp only [wgt, Int.natCast_add, Int.natCast_pow, Int.natCast_succ] at ih h ⊢
    linarith only [ih,h]

theorem denominator_bound (p r : ℕ) (hp : 4 ≤ p) :
    (2*((r:ℤ)+1) - ((p:ℤ)-1))*2^p*(denom p r : ℤ) ≤
    2*((r:ℤ)+1)*(denom p (r+1) : ℤ) := by
  have a := partial_moment p r (r+1) hp
  dsimp only at a
  rw [numer.eq_2 p r r, binom_choose, Nat.choose_succ_self,
    zero_pow (by omega : p ≠ 0), Nat.add_zero] at a
  have b : wgt p r (r+1) = 0 := by
    rw [wgt, binom_choose, Nat.choose_succ_self, Int.natCast_zero, zero_pow (by omega : p ≠ 0)]
  rw [b] at a
  unfold denom
  linarith only [a]
#print axioms denominator_bound
