import Sequence
import Mathlib.Tactic.Linarith

/- Envelope for the Franel denominator, valid for every positive integral power. -/
theorem pair_upper (x y p : ℕ) : 2 * (x+y)^p ≤ 2^p * (x^p + y^p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : x^p*y+y^p*x ≤ x^p*x+y^p*y := by
      rcases le_total x y with h | h
      · nlinarith only [Nat.mul_le_mul_left (y-x) (Nat.pow_le_pow_left h p),
          congrArg (fun t => t * x^p) (Nat.sub_add_cancel h),
          congrArg (fun t => t * y^p) (Nat.sub_add_cancel h)]
      · nlinarith only [Nat.mul_le_mul_left (x-y) (Nat.pow_le_pow_left h p),
          congrArg (fun t => t * x^p) (Nat.sub_add_cancel h),
          congrArg (fun t => t * y^p) (Nat.sub_add_cancel h)]
    simp only [pow_succ]
    nlinarith only [Nat.mul_le_mul_right (x+y) ih, Nat.mul_le_mul_left (2^p) h]

theorem pair_lower (x y p : ℕ) (hp : 0 < p) : x^p + y^p ≤ (x+y)^p := by
  cases p with
  | zero => omega
  | succ n =>
    simp only [pow_succ]
    nlinarith only [Nat.mul_le_mul_right x (Nat.pow_le_pow_left (Nat.le_add_right x y) n),
      Nat.mul_le_mul_right y (Nat.pow_le_pow_left (Nat.le_add_left y x) n)]

theorem prefix_envelope (p r t : ℕ) (hp : 0 < p) :
    numer p r t + numer p r (t+1) ≤ numer p (r+1) (t+1) ∧
    2 * numer p (r+1) (t+1) ≤ 2^p * (numer p r t + numer p r (t+1)) := by
  have h : 2 ≤ 2^p := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hp
  induction t with
  | zero =>
    simp only [numer, binom]
    have a := pair_lower 1 (binom r 1) p hp
    have b := pair_upper 1 (binom r 1) p
    simp only [one_pow] at a b
    constructor <;> nlinarith only [a,b,h]
  | succ t ih =>
    rw [numer.eq_2 p r (t+1), numer.eq_2 p (r+1) (t+1), binom.eq_3 r (t+1)]
    have e := numer.eq_2 p r t
    have a := pair_lower (binom r (t+1)) (binom r (t+2)) p hp
    have b := pair_upper (binom r (t+1)) (binom r (t+2)) p
    constructor
    · nlinarith only [a,ih.1,e]
    · nlinarith only [b,ih.2,congrArg (fun z => 2^p*z) e]

theorem denom_bounds (p r : ℕ) (hp : 0 < p) :
    2 * denom p r ≤ denom p (r+1) ∧ denom p (r+1) ≤ 2^p * denom p r := by
  have a := prefix_envelope p r r hp
  rw [numer.eq_2 p r r, binom_choose, Nat.choose_eq_zero_of_lt (by omega : r < r+1),
      zero_pow (by omega : p ≠ 0), Nat.add_zero] at a
  unfold denom
  constructor <;> nlinarith only [a.1,a.2]
