import PowerBounds
import Flanks

theorem step_bound (p r i : ℕ) (hi : i+1 ≤ r) :
    let s := 2*((r:ℤ)+1)
    let D := 3*((r:ℤ)-((i:ℤ)+1))+2
    let x := wgt p (3*r+1) i
    let y := wgt p (3*r+1) (i+1)
    (2:ℤ)^p*x ≤ y ∧ (s-p*D)*y ≤ s*2^p*x := by
  let a : ℤ := binom (3*r+1) (i+1)
  let b : ℤ := binom (3*r+1) i
  have h : 2*b ≤ a := by
    unfold a b
    exact_mod_cast next_double (3*r+1) i (by omega)
  have e : a*((i:ℤ)+1) = b*(3*(r:ℤ)+1-i) := by
    have t := Nat.choose_succ_right_eq (3*r+1) i
    rw [← binom_choose, ← binom_choose] at t
    have eq := congrArg (fun x : ℕ => (x:ℤ)) t
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega)] at eq
    unfold a b
    simpa using eq
  have pos : 0 ≤ b := Int.natCast_nonneg _
  have k := bern a (2*b) (2*((r:ℤ)+1)) (3*((r:ℤ)-((i:ℤ)+1))+2) p
    (by omega) (by omega) (by omega) (by omega)
    (by nlinarith only [e,mul_le_mul_of_nonneg_left h (by omega : 0 ≤ (r:ℤ)-(i+1))])
  rw [mul_pow, ← mul_assoc] at k
  constructor
  · rw [wgt,wgt, ← mul_pow]
    exact pow_le_pow_left₀ (by change 0 ≤ 2*b; omega) h p
  · exact k

/- Combine the geometric tail and its first moment into one induction. -/
theorem tail_prefix (p r i : ℕ) (hp : 4 ≤ p) (hi : i ≤ r) :
    let q := (2:ℤ)^p
    let s := 2*((r:ℤ)+1)
    let D := 3*((r:ℤ)-i)+2
    let X := (numer p (3*r+1) i : ℤ)
    let y := wgt p (3*r+1) i
    (q-1)*X ≤ q*y ∧
    s*q*(q-1)*y ≤ (s*(q-1)^2 + p*(D*(q-1)+3))*X := by
  have hq : (1:ℤ) ≤ 2^p := one_le_pow₀ (by decide)
  induction i with
  | zero =>
    simp only [numer, wgt, binom, Int.natCast_one, Int.natCast_zero, one_pow]
    have h : 2*((r:ℤ)+1) ≤ (p:ℤ)*(3*((r:ℤ)-0)+2) := by
      nlinarith only [mul_nonneg (show (0:ℤ) ≤ (p:ℤ)-4 by omega) (Int.natCast_nonneg r),
        show (4:ℤ) ≤ p by omega, Int.natCast_nonneg r]
    constructor
    · linarith
    · nlinarith only [mul_le_mul_of_nonneg_right h (by omega : 0 ≤ (2:ℤ)^p-1), Int.natCast_nonneg p]
  | succ i ih =>
    have a := step_bound p r i hi
    have b := ih (by omega)
    dsimp only at a b ⊢
    rw [numer.eq_2 p (3*r+1) i, Int.natCast_add, Int.natCast_pow, Int.natCast_succ]
    have c := le_trans b.1 a.1
    unfold wgt at *
    constructor
    · linarith only [c]
    · linarith only [b.2,mul_le_mul_of_nonneg_left a.2 (by omega : 0 ≤ (2:ℤ)^p-1),
        mul_le_mul_of_nonneg_left c (Int.natCast_nonneg p)]

theorem tail_sum (p r : ℕ) (hp : 4 ≤ p) :
    let q := (2:ℤ)^p
    let s := 2*((r:ℤ)+1)
    s*q*(q-1)*wgt p (3*r+1) r ≤
      (s*(q-1)^2 + p*(2*q+1))*(numer p (3*r+1) r : ℤ) := by
  dsimp only
  linarith only [(tail_prefix p r r hp (by omega)).2]
#print axioms tail_sum
