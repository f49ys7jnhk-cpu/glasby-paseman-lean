import Bounds
import Mathlib.Tactic.Ring

/- Integral-power version of the symmetric moment inequality.
   x and y are twice the two entries immediately above the given Pascal cell.
   Their mean is z. The real-power proof in RealCalculus uses differentiation. -/
private theorem moment_aux (x y n t z : ℤ) (p : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) (hz : 0 ≤ z)
    (u : n*x = (n+t)*z) (v : n*y = (n-t)*z) :
    0 ≤ t*(x^p-y^p) ∧
    n*t*(x^p-y^p) ≤ (p:ℤ)*t^2*(x^p+y^p) ∧
    (2*n+t)*x^p + (2*n-t)*y^p ≤ 4*n*z^p + (p:ℤ)*t*(x^p-y^p) := by
  induction p with
  | zero => simp; linarith
  | succ p ih =>
    have h : 0 ≤ x^p+y^p := add_nonneg (pow_nonneg hx _) (pow_nonneg hy _)
    have a : n*(x^(p+1)+y^(p+1)) = z*(n*(x^p+y^p)+t*(x^p-y^p)) := by
      rw [pow_succ,pow_succ]
      nlinarith only [congrArg (fun s => s*x^p) u, congrArg (fun s => s*y^p) v]
    have b : n*(x^(p+1)-y^(p+1)) = z*(n*(x^p-y^p)+t*(x^p+y^p)) := by
      rw [pow_succ,pow_succ]
      nlinarith only [congrArg (fun s => s*x^p) u, congrArg (fun s => s*y^p) v]
    rw [Int.natCast_succ]
    have tt := sq_nonneg t
    refine ⟨?_,?_,?_⟩
    · apply le_of_mul_le_mul_left _ hn
      nlinarith only [congrArg (fun s => t*s) b, mul_nonneg hz
        (add_nonneg (mul_nonneg hn.le ih.1) (mul_nonneg tt h))]
    · apply le_of_mul_le_mul_left _ hn
      have hp : 0 ≤ (p:ℤ)+1 := by omega
      nlinarith only [congrArg (fun s => n*t*s) b, congrArg (fun s => ((p:ℤ)+1)*t^2*s) a,
        mul_le_mul_of_nonneg_left ih.2.1 (mul_nonneg hn.le hz),
        mul_nonneg (mul_nonneg (mul_nonneg hp tt) hz) ih.1]
    · apply le_of_mul_le_mul_left _ hn
      rw [pow_succ z]
      nlinarith only [congrArg (fun s => 2*n*s) a, congrArg (fun s => (p:ℤ)*t*s) b,
        mul_le_mul_of_nonneg_left ih.2.2 (mul_nonneg hn.le hz),
        mul_le_mul_of_nonneg_left ih.2.1 hz]

def wgt (p r i : ℕ) : ℤ := (binom r i : ℤ)^p

theorem cell_bound (p r i : ℕ) :
    let n : ℤ := (r:ℤ)+1
    let t : ℤ := 2*((i:ℤ)+1)-n
    2*n * (2:ℤ)^p * (wgt p r i + wgt p r (i+1)) ≤
      4*n*wgt p (r+1) (i+1) + ((p:ℤ)-1)*2^p*t*(wgt p r i - wgt p r (i+1)) := by
  let a : ℤ := binom r i
  let b : ℤ := binom r (i+1)
  let n : ℤ := (r:ℤ)+1
  let t : ℤ := 2*((i:ℤ)+1)-n
  have u : n*a = ((i:ℤ)+1)*(a+b) := by
    have eq := Nat.add_one_mul_choose_eq r i
    rw [Nat.choose_succ_succ', ← binom_choose, ← binom_choose] at eq
    unfold n a b
    rw [mul_comm ((i:ℤ)+1)]
    exact_mod_cast eq
  have a0 : 0 ≤ a := Int.ofNat_nonneg _
  have b0 : 0 ≤ b := Int.ofNat_nonneg _
  have g := (moment_aux (2*a) (2*b) n t (a+b) p (by omega) (by omega)
    (by unfold n; omega) (by omega)
    (by unfold t; nlinarith only [u]) (by unfold t; nlinarith only [u])).2.2
  rw [mul_pow,mul_pow] at g
  simp only [wgt,binom.eq_3,Int.natCast_add]
  change 2*n*2^p*(a^p+b^p) ≤ 4*n*(a+b)^p + ((p:ℤ)-1)*2^p*t*(a^p-b^p)
  nlinarith only [g]
