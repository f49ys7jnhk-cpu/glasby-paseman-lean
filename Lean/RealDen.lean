import RealBase
namespace RealPeaks

theorem partial_bounds (p : ℝ) (r k : ℕ) (hp : 4 ≤ p) (hk : k ≤ r+1) :
    let n := (r:ℝ)+1
    let x := N p r k
    let y := N p (r+1) k
    2*y ≤ 2^p*(2*x-W p r k) ∧
    2*n*2^p*(2*x-W p r k) ≤ 4*n*y+(p-1)*2^p*(2*x-(2*(k:ℝ)+2-n)*W p r k) := by
  induction k with
  | zero =>
    simp only [N,W,binom,Nat.cast_zero,Nat.cast_one, Real.one_rpow]
    have h := qbig hp
    have a : 0 ≤ ((r:ℝ)+1)*2^p := by positivity
    constructor
    · linarith
    · nlinarith only [mul_nonneg (show 0 ≤ p-3 by linarith) a,
        show 0 ≤ (r:ℝ)+1 by positivity]
  | succ k ih =>
    have h := cell p hp r k (by omega)
    have b := ih (by omega)
    have u : 2*W p (r+1) (k+1) ≤ 2^p*(W p r k+W p r (k+1)) := by
      simp only [W,binom.eq_3,Nat.cast_add]
      exact mid_convex hp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    dsimp only at h b ⊢
    rw [N.eq_2 p r k, N.eq_2 p (r+1) k, Nat.cast_succ]
    constructor <;> linarith only [b.1,b.2,u,h]

theorem den_bounds (p : ℝ) (r : ℕ) (hp : 4 ≤ p) :
    D p (r+1) ≤ 2^p*D p r ∧
    (2*((r:ℝ)+1)-(p-1))*2^p*D p r ≤ 2*((r:ℝ)+1)*D p (r+1) := by
  have a := partial_bounds p r (r+1) hp (by omega)
  dsimp only at a
  have b : W p r (r+1) = 0 := by
    rw [W,binom_choose,Nat.choose_succ_self,Nat.cast_zero,Real.zero_rpow (by linarith : p ≠ 0)]
  rw [N.eq_2 p r r,b] at a
  unfold D
  constructor <;> linarith only [a.1,a.2]
#print axioms den_bounds
end RealPeaks
