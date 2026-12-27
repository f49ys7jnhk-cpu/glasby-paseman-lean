import RealCalculus
import Flanks

namespace RealPeaks

noncomputable def W (p : ℝ) (r i : ℕ) : ℝ := (binom r i : ℝ)^p
noncomputable def N (p : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => N p m i + W p m (i+1)
noncomputable def D (p : ℝ) (r : ℕ) := N p r r

theorem sum_eq (p : ℝ) (m i : ℕ) :
    N p m i = ∑ j ∈ Finset.range (i+1), (m.choose j : ℝ)^p := by
  induction i with
  | zero => simp [N]
  | succ i ih => rw [N, Finset.sum_range_succ _ (i+1), ih,W,binom_choose]

theorem np (p : ℝ) (m i : ℕ) : 0 < N p m i := by
  induction i with
  | zero => simp [N]
  | succ i ih =>
    rw [N,W]
    exact add_pos_of_pos_of_nonneg ih (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem qbig {p : ℝ} (hp : 4 ≤ p) : 3*p+1 < (2:ℝ)^p := by
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at e
  have k := Real.add_one_le_exp (Real.log 2 * (p-4))
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at k
  have a : (2:ℝ)^p = 16*2^(p-4) := by
    rw [show (16:ℝ) = 2^(4:ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring_nf
  rw [a]
  nlinarith [mul_nonneg (show 0 ≤ Real.log 2-1/2 by linarith) (show 0 ≤ p-4 by linarith)]

theorem cell (p : ℝ) (hp : 4 ≤ p) (r i : ℕ) (hi : i ≤ r) :
    let n := (r:ℝ)+1
    let t := 2*((i:ℝ)+1)-n
    2*n*2^p*(W p r i + W p r (i+1)) ≤
      4*n*W p (r+1) (i+1)+(p-1)*2^p*t*(W p r i-W p r (i+1)) := by
  let a : ℝ := binom r i
  let b : ℝ := binom r (i+1)
  let n := (r:ℝ)+1
  let t := 2*((i:ℝ)+1)-n
  have lo : (i:ℝ) ≤ r := by exact_mod_cast hi
  have na : 0 < n := by unfold n; positivity
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have u : n*a = ((i:ℝ)+1)*(a+b) := by
    have eq := Nat.add_one_mul_choose_eq r i
    rw [Nat.choose_succ_succ', ← binom_choose, ← binom_choose] at eq
    unfold n a b
    rw [mul_comm ((i:ℝ)+1)]
    exact_mod_cast eq
  have l : -1 ≤ t/n := (le_div_iff₀ na).mpr (by unfold t n; linarith [Nat.cast_nonneg (α:=ℝ) i])
  have h : t/n ≤ 1 := (div_le_iff₀ na).mpr (by unfold t n; linarith)
  have c : (1+t/n)*(a+b) = 2*a := by
    field_simp
    unfold t
    nlinarith only [u]
  have d : (1-t/n)*(a+b) = 2*b := by
    field_simp
    unfold t
    nlinarith only [u]
  have g := mul_le_mul_of_nonneg_right (moment p (t/n) hp l h)
    (Real.rpow_nonneg (add_nonneg ha hb) p)
  rw [add_mul, mul_assoc, mul_assoc (2+(p-1)*(t/n)),
    ← Real.mul_rpow (by linarith : 0 ≤ 1+t/n) (add_nonneg ha hb),
    ← Real.mul_rpow (by linarith : 0 ≤ 1-t/n) (add_nonneg ha hb),
    c,d,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb] at g
  field_simp at g
  simp only [W,binom.eq_3, Nat.cast_add]
  change 2*n*2^p*(a^p+b^p) ≤ 4*n*(a+b)^p+(p-1)*2^p*t*(a^p-b^p)
  linarith only [g]

theorem mid_convex {p a b : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*(a+b)^p ≤ 2^p*(a^p+b^p) := by
  have h := (convexOn_rpow (by linarith : 1 ≤ p)).2
    (show 2*a ∈ Set.Ici (0:ℝ) from mul_nonneg (by norm_num) ha)
    (show 2*b ∈ Set.Ici (0:ℝ) from mul_nonneg (by norm_num) hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2*(2*a)+1/2*(2*b) = a+b by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb] at h
  linarith only [h]
end RealPeaks
