import RealDen
namespace RealPeaks

noncomputable def value (p : ℝ) (m i : ℕ) : ℝ := N p m i / D p i

theorem value_formula (p : ℝ) (m r : ℕ) :
    value p m r = (∑ i ∈ Finset.range (r+1), (m.choose i : ℝ)^p) /
      (∑ i ∈ Finset.range (r+1), (r.choose i : ℝ)^p) := by
  rw [value,D,sum_eq,sum_eq]

theorem weight_ratio (p : ℝ) (hp : 4 ≤ p) (m i j : ℕ) (h : i ≤ j) :
    W p (m+1) i * W p m j ≤ W p m i * W p (m+1) j := by
  have e : (binom (m+1) i : ℝ) * binom m j ≤ (binom m i : ℝ) * binom (m+1) j := by
    have a := Nat.choose_mul_succ_eq m j
    have b := Nat.choose_mul_succ_eq m i
    simp only [binom_choose]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(m+1) by positivity)
    have c := Nat.mul_le_mul_left ((m+1).choose i * (m+1).choose j)
      (by omega : m+1-j ≤ m+1-i)
    have z : (m+1).choose i * m.choose j * (m+1) ≤ m.choose i * (m+1).choose j * (m+1) := by
      nlinarith only [c, congrArg (fun x => (m+1).choose i * x) a,
        congrArg (fun x => (m+1).choose j * x) b]
    exact_mod_cast z
  unfold W
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) e (by linarith)

theorem sum_ratio (p : ℝ) (hp : 4 ≤ p) (m i j : ℕ) (h : i ≤ j) :
    N p (m+1) i * W p m j ≤ N p m i * W p (m+1) j := by
  induction i with
  | zero =>
    have a : W p (m+1) 0 = 1 := by simp [W,binom]
    have b : W p m 0 = 1 := by simp [W,binom]
    simpa only [N,a,b] using weight_ratio p hp m 0 j h
  | succ i ih =>
    rw [N.eq_2, N.eq_2,add_mul,add_mul]
    exact add_le_add (ih (by omega)) (weight_ratio p hp m (i+1) j h)

theorem transport (p : ℝ) (hp : 4 ≤ p) (m M r : ℕ) (le : m ≤ M)
    (h : N p M (r+1)*D p r < N p M r*D p (r+1)) :
    N p m (r+1)*D p r < N p m r*D p (r+1) := by
  induction M with
  | zero => have : m = 0 := by omega
            subst m; exact h
  | succ M ih =>
    by_cases e : m = M+1
    · subst m; exact h
    apply ih (by omega)
    have a := sum_ratio p hp M r (r+1) (by omega)
    rw [N.eq_2 p (M+1) r] at h
    rw [N.eq_2 p M r]
    apply lt_of_mul_lt_mul_right _ (np p (M+1) r).le
    linarith only [mul_lt_mul_of_pos_right h (np p M r),
      mul_le_mul_of_nonneg_right a (show 0 ≤ D p r from (np p r r).le)]

theorem left_sum (p : ℝ) (hp : 4 ≤ p) (m i : ℕ) (h : 3*i+2 ≤ m) :
    2^p * N p m i < N p m (i+1) := by
  have d : 2 * (binom m i : ℝ) ≤ binom m (i+1) := by exact_mod_cast next_double m i h
  have a : 2^p*W p m i ≤ W p m (i+1) := by
    unfold W
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) d (by linarith)
  clear d
  cases i with
  | zero =>
    rw [N.eq_2,N.eq_1]
    have e : W p m 0 = 1 := by simp [W,binom]
    rw [e] at a
    linarith
  | succ i =>
    have e := left_sum p hp m i (by omega)
    rw [N.eq_2 p m (i+1)]
    linarith only [e,a,congrArg (fun z => (2:ℝ)^p*z) (N.eq_2 p m i)]
termination_by i

theorem rise (p : ℝ) (hp : 4 ≤ p) (m i : ℕ) (h : i < (m+1)/3) :
    value p m i < value p m (i+1) := by
  unfold value
  apply (div_lt_div_iff₀ (show 0 < D p i from np _ _ _) (show 0 < D p (i+1) from np _ _ _)).mpr
  linarith only [mul_le_mul_of_nonneg_left (den_bounds p i hp).1 (np p m i).le,
    mul_lt_mul_of_pos_right (left_sum p hp m i (by omega)) (show 0 < D p i from np _ _ _)]
end RealPeaks
