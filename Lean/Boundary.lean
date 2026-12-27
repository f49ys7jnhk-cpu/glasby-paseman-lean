import Flanks
import Threshold

/- The boundary comparison in verify_peaks.py uses n = r+1, m = 3*r+1.
   Only propagation of a strict fall is needed, so a weak ratio bound suffices. -/
theorem coeff_ratio (m i j : ℕ) (h : i ≤ j) :
    binom (m+1) i * binom m j ≤ binom m i * binom (m+1) j := by
  simp only [binom_choose]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+1)
  have a := Nat.choose_mul_succ_eq m j
  have b := Nat.choose_mul_succ_eq m i
  have c := Nat.mul_le_mul_left ((m+1).choose i * (m+1).choose j)
    (by omega : m+1-j ≤ m+1-i)
  nlinarith only [c, congrArg (fun x => (m+1).choose i * x) a,
    congrArg (fun x => (m+1).choose j * x) b]

theorem prefix_ratio (p m i j : ℕ) (h : i ≤ j) :
    numer p (m+1) i * binom m j ^ p ≤ numer p m i * binom (m+1) j ^ p := by
  have a := Nat.pow_le_pow_left (coeff_ratio m i j h) p
  rw [Nat.mul_pow, Nat.mul_pow] at a
  induction i with
  | zero => simpa [numer, binom] using a
  | succ i ih =>
    rw [numer.eq_2, numer.eq_2, Nat.add_mul, Nat.add_mul]
    apply Nat.add_le_add _ a
    apply ih (by omega)
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (coeff_ratio m i j (by omega)) p

theorem fall_prev {p m r : ℕ} (h : falls p (m+1) r) : falls p m r := by
  have a := prefix_ratio p m r (r+1) (by omega)
  have b : 0 < numer p m r := by rw [numer_sum]; exact sum_pos _ _ _
  unfold falls at h ⊢
  rw [numer.eq_2 p (m+1) r] at h
  rw [numer.eq_2 p m r]
  apply Nat.lt_of_mul_lt_mul_right (a := numer p (m+1) r)
  nlinarith only [Nat.mul_lt_mul_of_pos_right h b, Nat.mul_le_mul_right (denom p r) a]

theorem fall_smaller {p m M r : ℕ} (le : m ≤ M) (h : falls p M r) : falls p m r := by
  induction M with
  | zero => have : m = 0 := by omega
            subst m
            exact h
  | succ M ih =>
    by_cases e : m = M+1
    · subst m; exact h
    exact ih (by omega) (fall_prev h)

/-- Exactly the two strict alternatives in the script. -/
def Edge (p r : ℕ) : Prop :=
  falls p (3*r+1) r ∨ (grows p (3*r+1) r ∧ falls p (3*r) r)

theorem drop_before_boundary {p m r : ℕ} (hm : m ≤ 3*r) (h : Edge p r) :
    falls p m r := by
  rcases h with f | ⟨_,f⟩
  · exact fall_smaller (by omega : m ≤ 3*r+1) f
  · exact fall_smaller hm f

theorem from_edges {p m : ℕ} (hp : 0 < p) (hm : 2 ≤ m)
    (edges : ∀ r, center m ≤ r → 2*r+1 < m → Edge p r) :
    (StrictMaximum p m (center m) ∨
      (m = 3 * center m + 1 ∧ StrictMaximum p m (center m+1))) ∧
    ∃! k, StrictMaximum p m k := by
  have cm : center m < m := by unfold center; omega
  have down : ∀ r, center m < r → r < m → falls p m r := by
    intro r a _
    by_cases h : m ≤ 2*r+1
    · exact right_falls p m r hp hm h
    exact drop_before_boundary (by unfold center at a; omega) (edges r (by omega) (by omega))
  have step : falls p m (center m) ∨ (m = 3 * center m + 1 ∧ grows p m (center m)) := by
    by_cases h : m ≤ 2*center m+1
    · exact .inl (right_falls p m _ hp hm h)
    have a := edges (center m) (by omega) (by omega)
    by_cases e : m = 3*center m + 1
    · unfold Edge at a
      rw [← e] at a
      rcases a with f | ⟨g,_⟩
      · exact .inl f
      · exact .inr ⟨e,g⟩
    exact .inl (drop_before_boundary (by unfold center at e ⊢; omega) a)
  rcases step with f | ⟨e,g⟩
  · have peak : Peak p m (center m) := by
      apply peak_of_turn (by omega) (fun i => left_rises p m i hp)
      intro i a b
      rcases a.eq_or_lt with eq | lt
      · subst i; exact f
      exact down i lt b
    exact ⟨.inl ((peak_iff _ _ _).mp peak), unique_maximum peak⟩
  · have peak : Peak p m (center m+1) := by
      apply peak_of_turn cm _ down
      intro i a
      by_cases eq : i = center m
      · subst i; exact g
      exact left_rises p m i hp (by omega)
    exact ⟨.inr ⟨e,(peak_iff _ _ _).mp peak⟩, unique_maximum peak⟩
#print axioms from_edges
