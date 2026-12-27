import PeaksCore
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Rat

/- a = 1. Exact ℚ values. Compare the initial recursive definitions with the
   usual mathematical statement, including the upper summation index. -/
def partialSum (p m r : ℕ) : ℕ := ∑ i ∈ Finset.range (r+1), (m.choose i)^p
def F (p m r : ℕ) : ℚ := (partialSum p m r : ℚ) / (partialSum p r r : ℚ)

theorem binom_choose (m i : ℕ) : binom m i = m.choose i := by
  induction m generalizing i with
  | zero => cases i <;> rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i => rw [binom, Nat.choose_succ_succ, ih, ih]

theorem numer_sum (p m r : ℕ) : numer p m r = partialSum p m r := by
  unfold partialSum
  induction r with
  | zero => simp [numer]
  | succ r ih =>
    rw [numer, Finset.sum_range_succ _ (r+1), ih, binom_choose]

theorem sum_pos (p m r : ℕ) : 0 < partialSum p m r := by
  unfold partialSum
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

theorem below_iff (p m i j : ℕ) : Below p m i j ↔ F p m i < F p m j := by
  unfold F Below denom
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (sum_pos p i i)) (Nat.cast_pos.mpr (sum_pos p j j))]
  simp only [numer_sum, ← Nat.cast_mul, Nat.cast_lt]

def StrictMaximum (p m k : ℕ) : Prop :=
  k ≤ m ∧ ∀ i, i ≤ m → i ≠ k → F p m i < F p m k

theorem peak_iff (p m k : ℕ) : Peak p m k ↔ StrictMaximum p m k := by
  simp only [Peak, StrictMaximum, below_iff]

theorem unique_maximum {p m k : ℕ} (h : Peak p m k) : ∃! j, StrictMaximum p m j := by
  exact ⟨k, (peak_iff p m k).mp h, fun j hj => peak_unique ((peak_iff p m j).mpr hj) h⟩

/-- If the outer rises and falls have been established, one comparison
    between L and L+1 selects the maximum. The equality case is excluded explicitly. -/
theorem two_candidates {p m L : ℕ} (bound : L < m)
    (up : ∀ i, i < L → grows p m i)
    (down : ∀ i, L < i → i < m → falls p m i)
    (ne : F p m L ≠ F p m (L+1)) :
    (StrictMaximum p m L ∨ StrictMaximum p m (L+1)) ∧ ∃! j, StrictMaximum p m j := by
  rcases lt_or_gt_of_ne ne with h | h
  · have peak : Peak p m (L+1) := by
      apply peak_of_turn bound _ down
      intro i hi
      by_cases e : i = L
      · subst i; exact (below_iff p m L (L+1)).mpr h
      exact up i (by omega)
    exact ⟨Or.inr ((peak_iff _ _ _).mp peak), unique_maximum peak⟩
  · have peak : Peak p m L := by
      apply peak_of_turn (Nat.le_of_lt bound) up
      intro i hi hm
      by_cases e : i = L
      · subst i; exact (below_iff p m (L+1) L).mpr h
      exact down i (by omega) hm
    exact ⟨Or.inl ((peak_iff _ _ _).mp peak), unique_maximum peak⟩
#print axioms below_iff
#print axioms two_candidates
#print axioms unique_maximum
