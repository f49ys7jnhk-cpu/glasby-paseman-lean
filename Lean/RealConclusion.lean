import RealThreshold
import RealSlope

namespace RealPeaks

def StrictMax (p : ℝ) (m k : ℕ) : Prop :=
  k ≤ m ∧ ∀ j, j ≤ m → j ≠ k → value p m j < value p m k

private theorem increases {f : ℕ → ℝ} {i k : ℕ} (h : i < k)
    (step : ∀ j, j < k → f j < f (j+1)) : f i < f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i = k
    · subst i; exact step k (by omega)
    exact lt_trans (ih (by omega) (fun j b => step j (by omega))) (step k (by omega))

private theorem decreases {f : ℕ → ℝ} {i k : ℕ} (h : k < i)
    (step : ∀ j, k ≤ j → j < i → f (j+1) < f j) : f i < f k := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a := step i (by omega) (by omega)
    by_cases e : i = k
    · subst i; exact a
    exact lt_trans a (ih (by omega) (fun j b c => step j b (by omega)))

/-- Theorem 2. No integral restriction on p, no upper bound on p or m.
    The condition is L+1 ≥ B(p) (not L ≥ B(p)). -/
theorem real_threshold (p : ℝ) (hp : 4 ≤ p) (m : ℕ) (hm : 2 ≤ m)
    (big : B p ≤ (m+1)/3+1) :
    let L := (m+1)/3
    (∀ i, i < L → value p m i < value p m (i+1)) ∧
    (∀ i, L ≤ i → i < m → value p m (i+1) < value p m i) ∧
    StrictMax p m L ∧ ∃! k, StrictMax p m k := by
  let L := (m+1)/3
  have up : ∀ i, i < L → value p m i < value p m (i+1) := rise p hp m
  have down : ∀ i, L ≤ i → i < m → value p m (i+1) < value p m i := by
    intro i hi _
    unfold L at hi
    unfold value
    apply (div_lt_div_iff₀ (show 0 < D p (i+1) from np _ _ _)
      (show 0 < D p i from np _ _ _)).mpr
    exact transport p hp m (3*i+1) i (by omega) (boundary_falls p hp i (by omega))
  have peak : StrictMax p m L := by
    refine ⟨by unfold L; omega,?_⟩
    intro j hj ne
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact increases h up
    exact decreases h (fun i a b => down i a (by omega))
  refine ⟨up,down,peak,L,peak,?_⟩
  intro j hj
  by_contra h
  exact lt_asymm (peak.2 j hj.1 h) (hj.2 L peak.1 (Ne.symm h))

#print B
#print value_formula
#print real_threshold
#print axioms value_formula
#print axioms real_threshold
end RealPeaks
