/- Unit-weight partial sums and adjacent comparisons by cross multiplication. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)
def numer (p m : Nat) : Nat -> Nat
  | 0 => 1
  | r + 1 => numer p m r + binom m (r + 1) ^ p
def denom (p r : Nat) : Nat := numer p r r
abbrev grows (p m r : Nat) : Prop :=
  numer p m r * denom p (r + 1) < numer p m (r + 1) * denom p r
abbrev falls (p m r : Nat) : Prop :=
  numer p m (r + 1) * denom p r < numer p m r * denom p (r + 1)

/-- The value at i is strictly smaller than the value at j, by cross multiplication. -/
abbrev Below (p m i j : Nat) : Prop :=
  numer p m i * denom p j < numer p m j * denom p i

def Peak (p m k : Nat) : Prop :=
  k ≤ m ∧ ∀ i, i ≤ m → i ≠ k → Below p m i k

theorem cross_trans {p m i j k : Nat}
    (h : Below p m i j) (g : Below p m j k) : Below p m i k := by
  have di : 0 < denom p i := by
    apply Classical.byContradiction
    intro h0
    have e : denom p i = 0 := by omega
    unfold Below at h
    rw [e, Nat.mul_zero] at h
    omega
  have a := Nat.mul_le_mul_right (denom p k) (Nat.le_of_lt h)
  have b := Nat.mul_lt_mul_of_pos_right g di
  rw [Nat.mul_right_comm (numer p m j)] at a
  have c := Nat.lt_of_le_of_lt a b
  rw [Nat.mul_right_comm (numer p m i), Nat.mul_right_comm (numer p m k)] at c
  exact Nat.lt_of_mul_lt_mul_right c

theorem chain {p m i j : Nat} (ij : i < j)
    (u : ∀ t, i ≤ t → t < j → grows p m t) : Below p m i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := u j (by omega) (by omega)
    by_cases e : i = j
    · subst i; exact a
    exact cross_trans (ih (by omega) (fun t h k => u t h (by omega))) a

theorem reverse_chain {p m i j : Nat} (ij : i < j)
    (u : ∀ t, i ≤ t → t < j → falls p m t) : Below p m j i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := u j (by omega) (by omega)
    by_cases e : i = j
    · subst i; exact a
    exact cross_trans a (ih (by omega) (fun t h k => u t h (by omega)))

theorem peak_of_turn {p m k : Nat} (bound : k ≤ m)
    (left : ∀ t, t < k → grows p m t)
    (right : ∀ t, k ≤ t → t < m → falls p m t) : Peak p m k := by
  refine ⟨bound, fun i hi ne => ?_⟩
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact chain h (fun t _ ht => left t ht)
  · exact reverse_chain h (fun t u v => right t u (by omega))

theorem peak_unique {p m k l : Nat} (h : Peak p m k) (g : Peak p m l) : k = l := by
  apply Classical.byContradiction
  intro ne
  exact Nat.lt_asymm (h.2 l g.1 (Ne.symm ne)) (g.2 k h.1 ne)
#print axioms peak_of_turn
#print axioms peak_unique
