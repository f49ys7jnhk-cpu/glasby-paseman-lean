import PeaksCore

/-- A Boolean bounded universal quantifier with a kernel-checked elimination rule. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_spec {f : Nat → Bool} {n : Nat} (h : every f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i; exact h.2
    exact ih h.1 (by omega)

def center (m : Nat) := (m+1)/3
def predicted (p m : Nat) : Nat :=
  if m = 7 ∧ 6 ≤ p ∨ m = 13 ∧ 8 ≤ p ∨ m = 19 ∧ 10 ≤ p then center m + 1 else center m

def testPeak (p m k : Nat) : Bool :=
  decide (k ≤ m) && every (fun i =>
    if i < k then decide (grows p m i) else decide (falls p m i)) m

theorem tested_peak {p m k : Nat} (h : testPeak p m k = true) : Peak p m k := by
  rw [testPeak, Bool.and_eq_true] at h
  have b : k ≤ m := of_decide_eq_true h.1
  apply peak_of_turn b
  · intro t ht
    have a := every_spec h.2 t (by omega)
    simp only [if_pos ht, decide_eq_true_eq] at a
    exact a
  · intro t ht tm
    have a := every_spec h.2 t tm
    simp only [if_neg (Nat.not_lt.mpr ht), decide_eq_true_eq] at a
    exact a

/-- These two signed margins are handled separately in Gap.lean. -/
def previous (p m : Nat) : Prop := m = 7 ∧ (p = 4 ∨ p = 6)
instance (p m : Nat) : Decidable (previous p m) := by unfold previous; infer_instance

def rowCheck (m p : Nat) : Bool :=
  if previous p m then true else testPeak p m (predicted p m)

def row (m : Nat) : Bool := every (fun j => rowCheck m (j+4)) 97

theorem row_spec {p m : Nat} (h : row m = true)
    (lo : 4 ≤ p) (hi : p ≤ 100) (fresh : ¬ previous p m) : Peak p m (predicted p m) := by
  have a : rowCheck m (p-4+4) = true := every_spec h (p-4) (by omega)
  rw [Nat.sub_add_cancel lo, rowCheck, if_neg fresh] at a
  exact tested_peak a
#print axioms row_spec
