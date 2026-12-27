/- Integer arithmetic for the ceiling and the number of residual L values.
   It does not prove that B is sufficient or that the comparisons pass. -/
def divisorB (p : Nat) := 4 * (2^p - 1 - 3*p)
def dividendB (p : Nat) := p * (p-1) * (2^p - 1)
def threshold (p : Nat) := (dividendB p + divisorB p - 1) / divisorB p

def checkB (p : Nat) : Bool :=
  let b := threshold p
  let d := divisorB p
  let n := dividendB p
  decide (0 < d ∧ 2 ≤ b ∧ (b-1)*d < n ∧ n ≤ b*d)

def checkRange : Nat → Bool
  | 0 => true
  | k+1 => checkRange k && checkB (k+4)

def residual : Nat → Nat
  | 0 => 0
  | k+1 => residual k + (threshold (k+4) - 2)

theorem ceiling_valid (p : Nat) (hp : 4 ≤ p) (hq : p ≤ 100) :
    0 < divisorB p ∧ 2 ≤ threshold p ∧
    (threshold p - 1) * divisorB p < dividendB p ∧
    dividendB p ≤ threshold p * divisorB p := by
  have aux : ∀ k, checkRange k = true → p < k + 4 → checkB p = true := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      rw [checkRange, Bool.and_eq_true]
      rintro ⟨a, b⟩ h
      by_cases e : p = k + 4
      · rw [e]; exact b
      exact ih a (by omega)
  exact of_decide_eq_true (aux 97 (by decide +kernel) (by omega))

theorem residual_count : residual 97 = 83225 := by decide +kernel
#print axioms ceiling_valid
#print axioms residual_count
