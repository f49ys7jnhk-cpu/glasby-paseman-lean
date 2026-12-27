import Flanks

/- The signed margin at r = 2 settles the two distinguished cases for m = 7.
   All other steps in row 7 follow from the general flank lemmas. -/
def delta7 (p : ℕ) : ℤ :=
  (35:ℤ)^p*(2+2^p) - (1+7^p+21^p)*(2*3^p-2^p)

theorem gap_identity (p : ℕ) :
    (numer p 7 3 : ℤ)*denom p 2 - (numer p 7 2 : ℤ)*denom p 3 = delta7 p := by
  have a : numer p 7 3 = 1+7^p+21^p+35^p := by rfl
  have b : numer p 7 2 = 1+7^p+21^p := by rfl
  have c : denom p 2 = 1+2^p+1^p := by rfl
  have d : denom p 3 = 1+3^p+3^p+1^p := by rfl
  rw [a,b,c,d,one_pow]
  simp only [Int.natCast_add,Int.natCast_pow,Int.natCast_one,Nat.cast_ofNat,delta7]
  ring

theorem exact_margins : delta7 4 = -1733668 ∧ delta7 6 = 1603554476 := by decide +kernel

theorem original_positions {p : ℕ} (h : p = 4 ∨ p = 6) :
    Peak p 7 (predicted p 7) := by
  have left : ∀ i, i < 2 → grows p 7 i :=
    fun i hi => left_rises p 7 i (by omega) (by change i < 2; exact hi)
  have right : ∀ i, 3 ≤ i → falls p 7 i :=
    fun i hi => right_falls p 7 i (by omega) (by decide) (by omega)
  rcases h with rfl | rfl
  · change Peak 4 7 2
    apply peak_of_turn (by decide) left
    intro i hi _
    by_cases e : i = 2
    · subst i
      have g := gap_identity 4
      rw [exact_margins.1] at g
      have t : (numer 4 7 3 : ℤ) * denom 4 2 < (numer 4 7 2 : ℤ) * denom 4 3 := by omega
      unfold falls
      exact_mod_cast t
    exact right i (by omega)
  · change Peak 6 7 3
    apply peak_of_turn (by decide) _ (fun i hi _ => right i hi)
    intro i hi
    by_cases e : i = 2
    · subst i
      have g := gap_identity 6
      rw [exact_margins.2] at g
      have t : (numer 6 7 2 : ℤ) * denom 6 3 < (numer 6 7 3 : ℤ) * denom 6 2 := by omega
      unfold grows
      exact_mod_cast t
    exact left i (by omega)
#print axioms original_positions
