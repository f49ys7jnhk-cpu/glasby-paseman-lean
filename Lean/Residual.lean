import Finite
import Threshold

/-- Enumerate the remaining rows above the rectangular batch for p = 4,...,10.
    If L+1 < B then L ≤ B-2, hence m ≤ 3*B-5. -/
def extra (p : Nat) : Bool :=
  every (fun j => testPeak p (j+25) (predicted p (j+25))) (3 * threshold p - 29)

theorem extra_spec {p m : Nat} (h : extra p = true)
    (hm : 25 ≤ m) (small : center m + 1 < threshold p) : Peak p m (predicted p m) := by
  unfold center at small
  have a : testPeak p (m-25+25) (predicted p (m-25+25)) = true :=
    every_spec h (m-25) (by omega)
  rw [Nat.sub_add_cancel hm] at a
  exact tested_peak a

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
theorem extra4 : extra 4 = true := by decide +kernel
#print axioms extra4
theorem extra5 : extra 5 = true := by decide +kernel
#print axioms extra5
theorem extra6 : extra 6 = true := by decide +kernel
#print axioms extra6
theorem extra7 : extra 7 = true := by decide +kernel
#print axioms extra7
theorem extra8 : extra 8 = true := by decide +kernel
#print axioms extra8
theorem extra9 : extra 9 = true := by decide +kernel
#print axioms extra9
theorem extra10 : extra 10 = true := by decide +kernel
#print axioms extra10
