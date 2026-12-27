import Large

-- These proofs rely on Lean's native evaluator. Audit separately from kernel-only checks.
theorem cert4 : every (fun i => farTest (i+4)) 21 = true := by native_decide
#print axioms cert4
theorem cert25 : every (fun i => farTest (i+25)) 20 = true := by native_decide
#print axioms cert25
theorem cert45 : every (fun i => farTest (i+45)) 20 = true := by native_decide
#print axioms cert45
theorem cert65 : every (fun i => farTest (i+65)) 20 = true := by native_decide
#print axioms cert65
theorem cert85 : every (fun i => farTest (i+85)) 16 = true := by native_decide
#print axioms cert85
