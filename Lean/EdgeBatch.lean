import Boundary

/-- Same short-circuit as certify. For positive primary sign check the previous row. -/
def edgeTest (p r : ℕ) : Bool :=
  decide (falls p (3*r+1) r) ||
    (decide (grows p (3*r+1) r) && decide (falls p (3*r) r))

theorem edgeTest_ok {p r : ℕ} (h : edgeTest p r = true) : Edge p r := by
  simpa only [edgeTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Edge] using h

/-- m=25,... at the primary boundary is outside the rectangular batch.
    Omit p≤10, since the residual interval has already been dealt with. -/
def blockTest (r : ℕ) : Bool :=
  every (fun i => if r+1 < threshold (i+11) then edgeTest (i+11) r else true) 90

theorem block_ok {p r : ℕ} (a : 11 ≤ p) (b : p ≤ 100)
    (small : r+1 < threshold p) (h : blockTest r = true) : Edge p r := by
  have e := every_spec (f := fun i => if r+1 < threshold (i+11) then edgeTest (i+11) r else true)
    (n := 90) h (p-11) (by omega)
  rw [Nat.sub_add_cancel a, ite_eq_left small] at e
  exact edgeTest_ok e
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
theorem block8 : blockTest 8 = true := by decide +kernel
#print axioms block8
theorem block9 : blockTest 9 = true := by decide +kernel
#print axioms block9
theorem block10 : blockTest 10 = true := by decide +kernel
#print axioms block10
theorem block11 : blockTest 11 = true := by decide +kernel
#print axioms block11
theorem block12 : blockTest 12 = true := by decide +kernel
#print axioms block12
theorem block13 : blockTest 13 = true := by decide +kernel
#print axioms block13
theorem block14 : blockTest 14 = true := by decide +kernel
#print axioms block14
theorem block15 : blockTest 15 = true := by decide +kernel
#print axioms block15
theorem block16 : blockTest 16 = true := by decide +kernel
#print axioms block16
theorem block17 : blockTest 17 = true := by decide +kernel
#print axioms block17
theorem block18 : blockTest 18 = true := by decide +kernel
#print axioms block18
theorem block19 : blockTest 19 = true := by decide +kernel
#print axioms block19
theorem block20 : blockTest 20 = true := by decide +kernel
#print axioms block20
theorem block21 : blockTest 21 = true := by decide +kernel
#print axioms block21
theorem block22 : blockTest 22 = true := by decide +kernel
#print axioms block22
theorem block23 : blockTest 23 = true := by decide +kernel
#print axioms block23
theorem block24 : blockTest 24 = true := by decide +kernel
#print axioms block24
