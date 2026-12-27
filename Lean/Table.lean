import Large

def K (p : ℕ) := counts[p]?.getD 0

def tableLimits (p : ℕ) : Prop :=
  (1 ≤ K p ↔ 6 ≤ p) ∧ (2 ≤ K p ↔ 8 ≤ p) ∧ (3 ≤ K p ↔ 10 ≤ p) ∧
  (p ≤ 10 → K p ≤ 3) ∧ 2*K p + 1 < threshold p
instance (p : ℕ) : Decidable (tableLimits p) := by unfold tableLimits; infer_instance

theorem limits (p : ℕ) (hp : 4 ≤ p) (hu : p ≤ 100) : tableLimits p := by
  have h : every (fun i => decide (tableLimits (i+4))) 97 = true := by decide +kernel
  have e : decide (tableLimits (p-4+4)) = true := every_spec h (p-4) (by omega)
  rw [Nat.sub_add_cancel hp] at e
  exact of_decide_eq_true e

/-- The earlier disjunction does not identify which branch matches the table.
    Check the listed direction only, using rounded intervals, without repeating
    the exact primary / supplementary integer tests. -/
def matchesTable (p r : ℕ) : Bool :=
  let (u,v) := boxes p (3*r+1) r 16
  if shifted p r then decide (v.2 < u.1) else decide (u.2 < v.1)

def tableRow (p : ℕ) : Bool :=
  every (fun i => if i+9 < threshold p then matchesTable p (i+8) else true) 57

theorem tableLabels : every (fun i => tableRow (i+11)) 90 = true := by native_decide

theorem labels {p r : ℕ} (hp : 11 ≤ p) (hu : p ≤ 100) (hr : 8 ≤ r)
    (hh : r ≤ 64) (e : r+1 < threshold p) :
    if shifted p r then grows p (3*r+1) r else falls p (3*r+1) r := by
  have a : tableRow (p-11+11) = true := every_spec tableLabels (p-11) (by omega)
  rw [Nat.sub_add_cancel hp] at a
  have b := every_spec (f := fun i => if i+9 < threshold p then matchesTable p (i+8) else true)
    (n := 57) a (r-8) (by omega)
  rw [show r-8+9 = r+1 by omega, Nat.sub_add_cancel hr, ite_eq_left e] at b
  have g := boxes_ok p (3*r+1) r 16 (by omega)
  split <;> rename_i u
  · simp [matchesTable, u] at b
    exact g.2 b
  · simp [matchesTable, u] at b
    exact g.1 b
#print axioms labels
