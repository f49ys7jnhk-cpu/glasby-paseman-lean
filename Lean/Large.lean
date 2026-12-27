import Signs

/-- Counts of shifted rows, indexed by exponent. The first four entries are unused. -/
def counts : List ℕ := [0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,7,8,8,9,10,10,11,12,12,13,14,14,15,16,16,17,18,18,19,20,20,21,22,23,23,24,25,25,26,27,28,28,29,30,31,31,32,33,34,34,35,36,37,37,38,39,40,40,41,42,43,43,44,45,46,47,47,48,49,50,50,51,52,53,54,54,55,56,57,58,58,59,60,61,62,62,63,64,65,66,66,67,68]
def shifted (p r : ℕ) : Bool :=
  decide (r%2 = 0 ∧ r/2 ≤ counts[p]?.getD 0)

def signedTest (p r d : ℕ) : Bool :=
  let (u,v) := boxes p (3*r+1) r d
  if shifted p r then
    decide (v.2 < u.1) &&
      let (x,y) := boxes p (3*r) r d
      decide (x.2 < y.1)
  else decide (u.2 < v.1)

def SignedEdge (p r : ℕ) : Prop :=
  if shifted p r then grows p (3*r+1) r ∧ falls p (3*r) r else falls p (3*r+1) r

theorem signed_ok {p r d : ℕ} (h : signedTest p r d = true) : SignedEdge p r := by
  have a := boxes_ok p (3*r+1) r d (by omega)
  have b := boxes_ok p (3*r) r d (by omega)
  unfold SignedEdge
  split <;> rename_i e
  · simp only [signedTest, e, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a.2 h.1,b.1 h.2⟩
  · simp [signedTest, e] at h
    exact a.1 h

def farTest (p : ℕ) : Bool :=
  every (fun j => signedTest p (j+65) 22) (threshold p - 66)

theorem far_ok {p r : ℕ} (h : farTest p = true) (hr : 65 ≤ r)
    (hs : r+1 < threshold p) : SignedEdge p r := by
  have q : signedTest p (r-65+65) 22 = true :=
    every_spec (f := fun j => signedTest p (j+65) 22) (n := threshold p - 66) h (r-65) (by omega)
  rw [Nat.sub_add_cancel hr] at q
  exact signed_ok q

theorem table_sum : counts.sum = 3064 := by decide +kernel
#print axioms far_ok
#print axioms table_sum
