import Boundary

/- Integer interval for scale * N_k(m) / C(m,k)^p.  Unlike the Python loop,
   enclose the omitted prefix by [1,k+1] after a fixed number of terms.
   This admits a simple induction, including every rounding step. -/
def scale : ℕ := 2^96
abbrev Interval := ℕ × ℕ
def bracket (p m : ℕ) : ℕ → ℕ → Interval
  | 0, k => (scale, (k+1)*scale)
  | _+1, 0 => (scale, scale)
  | d+1, i+1 =>
    let w := bracket p m d i
    let a := (i+1)^p
    let b := (m-i)^p
    (scale + w.1*a/b, scale + (w.2*a/b + 1))

def Encloses (w : Interval) (X C : ℕ) : Prop :=
  w.1 * C ≤ scale * X ∧ scale * X ≤ w.2 * C

theorem prefix_cap (p m k : ℕ) (hk : 2*k ≤ m) :
    binom m k ^ p ≤ numer p m k ∧ numer p m k ≤ (k+1) * binom m k ^ p := by
  induction k with
  | zero => simp [binom,numer]
  | succ k ih =>
    have a : binom m k ≤ binom m (k+1) := by
      rw [binom_choose, binom_choose]
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
    have b := Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_left a p)
    rw [numer.eq_2]
    constructor
    · exact Nat.le_add_left _ _
    · nlinarith only [b,(ih (by omega)).2]

theorem enclose_step {X C Y a b : ℕ} {w : Interval} (h : Encloses w X C)
    (hb : 0 < b) (rat : Y*a = C*b) :
    Encloses (scale + w.1*a/b, scale + (w.2*a/b + 1)) (X+Y) Y := by
  have low := Nat.div_mul_le_self (w.1*a) b
  have high : w.2*a ≤ (w.2*a/b+1)*b := by
    have h₁ := Nat.mod_add_div (w.2*a) b
    have h₂ := Nat.mod_lt (w.2*a) hb
    nlinarith only [h₁,h₂]
  unfold Encloses
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith only [Nat.mul_le_mul_right Y low, Nat.mul_le_mul_right b h.1,
      congrArg (fun t => w.1*t) rat]
  · apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith only [Nat.mul_le_mul_right Y high, Nat.mul_le_mul_right b h.2,
      congrArg (fun t => w.2*t) rat]

theorem bracket_ok (p m d k : ℕ) (hk : 2*k ≤ m) :
    Encloses (bracket p m d k) (numer p m k) (binom m k ^ p) := by
  induction d generalizing k with
  | zero =>
    have h := prefix_cap p m k hk
    simp only [bracket, Encloses]
    exact ⟨Nat.mul_le_mul_left scale h.1, by
      nlinarith only [Nat.mul_le_mul_left scale h.2]⟩
  | succ d ih =>
    cases k with
    | zero => simp [bracket, Encloses, numer, binom]
    | succ i =>
      rw [bracket, numer.eq_2]
      apply enclose_step (ih i (by omega)) (Nat.pow_pos (by omega))
      rw [binom_choose, binom_choose, ← Nat.mul_pow, ← Nat.mul_pow,
        Nat.choose_succ_right_eq]

def mid (p m : ℕ) := binom m (m/2)^p

theorem reflection (p m k : ℕ) (hk : k ≤ m) :
    numer p m k + numer p m (m-k) = denom p m + binom m k ^ p := by
  induction k with
  | zero => simp [denom,numer,binom,Nat.add_comm]
  | succ k ih =>
    have a := ih (by omega)
    have e : m-k = (m-(k+1))+1 := by omega
    rw [e, numer.eq_2 p m (m-(k+1)), ← e, binom_choose m (m-k),
      Nat.choose_symm (by omega : k ≤ m), ← binom_choose] at a
    rw [numer.eq_2 p m k]
    omega

theorem symmetry_sum (p m : ℕ) :
    2 * numer p m (m/2) = denom p m + (if m%2 = 0 then mid p m else 0) := by
  have a := reflection p m (m/2) (by omega)
  split
  · rw [show m-m/2 = m/2 by omega] at a
    unfold mid
    omega
  · rw [show m-m/2 = (m/2)+1 by omega, numer.eq_2 p m (m/2),
        binom_choose m (m/2+1), Nat.choose_symm_of_eq_add (show m = (m/2+1)+m/2 by omega),
        ← binom_choose] at a
    omega

def mirror (p m d : ℕ) : Interval :=
  let w := bracket p m d (m/2)
  let z := if m%2 = 0 then scale else 0
  (2*w.1-z, 2*w.2-z)

theorem mirror_ok (p m d : ℕ) :
    Encloses (mirror p m d) (denom p m) (mid p m) := by
  have h := bracket_ok p m d (m/2) (by omega)
  have eq := congrArg (fun x => scale*x) (symmetry_sum p m)
  unfold mirror Encloses mid
  dsimp only
  rw [Nat.sub_mul, Nat.sub_mul]
  by_cases e : m%2 = 0
  · simp only [e, ↓reduceIte, mid] at eq ⊢
    rw [Nat.sub_le_iff_le_add, Nat.mul_assoc, Nat.mul_assoc]
    have h₁ := h.1
    have h₂ := h.2
    rw [Nat.mul_add, Nat.mul_left_comm scale] at eq
    omega
  · simp only [e, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, Nat.add_zero] at eq ⊢
    constructor <;> nlinarith only [eq,h.1,h.2]
#print axioms mirror_ok
