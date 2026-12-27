import Window

def coeff (p r : ℕ) := ((r+2)/2)^p

theorem mid_ratio (p r : ℕ) : mid p (r+1) * coeff p r = mid p r * (r+1)^p := by
  unfold mid coeff
  rw [← Nat.mul_pow, ← Nat.mul_pow, binom_choose, binom_choose]
  have e : (r+1).choose ((r+1)/2) = (r+1).choose (r/2+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e, show (r+2)/2 = r/2+1 by omega, ← Nat.add_one_mul_choose_eq, Nat.mul_comm]

def leftBox (t u : Interval) (a b c : ℕ) : Interval :=
  ((a*t.1+b*scale)*c*u.1, (a*t.2+b*scale)*c*u.2)

def rightBox (t v : Interval) (a : ℕ) : Interval :=
  (a*a*t.1*v.1, a*a*t.2*v.2)

theorem scaled_bounds {X Y Z W A D E a b c : ℕ} {t u v : Interval}
    (nt : Encloses t X A) (nu : Encloses u Y D) (nv : Encloses v Z E)
    (nx : W*a = X*a+A*b) (de : E*c = D*a) :
    let mul := scale*scale*a*c
    let C := A*D
    (leftBox t u a b c).1*C ≤ W*Y*mul ∧ W*Y*mul ≤ (leftBox t u a b c).2*C ∧
    (rightBox t v a).1*C ≤ X*Z*mul ∧ X*Z*mul ≤ (rightBox t v a).2*C := by
  have l : (a*t.1+b*scale)*A ≤ scale*(W*a) := by
    rw [nx]; nlinarith only [Nat.mul_le_mul_left a nt.1]
  have h : scale*(W*a) ≤ (a*t.2+b*scale)*A := by
    rw [nx]; nlinarith only [Nat.mul_le_mul_left a nt.2]
  have e : a*a*D = E*(a*c) := by nlinarith only [congrArg (fun z => z*a) de]
  simp only [leftBox,rightBox]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right c (Nat.mul_le_mul l nu.1)]
  · nlinarith only [Nat.mul_le_mul_right c (Nat.mul_le_mul h nu.2)]
  · nlinarith only [Nat.mul_le_mul_right (a*c) (Nat.mul_le_mul nt.1 nv.1),
      congrArg (fun z => t.1*v.1*A*z) e]
  · nlinarith only [Nat.mul_le_mul_right (a*c) (Nat.mul_le_mul nt.2 nv.2),
      congrArg (fun z => t.2*v.2*A*z) e]

def boxes (p m r depth : ℕ) : Interval × Interval :=
  let t := bracket p m 6 r
  let a := (r+1)^p
  (leftBox t (mirror p r depth) a ((m-r)^p) (coeff p r),
    rightBox t (mirror p (r+1) depth) a)

theorem boxes_ok (p m r d : ℕ) (hr : 2*r ≤ m) :
    let (u,v) := boxes p m r d
    (u.2 < v.1 → falls p m r) ∧ (v.2 < u.1 → grows p m r) := by
  have nx : numer p m (r+1)*(r+1)^p =
      numer p m r*(r+1)^p + binom m r ^ p * (m-r)^p := by
    rw [numer.eq_2, Nat.add_mul, binom_choose, binom_choose,
        ← Nat.mul_pow, ← Nat.mul_pow, Nat.choose_succ_right_eq]
  have a := scaled_bounds (bracket_ok p m 6 r hr) (mirror_ok p r d)
    (mirror_ok p (r+1) d) nx (mid_ratio p r)
  have pos : 0 < binom m r^p * mid p r := by
    unfold mid
    rw [binom_choose,binom_choose]
    exact Nat.mul_pos (Nat.pow_pos (Nat.choose_pos (by omega)))
      (Nat.pow_pos (Nat.choose_pos (by omega)))
  rcases a with ⟨l,h,g,k⟩
  constructor
  · intro e
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e pos) g))
  · intro e
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt k
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e pos) l))

def certified (p r d : ℕ) : Bool :=
  let (u,v) := boxes p (3*r+1) r d
  decide (u.2 < v.1) || (decide (v.2 < u.1) &&
    let (x,y) := boxes p (3*r) r d
    decide (x.2 < y.1))

theorem certified_ok {p r d : ℕ} (h : certified p r d = true) : Edge p r := by
  have a := boxes_ok p (3*r+1) r d (by omega)
  have b := boxes_ok p (3*r) r d (by omega)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.elim (fun f => .inl (a.1 f)) (fun g => .inr ⟨a.2 g.1,b.1 g.2⟩)
#print axioms certified_ok
