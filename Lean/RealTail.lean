import RealBase
namespace RealPeaks

theorem step (p : ℝ) (hp : 4 ≤ p) (r i : ℕ) (hi : i+1 ≤ r) :
    let s := 2*((r:ℝ)+1)
    let t := 3*((r:ℝ)-((i:ℝ)+1))+2
    (2:ℝ)^p*W p (3*r+1) i ≤ W p (3*r+1) (i+1) ∧
    (s-p*t)*W p (3*r+1) (i+1) ≤ s*2^p*W p (3*r+1) i := by
  let a : ℝ := binom (3*r+1) (i+1)
  let b : ℝ := binom (3*r+1) i
  let s := 2*((r:ℝ)+1)
  let t := 3*((r:ℝ)-((i:ℝ)+1))+2
  have h : 2*b ≤ a := by
    unfold a b
    exact_mod_cast next_double (3*r+1) i (by omega)
  have e : a*((i:ℝ)+1) = b*(3*(r:ℝ)+1-i) := by
    have g := Nat.choose_succ_right_eq (3*r+1) i
    rw [← binom_choose, ← binom_choose] at g
    have eq := congrArg (fun x : ℕ => (x:ℝ)) g
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at eq
    unfold a b
    simpa using eq
  have hpos : 0 < a := by
    unfold a; rw [binom_choose]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hs : 0 < s := by unfold s; positivity
  have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have j : (s-t)*a ≤ s*(2*b) := by
    unfold s t
    nlinarith only [e,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (r:ℝ)-(i+1))]
  have hab : 0 ≤ 2*b/a := by positivity
  have g := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ 2*b/a-1 by linarith) (show 1 ≤ p by linarith)
  rw [show 1 + (2*b/a-1) = 2*b/a by ring,
    Real.div_rpow (by positivity) hpos.le, Real.mul_rpow (by norm_num) hb] at g
  have v := (le_div_iff₀ (Real.rpow_pos_of_pos hpos p)).mp g
  have k : s-p*t ≤ s*(1+p*(2*b/a-1)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left j (show 0 ≤ p by linarith)]
  change 2^p*b^p ≤ a^p ∧ (s-p*t)*a^p ≤ s*2^p*b^p
  constructor
  · rw [← Real.mul_rpow (by norm_num) hb]
    exact Real.rpow_le_rpow (by positivity) h (by linarith)
  · linarith only [mul_le_mul_of_nonneg_right k (Real.rpow_pos_of_pos hpos p).le,
      mul_le_mul_of_nonneg_left v hs.le]

theorem tailPrefix (p : ℝ) (r i : ℕ) (hp : 4 ≤ p) (hi : i ≤ r) :
    let q := (2:ℝ)^p
    let s := 2*((r:ℝ)+1)
    let t := 3*((r:ℝ)-i)+2
    let X := N p (3*r+1) i
    let y := W p (3*r+1) i
    (q-1)*X ≤ q*y ∧
    s*q*(q-1)*y ≤ (s*(q-1)^2 + p*(t*(q-1)+3))*X := by
  have hq := qbig hp
  induction i with
  | zero =>
    simp only [N,W,binom,Nat.cast_one,Nat.cast_zero,Real.one_rpow]
    have h : 2*((r:ℝ)+1) ≤ p*(3*((r:ℝ)-0)+2) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) r]
    constructor
    · linarith
    · linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (2:ℝ)^p-1),hp]
  | succ i ih =>
    have a := step p hp r i hi
    have b := ih (by omega)
    dsimp only at a b ⊢
    rw [N.eq_2 p (3*r+1) i,Nat.cast_succ]
    have c := le_trans b.1 a.1
    constructor
    · linarith only [c]
    · linarith only [b.2,mul_le_mul_of_nonneg_left a.2 (by linarith : 0 ≤ (2:ℝ)^p-1),
        mul_le_mul_of_nonneg_left c (show 0 ≤ p by linarith)]

theorem last (p : ℝ) (hp : 4 ≤ p) (r : ℕ) :
    let s := 2*((r:ℝ)+1)
    2*s^2*W p (3*r+1) (r+1) ≤
      (2*s^2-2*p*s+p*(p-1))*2^p*W p (3*r+1) r := by
  let s := 2*((r:ℝ)+1)
  let a : ℝ := binom (3*r+1) r
  let b : ℝ := binom (3*r+1) (r+1)
  have e : b*((r:ℝ)+1) = a*(s-1) := by
    have h := Nat.choose_succ_right_eq (3*r+1) r
    rw [show 3*r+1-r = 2*r+1 by omega, ← binom_choose, ← binom_choose] at h
    unfold a b
    rw [show s-1 = 2*(r:ℝ)+1 by unfold s; ring]
    exact_mod_cast h
  have hs : 1 ≤ s := by unfold s; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have sp : 0 < s := by linarith
  have u : 1/s ≤ 1 := (div_le_iff₀ sp).mpr (by linarith)
  have q := quadratic p (1/s) hp (by positivity) u
  have g : b = (1-1/s)*(2*a) := by
    field_simp
    unfold s at *
    linarith only [e]
  have ha : 0 ≤ a := Nat.cast_nonneg _
  change 2*s^2*b^p ≤ (2*s^2-2*p*s+p*(p-1))*2^p*a^p
  rw [g,Real.mul_rpow (by linarith : 0 ≤ 1-1/s) (by positivity),Real.mul_rpow (by norm_num) ha]
  field_simp at q
  rw [show (s-1)/s = 1-1/s by field_simp] at q
  linarith only [mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ 2^p*a^p)]
end RealPeaks
