import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RealPeaks
open Set

private theorem increasing (f : ℝ → ℝ)
    (h : ∀ y ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt f d y ∧ 0 ≤ d)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : f 0 ≤ f x := by
  have a : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro y hy
      obtain ⟨_,b,_⟩ := h y hy
      exact b.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨_,b,_⟩ := h y (interior_subset hy)
      exact b.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨_,b,c⟩ := h y (interior_subset hy)
      rwa [b.deriv]
  exact a ⟨le_rfl,zero_le_one⟩ ⟨hx,hx'⟩ hx

private theorem lower (x p : ℝ) (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x^p = x^(p-1)*x := by
  rw [← Real.rpow_add_one' hx (by linarith : p-1+1 ≠ 0), sub_add_cancel]

private theorem slope (u x : ℝ) (hu : 1 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ (1+u*x)*(1-x)^u - (1-u*x)*(1+x)^u := by
  let f := fun y : ℝ => (1+u*y)*(1-y)^u - (1-u*y)*(1+y)^u
  suffices h : f 0 ≤ f x by simpa [f] using h
  apply increasing f _ x hx hx'
  intro y hy
  obtain ⟨a,b⟩ := hy
  have d := hasDerivAt_id' y
  have h := (((d.const_mul u).const_add 1).mul ((d.const_sub 1).rpow_const (Or.inr hu))).sub
    (((d.const_mul u).const_sub 1).mul ((d.const_add 1).rpow_const (Or.inr hu)))
  refine ⟨_,h,?_⟩
  have k := Real.rpow_le_rpow (by linarith : 0 ≤ 1-y)
    (by linarith : 1-y ≤ 1+y) (by linarith : 0 ≤ u-1)
  rw [lower (1-y) u (by linarith) hu, lower (1+y) u (by linarith) hu]
  nlinarith only [mul_nonneg (show 0 ≤ u*(u+1)*y from mul_nonneg (mul_nonneg (by linarith) (by linarith)) a) (sub_nonneg.mpr k)]

theorem moment (p x : ℝ) (hp : 4 ≤ p) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    (2-(p-1)*x)*(1+x)^p+(2+(p-1)*x)*(1-x)^p ≤ 4 := by
  let f := fun y : ℝ => 4 - ((2-(p-1)*y)*(1+y)^p + (2+(p-1)*y)*(1-y)^p)
  have nonneg : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ f z := by
    intro z lo hi
    suffices h : f 0 ≤ f z by
      have e : f 0 = 0 := by simp [f]; norm_num
      rwa [e] at h
    apply increasing f _ z lo hi
    intro y hy
    obtain ⟨a,b⟩ := hy
    have d := hasDerivAt_id' y
    have hp1 : 1 ≤ p := by linarith
    have h := ((((d.const_mul (p-1)).const_sub 2).mul ((d.const_add 1).rpow_const (Or.inr hp1))).add
      (((d.const_mul (p-1)).const_add 2).mul ((d.const_sub 1).rpow_const (Or.inr hp1)))).const_sub 4
    refine ⟨_,h,?_⟩
    rw [lower (1-y) p (by linarith) hp1, lower (1+y) p (by linarith) hp1]
    nlinarith only [mul_nonneg (show 0 ≤ p+1 by linarith) (slope (p-1) y (by linarith) a b)]
  rcases le_total 0 x with a|a
  · exact sub_nonneg.mp (nonneg x a hx')
  · have h := nonneg (-x) (by linarith) (by linarith)
    simp only [f,mul_neg,sub_neg_eq_add,← sub_eq_add_neg] at h
    linarith only [h]

theorem quadratic (p x : ℝ) (hp : 4 ≤ p) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*(1-x)^p ≤ 2-2*p*x+p*(p-1)*x*x := by
  let f := fun y : ℝ => 2-2*p*y+p*(p-1)*y*y - 2*(1-y)^p
  suffices h : f 0 ≤ f x by
    have e : f 0 = 0 := by simp [f]
    rw [e] at h
    exact sub_nonneg.mp h
  apply increasing f _ x hx hx'
  intro y hy
  obtain ⟨a,b⟩ := hy
  have d := hasDerivAt_id' y
  have h := (((d.const_mul (2*p)).const_sub 2).add ((d.const_mul (p*(p-1))).mul d)).sub
    (((d.const_sub 1).rpow_const (Or.inr (by linarith : 1 ≤ p))).const_mul 2)
  refine ⟨_,h,?_⟩
  have e := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ -y) (by linarith : 1 ≤ p-1)
  rw [← sub_eq_add_neg] at e
  nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ p by linarith)]
end RealPeaks
