module
public import Gap.Law
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section
noncomputable section
namespace Gap
open Real

theorem potentialIntegral (l h s Z : ℝ) :
    (∫ u in (0 : ℝ)..min h s, exp (-l*(h-u)-1) * (l*exp (-l*u)/Z)) =
    l * min h s / exp 1 * (exp (-l*h)/Z) := by
  have eq (u : ℝ) : exp (-l*(h-u)-1) * (l*exp (-l*u)/Z) =
      l * (exp (-l*h) / exp 1) / Z := by
    rw [← exp_sub,show -l*h-1 = -l*(h-u)-1 + -l*u by ring,exp_add]
    ring
  simp only [eq,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem drift (l h s r : ℝ) (hs : 0 < s) (hh : 0 ≤ h) (hr : 1 ≤ r)
    (hl : l*s = 16*r) :
    r ≤ l * min h s / exp 1 - r + 8*r*max (1-exp (-l*(s-h))) 0 := by
  have hp : 0 < l := pos_of_mul_pos_left (by linarith : 0 < l*s) hs.le
  have he := exp_one_lt_d9
  have ep := exp_pos 1
  rcases le_total (s/2) h with h1|h1
  · have low : 2*r ≤ l * min h s / exp 1 := by
      apply (le_div_iff₀ ep).mpr
      have h2 := mul_le_mul_of_nonneg_left (le_min h1 (by linarith : s/2 ≤ s)) hp.le
      nlinarith
    linarith [mul_nonneg (by linarith : 0 ≤ 8*r) (le_max_right (1-exp (-l*(s-h))) 0)]
  · have small : exp (-l*(s-h)) ≤ 1/2 := by
      rw [neg_mul,exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      linarith [add_one_le_exp (l*(s-h))]
    have t := le_max_left (1-exp (-l*(s-h))) 0
    have h2 : 0 ≤ l * min h s / exp 1 := by positivity
    nlinarith
end Gap
