import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar lower bounds for relative entropy

The quadratic remainder uses the asymmetric weight p + 2q. We prove it by
two one-dimensional derivative comparisons, then include zero probabilities
explicitly. The support hypothesis rules out p > 0 = q, where the genuine
divergence is infinite and a real-valued logarithm would be inappropriate.
-/

noncomputable section

namespace NoisyRCS.Scalar

open Real Set

/-- Twice the entropy remainder minus its rational lower bound. -/
private def gap (x : ℝ) :=
  2 * (x * log x - x + 1) - 3 * (x - 1)^2 / (x + 2)

private def slope (x : ℝ) := 2 * log x - 3 + 27 / (x + 2)^2

private theorem gap_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have hd := hasDerivAt_id' x
  have hl := Real.hasDerivAt_log hx.ne'
  have h1 := (((hd.mul hl).sub hd).add_const 1).const_mul 2
  have h2 := ((((hd.sub_const 1).pow 2).const_mul 3).div (hd.add_const 2) (by linarith))
  unfold gap slope
  convert h1.sub h2 using 1
  have hs : 0 < x + 2 := by linarith
  field_simp
  ring

private theorem slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((2 * (x - 1)^2 * (x + 8)) / (x * (x + 2)^3)) x := by
  have hd := hasDerivAt_id' x
  have hl := ((Real.hasDerivAt_log hx.ne').const_mul 2).sub_const 3
  have hr := (hasDerivAt_const x (27 : ℝ)).div ((hd.add_const 2).pow 2)
    (show (x + 2)^2 ≠ 0 by positivity)
  unfold slope
  convert hl.add hr using 1
  have hs : 0 < x + 2 := by linarith
  field_simp
  ring

private theorem slope_mono : MonotoneOn slope (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (slope_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (slope_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(slope_deriv h).deriv]
  positivity

private theorem gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have hz : gap 1 = 0 := by simp [gap]
  have hs : slope 1 = 0 := by norm_num [slope]
  have hm1 : (1 : ℝ) ∈ Ioi 0 := by simp
  rw [← hz]
  rcases le_total x 1 with h | h
  · have hp (t : ℝ) (ht : t ∈ Icc x 1) := hx.trans_le ht.1
    have hm : AntitoneOn gap (Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (fun t ht => (gap_deriv (hp t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (gap_deriv (hp t (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have hu := interior_subset ht
      rw [(gap_deriv (hp t hu)).deriv]
      exact (slope_mono (hp t hu) hm1 hu.2).trans_eq hs
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have hp (t : ℝ) (ht : t ∈ Icc 1 x) := one_pos.trans_le ht.1
    have hm : MonotoneOn gap (Icc 1 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
        (fun t ht => (gap_deriv (hp t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (gap_deriv (hp t (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have hu := interior_subset ht
      rw [(gap_deriv (hp t hu)).deriv]
      exact hs.symm.trans_le (slope_mono hm1 (hp t hu) hu.1)
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Pointwise quadratic lower bound, including the endpoints p = 0 and p = q = 0. -/
theorem entropy_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : q = 0 → p = 0) :
    3 * (p - q)^2 ≤ 2 * (p + 2 * q) * (p * (Real.log p - Real.log q) - p + q) := by
  rcases hp.eq_or_lt with rfl | hp
  · nlinarith [sq_nonneg q]
  have hq' := hq.lt_of_ne (fun he => hp.ne' (hs he.symm))
  have hg := gap_nonneg (div_pos hp hq')
  unfold gap at hg
  rw [log_div hp.ne' hq'.ne', sub_nonneg, div_le_iff₀ (by positivity : 0 < p / q + 2)] at hg
  have h := mul_le_mul_of_nonneg_right hg (sq_nonneg q)
  convert h using 1 <;> field_simp
  ring

/-- The nonnegative entropy remainder under the same support condition. -/
theorem entropy_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : q = 0 → p = 0) :
    0 ≤ p * (Real.log p - Real.log q) - p + q := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [hs rfl]
  exact nonneg_of_mul_nonneg_right
    (le_trans (by positivity) (entropy_lower hp hq.le hs)) (by positivity)

end NoisyRCS.Scalar
