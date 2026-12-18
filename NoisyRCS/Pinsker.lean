import NoisyRCS.Overlap
import NoisyRCS.Witness
import NoisyRCS.Scalar

/-! # Quantum Pinsker inequality for finite-dimensional density matrices

Work in the two eigenbases. Bound the contribution to a Helstrom test
entry by entry, using a scalar lower bound on the entropy remainder.
After summing, unitarity fixes the quadratic cost of the test vector.
The free scalar c is then optimized. No invertibility is needed.
-/

namespace NoisyRCS.Pinsker
open Matrix Real Finset
open scoped ComplexOrder
noncomputable section

variable {d : ℕ}

theorem entry {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a t : ℂ)
    (hs : a ≠ 0 → q = 0 → p = 0) (c : ℝ) :
    6 * c * ((p - q) * (a * star t).re) ≤
      2 * ((p * (log p - log q) - p + q) * Complex.normSq a) +
      3 * c^2 * ((p + 2*q) * Complex.normSq t) := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, Complex.zero_re, mul_zero, map_zero, zero_add]
    have := Complex.normSq_nonneg t
    positivity
  have he := Scalar.entropy_nonneg hp hq (hs ha)
  have h := Scalar.entropy_lower hp hq (hs ha)
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, Complex.normSq_apply]
  linarith only [coordinate hp hq he h a.re t.re c, coordinate hp hq he h a.im t.im c]

theorem test_cost (x y : State d) (T : BasisChange d) :
    (∑ i, ∑ j, (eig x i + 2 * eig y j) * Complex.normSq (T.val i j)) = 3 := by
  have hx : ∑ i, eig x i = 1 := Witness.sum_eigenvalues x
  have hy : ∑ i, eig y i = 1 := Witness.sum_eigenvalues y
  simp_rw [add_mul, sum_add_distrib, sum_row, sum_col, ← mul_sum, hx, hy]
  norm_num

theorem sum_remainder (x y : State d) (hs : Supported x y) :
    (∑ i, ∑ j, (eig x i * (log (eig x i) - log (eig y j)) - eig x i + eig y j) *
      Complex.normSq ((change x y).val i j)) = relative x y hs := by
  have hx : ∑ i, eig x i = 1 := Witness.sum_eigenvalues x
  have hy : ∑ i, eig y i = 1 := Witness.sum_eigenvalues y
  simp_rw [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, sum_row, sum_col, hx, hy]
  unfold relative
  ring

theorem quantum (x y : State d) (hs : Supported x y) :
    2 * td x y ^ 2 ≤ relative x y hs := by
  obtain ⟨T, hT⟩ := Witness.witness x y
  change 2 * td x y = ∑ i, ∑ j,
    (eig x i - eig y j) * ((change x y).val i j * star (T.val i j)).re at hT
  let c := 2 * td x y / 3
  have hm := sum_le_sum (s := Finset.univ) fun i _ =>
    sum_le_sum (s := Finset.univ) fun j _ =>
      entry (x.positive.eigenvalues_nonneg i) (y.positive.eigenvalues_nonneg j)
        ((change x y).val i j) (T.val i j) (hs i j) c
  have ha : 6 * c * (2 * td x y) ≤ 2 * relative x y hs + 3 * c^2 * 3 := by
    conv_lhs => rw [hT]
    rw [← sum_remainder x y hs]
    conv_rhs => rhs; rhs; rw [← test_cost x y T]
    simp only [mul_sum, ← sum_add_distrib]
    exact hm
  unfold c at ha
  linarith only [ha]

end
end NoisyRCS.Pinsker
