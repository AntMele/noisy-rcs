import NoisyRCS.States

/-! # The eigenbasis expansion of relative entropy

The row and column sums are exact. No commutation of the two states is
required. Relative entropy is used only with a support inclusion proof.
-/

namespace NoisyRCS.Pinsker
open Matrix Real Finset
open scoped ComplexOrder
noncomputable section

variable {d : ℕ}

abbrev BasisChange (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

theorem row (U : BasisChange d) (i : Fin d) : ∑ j, Complex.normSq (U.val i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have h := congrArg (fun M => M i i) (unitary.mul_star_self_of_mem U.2)
  simpa only [star_eq_conjTranspose, mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, one_apply_eq] using h

theorem col (U : BasisChange d) (j : Fin d) : ∑ i, Complex.normSq (U.val i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have h := congrArg (fun M => M j j) (unitary.star_mul_self_of_mem U.2)
  simp only [star_eq_conjTranspose, mul_apply, conjTranspose_apply, Complex.star_def,
    one_apply_eq] at h
  simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj] at h
  exact h

theorem sum_row (U : BasisChange d) (p : Fin d → ℝ) :
    (∑ i, ∑ j, p i * Complex.normSq (U.val i j)) = ∑ i, p i := by
  simp_rw [← mul_sum, row, mul_one]

theorem sum_col (U : BasisChange d) (q : Fin d → ℝ) :
    (∑ i, ∑ j, q j * Complex.normSq (U.val i j)) = ∑ j, q j := by
  rw [sum_comm]
  simp_rw [← mul_sum, col, mul_one]

def eig (x : State d) : Fin d → ℝ := x.positive.1.eigenvalues

def change (x y : State d) : BasisChange d :=
  star x.positive.1.eigenvectorUnitary * y.positive.1.eigenvectorUnitary

/-- A positive-eigenvalue vector of x is orthogonal to the kernel of y. -/
def Supported (x y : State d) : Prop :=
  ∀ i j, (change x y).val i j ≠ 0 → eig y j = 0 → eig x i = 0

/-- Umegaki relative entropy in the two eigenbases, with natural logarithms.
The domain proof rules out the infinite case. -/
def relative (x y : State d) (_ : Supported x y) : ℝ :=
  ∑ i, ∑ j, eig x i * (log (eig x i) - log (eig y j)) *
    Complex.normSq ((change x y).val i j)

/-- Completing the square for a single real coordinate of a matrix entry. -/
theorem coordinate {p q e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : 3 * (p-q)^2 ≤ 2 * (p+2*q) * e) (a t c : ℝ) :
    6 * c * ((p - q) * (a * t)) ≤ 2 * (e * (a*a)) + 3 * c^2 * ((p + 2*q) * (t*t)) := by
  rcases (show 0 ≤ p + 2*q by linarith).eq_or_lt with hz | hz
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    rw [hp', hq']
    nlinarith [mul_nonneg he (mul_self_nonneg a)]
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),
    sq_nonneg ((p-q)*a - (p + 2*q)*c*t)]

end
end NoisyRCS.Pinsker
