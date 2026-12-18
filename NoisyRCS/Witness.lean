import NoisyRCS.Norm

/-!
# Unitary witness for trace distance in two eigenbases

Given an optimal binary projection P, its reflection H = 2P − I is unitary.
Represent H in the eigenbases of the two states, one for its rows and the
other for its columns. This expresses the trace distance in the same indices
as the eigenvalues and squared overlaps used in the entropy comparison.
-/

namespace NoisyRCS.Witness

open TraceNorm
open scoped Matrix ComplexOrder
noncomputable section

variable {d : ℕ}

theorem sum_eigenvalues (x : State d) : ∑ i, x.positive.1.eigenvalues i = 1 := by
  have H := spectral_trace x.positive.1.eigenvectorUnitary x.positive.1.eigenvalues
  rw [spectral_eq, x.normalized] at H
  simpa using congrArg Complex.re H.symm

/-- The polar sign can be taken unitary even when the difference is singular. -/
theorem sign_witness (x y : State d) :
    ∃ H : Matrix.unitaryGroup (Fin d) ℂ,
      2 * td x y = ((x.mat - y.mat) * star H.val).trace.re := by
  obtain ⟨P, hi, he⟩ := exists_helstrom_projector x y
  rw [← td_eq_traceNorm] at he
  let R := P.mat + P.mat - 1
  have hr : star R = R := by
    have hh : star P.mat = P.mat := P.hermitian.eq
    simp only [R, star_sub, star_add, star_one, hh]
  have hrp : R * P.mat = P.mat := by
    rw [show R = P.mat + P.mat - 1 by rfl, sub_mul, add_mul, hi, one_mul, add_sub_cancel_right]
  have hu : R ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', hr]
    calc
      _ = R * P.mat + R * P.mat - R := by
        change R * (P.mat + P.mat - 1) = _
        rw [mul_sub, mul_add, mul_one]
      _ = 1 := by rw [hrp]; exact sub_sub_cancel _ _
  refine ⟨⟨R, hu⟩, ?_⟩
  change 2 * td x y = ((x.mat - y.mat) * star R).trace.re
  rw [hr, Matrix.trace_mul_comm]
  unfold R
  rw [sub_mul, add_mul, one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
    x.normalized, y.normalized, sub_self, sub_zero, Complex.add_re]
  rw [prob_sub_eq] at he
  linarith only [he]

/-- Changing the left and right bases together preserves the trace pairing. -/
theorem pairing (U V H : Matrix.unitaryGroup (Fin d) ℂ) (X : Op d) :
    ((star U.val * X * V.val) * star (star U.val * H.val * V.val)).trace =
      (X * star H.val).trace := by
  rw [Matrix.star_mul, Matrix.star_mul, star_star, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ V.val, unitary.mul_star_self_of_mem V.2, mul_one,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary.mul_star_self_of_mem U.2, one_mul]

lemma left_action (U : Matrix.unitaryGroup (Fin d) ℂ) (p : Fin d → ℝ) :
    star U.val * spectral U p = Matrix.diagonal (fun i => (p i : ℂ)) * star U.val := by
  unfold spectral
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary.star_mul_self_of_mem U.2, one_mul]

lemma right_action (V : Matrix.unitaryGroup (Fin d) ℂ) (q : Fin d → ℝ) :
    spectral V q * V.val = V.val * Matrix.diagonal (fun j => (q j : ℂ)) := by
  unfold spectral
  rw [Matrix.mul_assoc, unitary.star_mul_self_of_mem V.2, mul_one]

lemma difference_entry (U V : Matrix.unitaryGroup (Fin d) ℂ) (p q : Fin d → ℝ)
    (i j : Fin d) :
    (star U.val * (spectral U p - spectral V q) * V.val) i j =
      ((p i - q j : ℝ) : ℂ) * (star U.val * V.val) i j := by
  rw [mul_sub, sub_mul, left_action, Matrix.mul_assoc, Matrix.mul_assoc _ (spectral V q),
    right_action, ← Matrix.mul_assoc (star U.val) V.val, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring


/-- The witness works in any pair of orthonormal eigenbases, including at
degenerate spectra. -/
theorem witness_in_bases (x y : State d) (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (p q : Fin d → ℝ) (hx : spectral U p = x.mat) (hy : spectral V q = y.mat) :
    ∃ T : Matrix.unitaryGroup (Fin d) ℂ,
      2 * td x y = ∑ i, ∑ j, (p i - q j) *
        (((U.valᴴ * V.val) i j) * star (T.val i j)).re := by
  obtain ⟨H, hh⟩ := sign_witness x y
  let T := star U * H * V
  have ht : T.val = star U.val * H.val * V.val := rfl
  refine ⟨T, ?_⟩
  rw [hh, ← pairing U V H, ← ht, ← hx, ← hy]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [difference_entry, Matrix.star_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.star_eq_conjTranspose]

/-- Twice the operational trace distance as a real overlap sum. -/
theorem witness (x y : State d) :
    ∃ T : Matrix.unitaryGroup (Fin d) ℂ,
      2 * td x y = ∑ i, ∑ j,
        (x.positive.1.eigenvalues i - y.positive.1.eigenvalues j) *
          (((x.positive.1.eigenvectorUnitary.valᴴ * y.positive.1.eigenvectorUnitary.val) i j) *
            star (T.val i j)).re :=
  witness_in_bases x y _ _ _ _ (spectral_eq x.positive.1) (spectral_eq y.positive.1)

end
end NoisyRCS.Witness
