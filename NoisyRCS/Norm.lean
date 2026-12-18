import NoisyRCS.States

/-!
# Operational trace distance and the trace norm

We justify the operational definition in `States` for all finite dimensions.
Binary tests are precisely Hermitian operators E with 0 ≤ E ≤ I. The optimal
test projects onto the positive eigenspace of the difference of the two states.
Its probability gap is half the trace of the positive square root of X†X.
All spectral decompositions are supplied by the Hermitian spectral theorem.
-/

namespace NoisyRCS

open scoped ComplexOrder
noncomputable section

namespace TraceNorm

abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ}

/-- An observable with eigenvalues f in the orthonormal basis U. -/
def spectral (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) : Op d :=
  U.val * Matrix.diagonal (fun i => (f i : ℂ)) * star U.val

lemma spectral_eq {A : Op d} (h : A.IsHermitian) :
    spectral h.eigenvectorUnitary h.eigenvalues = A :=
  h.spectral_theorem.symm

lemma spectral_nonneg (U : Matrix.unitaryGroup (Fin d) ℂ) {f : Fin d → ℝ}
    (hf : ∀ i, 0 ≤ f i) : (spectral U f).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  simpa using hf

lemma spectral_trace (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) :
    (spectral U f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  unfold spectral
  rw [Matrix.trace_mul_cycle, unitary.star_mul_self_of_mem U.2, one_mul, Matrix.trace_diagonal]
  simp

lemma spectral_mul (U : Matrix.unitaryGroup (Fin d) ℂ) (f g : Fin d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  unfold spectral
  rw [Matrix.mul_assoc _ (star U.val), ← Matrix.mul_assoc (star U.val),
    ← Matrix.mul_assoc (star U.val), unitary.star_mul_self_of_mem U.2, one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U.val (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  simp

lemma rotate_spectral (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) :
    star U.val * spectral U f * U.val = Matrix.diagonal (fun i => (f i : ℂ)) := by
  unfold spectral
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary.star_mul_self_of_mem U.2,
    one_mul, Matrix.mul_assoc, unitary.star_mul_self_of_mem U.2, mul_one]

lemma trace_test (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) (M : Op d) :
    (M * spectral U f).trace.re = ∑ i, ((star U.val * M * U.val) i i).re * f i := by
  unfold spectral
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.mul_diagonal]

lemma diag_nonneg {A : Op d} (h : A.PosSemidef) (i : Fin d) : 0 ≤ (A i i).re := by
  have hs : star (Pi.single i 1 : Fin d → ℂ) = (Pi.single i 1 : Fin d → ℂ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  simpa [hs] using h.re_dotProduct_nonneg (Pi.single i 1)

lemma trace_nonneg {A : Op d} (h : A.PosSemidef) : 0 ≤ A.trace.re := by
  simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply]
  exact Finset.sum_nonneg fun i _ => diag_nonneg h i

lemma trace_mul_nonneg {A B : Op d} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have H := trace_nonneg (ha.conjTranspose_mul_mul_same hb.sqrt)
  rwa [hb.posSemidef_sqrt.1, Matrix.trace_mul_cycle,
    hb.sqrt_mul_self, Matrix.trace_mul_comm] at H

end TraceNorm

open TraceNorm

variable {d : ℕ}

/-- Two matrix positivity conditions suffice to build a valid binary test. -/
def Effect.ofBounds (M : Op d) (hp : M.PosSemidef) (hc : (1 - M).PosSemidef) : Effect d where
  mat := M
  hermitian := hp.1
  valid ρ := by
    refine ⟨trace_mul_nonneg hp ρ.positive, ?_⟩
    have H := trace_mul_nonneg hc ρ.positive
    rw [sub_mul, one_mul, Matrix.trace_sub, ρ.normalized, Complex.sub_re, Complex.one_re] at H
    exact sub_nonneg.mp H

/-- Checking an effect on pure states in any orthonormal basis bounds all
its diagonal entries in that basis. -/
theorem Effect.diag_bounds (E : Effect d) (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    ((star U.val * E.mat * U.val) i i).re ∈ Set.Icc (0 : ℝ) 1 := by
  let f : Fin d → ℝ := Pi.single i 1
  have hp : (spectral U f).PosSemidef := by
    apply spectral_nonneg
    intro j
    by_cases hj : j = i <;> simp [f, hj]
  have ht : (spectral U f).trace = 1 := by simp [spectral_trace, f, Pi.single_apply]
  have h := E.valid ⟨spectral U f, hp, ht⟩
  change (E.mat * spectral U f).trace.re ∈ Set.Icc (0 : ℝ) 1 at h
  rw [trace_test] at h
  simpa [f, Pi.single_apply] using h

/-- All operational effects are positive semidefinite. -/
theorem Effect.positive (E : Effect d) : E.mat.PosSemidef := by
  apply E.hermitian.posSemidef_of_eigenvalues_nonneg
  intro i
  have h := (E.diag_bounds E.hermitian.eigenvectorUnitary i).1
  have hh : star E.hermitian.eigenvectorUnitary.val * E.mat * E.hermitian.eigenvectorUnitary.val =
      Matrix.diagonal (fun j => (E.hermitian.eigenvalues j : ℂ)) := by
    simpa only [spectral_eq] using
      rotate_spectral E.hermitian.eigenvectorUnitary E.hermitian.eigenvalues
  simpa [hh] using h

/-- Every operational effect is bounded above by the identity. -/
theorem Effect.complement_positive (E : Effect d) : (1 - E.mat).PosSemidef := by
  let F : Effect d := {
    mat := 1 - E.mat
    hermitian := Matrix.isHermitian_one.sub E.hermitian
    valid := by
      intro ρ
      obtain ⟨hl, hu⟩ := E.valid ρ
      rw [sub_mul, one_mul, Matrix.trace_sub, ρ.normalized, Complex.sub_re, Complex.one_re]
      constructor <;> linarith
  }
  exact F.positive

/-- An orthogonal projector is an effect, with both test outcomes positive. -/
def Effect.projector (P : Op d) (hh : P.IsHermitian) (hi : P * P = P) : Effect d :=
  Effect.ofBounds P
    (by simpa only [hh.eq, hi] using Matrix.posSemidef_conjTranspose_mul_self P)
    (by
      have hh' := Matrix.isHermitian_one.sub hh
      have hi' : (1 - P) * (1 - P) = 1 - P := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
      have ht := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
      rwa [hh'.eq, hi'] at ht)

/-- The trace norm tr √(X†X), using the unique positive square root. -/
def traceNorm (X : Op d) : ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self X).sqrt.trace.re

theorem traceNorm_eq_sum_abs {X : Op d} (h : X.IsHermitian) :
    traceNorm X = ∑ i, |h.eigenvalues i| := by
  let U := h.eigenvectorUnitary
  let f := h.eigenvalues
  have he : spectral U f = X := spectral_eq h
  have hp : (spectral U (fun i => |f i|)).PosSemidef :=
    spectral_nonneg U (fun i => abs_nonneg _)
  have hs : (Matrix.posSemidef_conjTranspose_mul_self X).sqrt =
      spectral U (fun i => |f i|) := by
    apply ((Matrix.posSemidef_conjTranspose_mul_self X).sqrt_eq_iff_eq_sq hp).mpr
    rw [h.eq, ← he, pow_two, spectral_mul, spectral_mul]
    simp only [← pow_two, sq_abs]
  rw [traceNorm, hs, spectral_trace, Complex.ofReal_re]

namespace TraceNorm

/-- Centering each probability at one half uses the tracelessness exactly. -/
lemma weighted_sum_le (f w : Fin d → ℝ) (hz : ∑ i, f i = 0)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    |∑ i, w i * f i| ≤ (∑ i, |f i|) / 2 := by
  have he : ∑ i, (w i - 1/2) * f i = ∑ i, w i * f i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  rw [← he, Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hu⟩ := hw i
  have hb : |w i - 1/2| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (f i))]

def positivePart (f : Fin d → ℝ) (i : Fin d) : ℝ := if 0 < f i then 1 else 0

lemma positivePart_sum (f : Fin d → ℝ) (hz : ∑ i, f i = 0) :
    ∑ i, positivePart f i * f i = (∑ i, |f i|) / 2 := by
  have he : ∑ i, positivePart f i * f i = ∑ i, (|f i| + f i)/2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold positivePart
    split <;> rename_i hh
    · rw [abs_of_pos hh]; ring
    · rw [abs_of_nonpos (not_lt.mp hh)]; ring
  rw [he, ← Finset.sum_div, Finset.sum_add_distrib, hz, add_zero]

lemma spectral_projector (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) :
    spectral U (positivePart f) * spectral U (positivePart f) = spectral U (positivePart f) := by
  rw [spectral_mul]
  apply congrArg (spectral U)
  funext i
  unfold positivePart
  split <;> simp

lemma prob_sub_eq (E : Effect d) (ρ σ : State d) :
    prob E ρ - prob E σ = (E.mat * (ρ.mat - σ.mat)).trace.re := by
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  rfl

lemma traceless_eigensum {X : Op d} (h : X.IsHermitian) (hz : X.trace = 0) :
    ∑ i, h.eigenvalues i = 0 := by
  have H := spectral_trace h.eigenvectorUnitary h.eigenvalues
  rw [spectral_eq, hz] at H
  simpa using congrArg Complex.re H.symm

end TraceNorm

/-- A binary test cannot distinguish two states better than half the trace norm. -/
theorem td_le_half_traceNorm (ρ σ : State d) :
    td ρ σ ≤ traceNorm (ρ.mat - σ.mat) / 2 := by
  have h := ρ.positive.1.sub σ.positive.1
  have hz : (ρ.mat - σ.mat).trace = 0 := by
    rw [Matrix.trace_sub, ρ.normalized, σ.normalized, sub_self]
  rw [traceNorm_eq_sum_abs h]
  apply ciSup_le
  intro E
  rw [prob_sub_eq]
  conv_lhs => rw [← spectral_eq h, trace_test]
  exact weighted_sum_le h.eigenvalues _ (traceless_eigensum h hz)
    (E.diag_bounds h.eigenvectorUnitary)

/-- The positive spectral projector realizes the optimal gap. -/
theorem exists_helstrom_projector (ρ σ : State d) :
    ∃ E : Effect d, E.mat * E.mat = E.mat ∧
      prob E ρ - prob E σ = traceNorm (ρ.mat - σ.mat) / 2 := by
  have h := ρ.positive.1.sub σ.positive.1
  have hz : (ρ.mat - σ.mat).trace = 0 := by
    rw [Matrix.trace_sub, ρ.normalized, σ.normalized, sub_self]
  let U := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hp : (spectral U (positivePart f)).PosSemidef := by
    apply spectral_nonneg
    intro i
    unfold positivePart
    split <;> norm_num
  let E := Effect.projector _ hp.1 (spectral_projector U f)
  refine ⟨E, spectral_projector U f, ?_⟩
  rw [prob_sub_eq, traceNorm_eq_sum_abs h]
  change (spectral U (positivePart f) * (ρ.mat - σ.mat)).trace.re = _
  have he : spectral U f = ρ.mat - σ.mat := spectral_eq h
  conv_lhs => rw [← he, spectral_mul, spectral_trace, Complex.ofReal_re]
  exact positivePart_sum f (traceless_eigensum h hz)

/-- Finite-dimensional Helstrom formula in the normalization of the paper. -/
theorem td_eq_traceNorm (ρ σ : State d) :
    td ρ σ = traceNorm (ρ.mat - σ.mat) / 2 := by
  apply le_antisymm (td_le_half_traceNorm ρ σ)
  obtain ⟨E, _, he⟩ := exists_helstrom_projector ρ σ
  rw [← he]
  exact (le_abs_self _).trans (gap_le_td ρ σ E)

/-! ## Finite measurements

In particular the operational hypothesis in `tv_le_td` holds for every
finite-outcome positive operator-valued measure, including projective
measurements in any basis.
-/

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma TraceNorm.sum_posSemidef {M : ι → Op d} (s : Finset ι) (h : ∀ i, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- Born probabilities for any finite positive operator-valued measure. -/
def bornLaw (M : ι → Op d) (hp : ∀ i, (M i).PosSemidef)
    (ht : ∑ i, M i = 1) (ρ : State d) : Law ι where
  mass i := (M i * ρ.mat).trace.re
  nonneg i := trace_mul_nonneg (hp i) ρ.positive
  total := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ht,
      one_mul, ρ.normalized, Complex.one_re]

/-- Every event has an effect, obtained by adding its POVM elements. -/
theorem bornLaw_measurement (M : ι → Op d) (hp : ∀ i, (M i).PosSemidef)
    (ht : ∑ i, M i = 1) : Measurement (bornLaw M hp ht) := by
  classical
  intro A
  have hc : (1 - ∑ i ∈ A, M i).PosSemidef := by
    have H := TraceNorm.sum_posSemidef Aᶜ hp
    have he := Finset.sum_add_sum_compl A M
    rw [ht] at he
    rw [← he, add_sub_cancel_left]
    exact H
  refine ⟨Effect.ofBounds _ (TraceNorm.sum_posSemidef A hp) hc, ?_⟩
  intro ρ
  change (∑ i ∈ A, (M i * ρ.mat).trace.re) = ((∑ i ∈ A, M i) * ρ.mat).trace.re
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem bornLaw_tv_le (M : ι → Op d) (hp : ∀ i, (M i).PosSemidef)
    (ht : ∑ i, M i = 1) (ρ σ : State d) :
    tv (bornLaw M hp ht ρ) (bornLaw M hp ht σ) ≤ traceNorm (ρ.mat - σ.mat) / 2 := by
  rw [← td_eq_traceNorm]
  exact tv_le_td (bornLaw_measurement M hp ht) ρ σ

/-! ## Contraction under positive trace-preserving maps -/

/-- A column of the unitary U, represented as a pure state. -/
def TraceNorm.basisState (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) : State d where
  mat := spectral U (Pi.single i 1)
  positive := by
    apply spectral_nonneg
    intro j
    rw [Pi.single_apply]
    split <;> norm_num
  normalized := by simp [spectral_trace, Pi.single_apply]

theorem TraceNorm.spectral_sum (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) :
    spectral U f = ∑ i, (f i : ℂ) • (basisState U i).mat := by
  have he : Matrix.diagonal (fun i => (f i : ℂ)) =
      ∑ i : Fin d, (f i : ℂ) • Matrix.diagonal
        (fun j => (((Pi.single i 1 : Fin d → ℝ) j) : ℂ)) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · rw [Finset.sum_eq_single b]
      · simp [hab]
      · intro j _ hj
        simp [hab, Ne.symm hj]
      · simp
    · simp [hab]
  unfold spectral
  rw [he, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, basisState, spectral]

/-- Images of an input pair under the same positive trace-preserving linear
map cannot be more distinguishable. This also applies to an amplified
channel whenever positivity and trace preservation hold on the joint system. -/
theorem td_contraction {e : ℕ} (T : Op d →ₗ[ℂ] Op e)
    (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (ht : ∀ X, (T X).trace = X.trace) (ρ σ : State d) :
    td ⟨T ρ.mat, hp _ ρ.positive, (ht _).trans ρ.normalized⟩
       ⟨T σ.mat, hp _ σ.positive, (ht _).trans σ.normalized⟩ ≤ td ρ σ := by
  have h := ρ.positive.1.sub σ.positive.1
  have hz : (ρ.mat - σ.mat).trace = 0 := by
    rw [Matrix.trace_sub, ρ.normalized, σ.normalized, sub_self]
  let U := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hs : ρ.mat - σ.mat = ∑ i, (f i : ℂ) • (basisState U i).mat :=
    (spectral_eq h).symm.trans (spectral_sum U f)
  let output (i : Fin d) : State e :=
    ⟨T (basisState U i).mat, hp _ (basisState U i).positive,
      (ht _).trans (basisState U i).normalized⟩
  apply ciSup_le
  intro E
  let w := fun i => prob E (output i)
  have he : (E.mat * (T ρ.mat - T σ.mat)).trace.re = ∑ i, w i * f i := by
    rw [← map_sub, hs, map_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rfl
  rw [prob_sub_eq, td_eq_traceNorm, traceNorm_eq_sum_abs h]
  change |(E.mat * (T ρ.mat - T σ.mat)).trace.re| ≤ _
  rw [he]
  exact weighted_sum_le f w (traceless_eigensum h hz) (fun i => E.valid (output i))

end
end NoisyRCS
