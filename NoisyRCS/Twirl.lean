import NoisyRCS.Probability
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Twirling a noisy gate (Appendices C and D)

The coordinates are real transfer matrices in a Hermitian basis with
`none` denoting the identity and `some i` a traceless basis element.
`Moments` states the two entrywise design moments from Appendix D.
The proof of the twirl uses only these moments and the trace-preserving
row of the noise. It allows arbitrary non-unital displacement.

The representation of a channel in these coordinates and the design
moments themselves are inputs. We use finite probability laws. The Choi
matrix is given by the output-first expansion in a trace-orthogonal basis.
-/

noncomputable section

namespace NoisyRCS.Twirl

open Matrix
open scoped Kronecker

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]

abbrev Full (ι : Type*) := Matrix (Option ι) (Option ι) ℝ

/-- Adjoint transfer matrix with the identity fixed. -/
def rotate (U : Matrix ι ι ℝ) : Full ι
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => U i j

/-- The gate law on its traceless coordinates, in the notation of Appendix D. -/
structure Moments (μ : Law S) (U : S → Matrix ι ι ℝ) : Prop where
  first : ∀ i j, avg μ (fun s => U s i j) = 0
  second : ∀ i j k l, avg μ (fun s => U s i k * U s j l) =
    if i = j then (if k = l then 1 / (Fintype.card ι : ℝ) else 0) else 0

/-- The identity coefficient of a trace-preserving map is unchanged. -/
def PreservesTrace (G : Full ι) : Prop :=
  ∀ i, G none i = if i = none then 1 else 0

def twirl (μ : Law S) (U : S → Matrix ι ι ℝ) (T : Full ι) : Full ι :=
  fun i j => avg μ fun s => (rotate (U s) * T * (rotate (U s))ᵀ) i j

omit [DecidableEq ι] in
private lemma avg_sum (μ : Law S) (f : S → ι → ℝ) :
    avg μ (fun s => ∑ i, f s i) = ∑ i, avg μ (fun s => f s i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

variable {μ : Law S} {U : S → Matrix ι ι ℝ}

omit [DecidableEq ι] in
@[simp] theorem identity_entry (μ : Law S) (U : S → Matrix ι ι ℝ) (T : Full ι) :
    twirl μ U T none none = T none none := by
  simp [twirl, mul_apply, Fintype.sum_option, rotate]

theorem identity_cross (h : Moments μ U) (T : Full ι) (j : ι) :
    twirl μ U T none (some j) = 0 := by
  simp only [twirl, mul_apply, transpose_apply, Fintype.sum_option, rotate,
    zero_mul, mul_zero, Finset.sum_const_zero, one_mul, add_zero, zero_add]
  simp only [avg_sum, avg_mul, h.first, mul_zero, Finset.sum_const_zero]

theorem cross_identity (h : Moments μ U) (T : Full ι) (i : ι) :
    twirl μ U T (some i) none = 0 := by
  simp only [twirl, mul_apply, transpose_apply, Fintype.sum_option, rotate,
    zero_mul, mul_zero, Finset.sum_const_zero, mul_one, add_zero, zero_add]
  rw [avg_sum]
  apply Finset.sum_eq_zero
  intro k _
  simp only [mul_comm (U _ _ _), avg_mul, h.first, mul_zero]

theorem traceless_entry (h : Moments μ U) (T : Full ι) (i j : ι) :
    twirl μ U T (some i) (some j) =
      if i = j then (∑ k, T (some k) (some k)) / (Fintype.card ι : ℝ) else 0 := by
  simp only [twirl, mul_apply, transpose_apply, Fintype.sum_option, rotate,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_mul]
  simp only [avg_sum, mul_assoc, mul_left_comm (U _ _ _) (T _ _), avg_mul, h.second]
  by_cases hij : i = j
  · simp [hij, mul_ite, div_eq_mul_inv, Finset.sum_mul]
  · simp [hij]

/-- The transfer matrix of the depolarizing map with traceless eigenvalue a. -/
def depolarizing (a : ℝ) : Full ι :=
  diagonal (fun i => if i = none then 1 else a)

theorem gram_identity {G : Full ι} (hG : PreservesTrace G) : (G * Gᵀ) none none = 1 := by
  simp [mul_apply, hG _]

/-- Matrix form of the backward-channel twirl. No symmetry of G is needed. -/
theorem gram_twirl (h : Moments μ U) {G : Full ι} (hG : PreservesTrace G) :
    twirl μ U (G * Gᵀ) =
      depolarizing (((G * Gᵀ).trace - 1) / (Fintype.card ι : ℝ)) := by
  ext i j
  cases i <;> cases j
  · simp [depolarizing, gram_identity hG]
  · simp [depolarizing, identity_cross h]
  · simp [depolarizing, cross_identity h]
  · rw [traceless_entry h]
    simp [depolarizing, diagonal_apply, trace, Fintype.sum_option, gram_identity hG]

/-! ### The backward channel with a classical gate record -/

/-- One conditional backward map. Transpose is the Hilbert–Schmidt adjoint
in equally normalized Hermitian coordinates. -/
def backward (G : Full ι) (V : Matrix ι ι ℝ) : Full ι :=
  (rotate V * G)ᵀ

theorem backward_unital {G : Full ι} (hG : PreservesTrace G) (V : Matrix ι ι ℝ)
    (i : Option ι) :
    backward G V i none = if i = none then 1 else 0 := by
  simp [backward, mul_apply, Fintype.sum_option, rotate, hG _]

/-- Although its individual branches may change trace, their average
preserves the identity coefficient, which is proportional to trace. -/
theorem backward_average (h : Moments μ U) {G : Full ι} (hG : PreservesTrace G)
    (x : Option ι → ℝ) :
    avg μ (fun s => (backward G (U s) *ᵥ x) none) = x none := by
  have off (i : ι) : avg μ (fun s => backward G (U s) none (some i)) = 0 := by
    simp only [backward, transpose_apply, mul_apply, Fintype.sum_option, rotate, zero_mul,
      zero_add, avg_sum]
    apply Finset.sum_eq_zero
    intro k _
    simp only [mul_comm (U _ _ _), avg_mul, h.first, mul_zero]
  simp only [mulVec, dotProduct, Fintype.sum_option, avg_add, avg_sum,
    backward_unital hG, if_true, one_mul, avg_const]
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_comm _ (x _), avg_mul, off, mul_zero]

/-- Matrix of B*B for the backward channel including its classical record. -/
def normal (μ : Law S) (U : S → Matrix ι ι ℝ) (G : Full ι) : Full ι :=
  fun i j => avg μ fun s => ((backward G (U s))ᵀ * backward G (U s)) i j

omit [DecidableEq ι] in
theorem normal_eq_twirl (μ : Law S) (U : S → Matrix ι ι ℝ) (G : Full ι) :
    normal μ U G = twirl μ U (G * Gᵀ) := by
  ext i j
  simp only [normal, backward, transpose_transpose, transpose_mul, twirl, Matrix.mul_assoc]

/-- The traceless coordinates are multiplied by a and the identity coefficient
is preserved. This acts on arbitrary inputs, including traceless inputs. -/
theorem depolarizing_action (a : ℝ) (x : Option ι → ℝ) (i : Option ι) :
    (depolarizing a *ᵥ x) i =
      a * x i + (1 - a) * (if i = none then x none else 0) := by
  rw [depolarizing, mulVec_diagonal]
  cases i <;> simp
  ring

/-! ### The Choi coefficient -/

variable {d : ℕ}

abbrev BasisMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Trace-orthogonality with the paper's normalization. -/
def Orthogonal (F : Option ι → BasisMatrix d) : Prop :=
  ∀ i j, (F i * F j).trace = if i = j then (d : ℂ) else 0

def tensorTerm (F : Option ι → BasisMatrix d) (ij : Option ι × Option ι) :=
  F ij.1 ⊗ₖ (F ij.2)ᵀ

/-- Normalized Choi expansion. The first tensor factor is the output. -/
def choi (F : Option ι → BasisMatrix d) (G : Full ι) :=
  (1 / (d : ℂ)^2) • ∑ ij : Option ι × Option ι, (G ij.1 ij.2 : ℂ) • tensorTerm F ij

/-- Action of the linear map with transfer coefficients G in the specified
basis. Trace-orthogonality supplies the factor 1/d. -/
def channel (F : Option ι → BasisMatrix d) (G : Full ι) (X : BasisMatrix d) :=
  (1 / (d : ℂ)) • ∑ ij : Option ι × Option ι,
    ((G ij.1 ij.2 : ℂ) * (F ij.2 * X).trace) • F ij.1

theorem channel_basis {F : Option ι → BasisMatrix d} (hd : 0 < d) (hF : Orthogonal F)
    (G : Full ι) (j : Option ι) :
    channel F G (F j) = ∑ i, (G i j : ℂ) • F i := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext k l
  simp only [channel, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, hF _ _, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

private theorem trace_unit (X : BasisMatrix d) (i j : Fin d) :
    (X * Matrix.single i j 1).trace = X j i := by
  unfold Matrix.trace
  rw [Finset.sum_eq_single j]
  · simp [mul_single_apply_same]
  · intro k _ hkj
    exact mul_single_apply_of_ne 1 i j k k hkj X
  · simp

omit [DecidableEq ι] in
/-- Entrywise identification with the standard normalized Choi matrix
J = (1/d) ∑ᵢⱼ G(Eᵢⱼ) ⊗ Eᵢⱼ, with output and input in that order. -/
theorem choi_entry (F : Option ι → BasisMatrix d) (G : Full ι) (i j k l : Fin d) :
    choi F G (k, i) (l, j) =
      (1 / (d : ℂ)) * channel F G (Matrix.single i j 1) k l := by
  simp only [choi, channel, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    tensorTerm, kronecker_apply, transpose_apply, trace_unit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The coefficient condition on the first row implies trace preservation
on every matrix, including off-diagonal matrix units. -/
theorem channel_trace {F : Option ι → BasisMatrix d} (hd : 0 < d) (hF : Orthogonal F)
    (h0 : F none = 1) {G : Full ι} (hG : PreservesTrace G) (X : BasisMatrix d) :
    (channel F G X).trace = X.trace := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf (i : Option ι) : (F i).trace = if i = none then (d : ℂ) else 0 := by
    simpa [h0] using hF i none
  simp only [channel, Fintype.sum_prod_type, trace_smul, trace_sum, smul_eq_mul, hf]
  rw [Fintype.sum_option]
  simp [hG _, h0, Fintype.sum_option]
  field_simp

/-- Tracing out the output yields the maximally mixed input marginal. -/
theorem choi_marginal {F : Option ι → BasisMatrix d} (hd : 0 < d) (hF : Orthogonal F)
    (h0 : F none = 1) {G : Full ι} (hG : PreservesTrace G) (i j : Fin d) :
    ∑ k, choi F G (k, i) (k, j) = if i = j then 1 / (d : ℂ) else 0 := by
  simp only [choi_entry, ← Finset.mul_sum]
  change 1 / (d : ℂ) * (channel F G (Matrix.single i j 1)).trace = _
  rw [channel_trace hd hF h0 hG]
  simp [Matrix.trace, Matrix.single, ite_and, mul_ite, eq_comm]

theorem choi_normalized {F : Option ι → BasisMatrix d} (hd : 0 < d) (hF : Orthogonal F)
    (h0 : F none = 1) {G : Full ι} (hG : PreservesTrace G) : (choi F G).trace = 1 := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [trace, Fintype.sum_prod_type, Finset.sum_comm]
  simp [choi_marginal hd hF h0 hG, hn]

omit [Fintype ι] in
theorem tensor_orthogonal {F : Option ι → BasisMatrix d} (hF : Orthogonal F)
    (ij kl : Option ι × Option ι) :
    (tensorTerm F ij * tensorTerm F kl).trace =
      if ij = kl then (d : ℂ)^2 else 0 := by
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  simp only [tensorTerm, ← mul_kronecker_mul, trace_kronecker,
    ← transpose_mul, trace_transpose, hF _ _, Prod.mk.injEq]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, Ne.symm, pow_two]

omit [DecidableEq ι] in
private theorem gram_trace (G : Full ι) :
    ((G * Gᵀ).trace : ℂ) = ∑ ij : Option ι × Option ι, (G ij.1 ij.2 : ℂ)^2 := by
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, pow_two]

/-- Squared Hilbert–Schmidt norm of the real transfer matrix equals d²
times the trace of the square of the normalized Choi expansion. -/
theorem choi_trace {F : Option ι → BasisMatrix d} (hd : 0 < d) (hF : Orthogonal F)
    (G : Full ι) :
    ((G * Gᵀ).trace : ℂ) = (d : ℂ)^2 * ((choi F G)^2).trace := by
  rw [gram_trace, pow_two (choi F G)]
  unfold choi
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_sum, trace_smul, smul_eq_mul, tensor_orthogonal hF]
  simp only [mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- The one-gate twirl of Lemma C.2 in normalized transfer coordinates.
With `F` the operator basis and `G` trace preserving, the resulting scalar
is exactly the Choi-purity expression appearing in Lemma C.2. -/
theorem choi_twirl {F : Option ι → BasisMatrix d} (hd : 2 ≤ d) (hF : Orthogonal F)
    (hcard : Fintype.card ι + 1 = d^2) (h : Moments μ U)
    {G : Full ι} (hG : PreservesTrace G) :
    twirl μ U (G * Gᵀ) =
      depolarizing (((d : ℝ)^2 * ((choi F G)^2).trace.re - 1) / ((d : ℝ)^2 - 1)) := by
  have hc : (Fintype.card ι : ℝ) + 1 = (d : ℝ)^2 := by exact_mod_cast hcard
  have ht := congrArg Complex.re (choi_trace (by omega : 0 < d) hF G)
  have he : (d : ℂ)^2 = (((d : ℝ)^2 : ℝ) : ℂ) := by simp
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht
  rw [gram_twirl h hG, ht, ← hc, add_sub_cancel_right]

/-- The superoperator trace includes the identity contribution even for
non-unital noise. -/
theorem gram_trace_lower {G : Full ι} (hG : PreservesTrace G) : 1 ≤ (G * Gᵀ).trace := by
  rw [Matrix.trace, Fintype.sum_option, diag_apply, gram_identity hG]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  simp only [diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- B*B tensored with an arbitrary reference. The slice x(none,r) is left
unchanged. All other coordinates are multiplied by the Choi coefficient.
This is the transfer-coordinate form of the depolarizing map in Lemma C.2. -/
theorem normal_with_reference {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Option ι → BasisMatrix d} (hd : 2 ≤ d) (hF : Orthogonal F)
    (hcard : Fintype.card ι + 1 = d^2) (h : Moments μ U)
    {G : Full ι} (hG : PreservesTrace G)
    (x : Option ι × κ → ℝ) (i : Option ι) (r : κ) :
    let a := ((d : ℝ)^2 * ((choi F G)^2).trace.re - 1) / ((d : ℝ)^2 - 1)
    ((normal μ U G ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) (i, r) =
      a * x (i, r) + (1 - a) * (if i = none then x (none, r) else 0) := by
  intro a
  rw [normal_eq_twirl, choi_twirl hd hF hcard h hG]
  change ((depolarizing a ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) (i, r) = _
  apply Eq.trans _ (depolarizing_action a (fun j => x (j, r)) i)
  simp [mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

/-- Range of the twirl parameter. The upper bound on the Choi purity
is the only input beyond the trace-orthogonal representation. -/
theorem coefficient_range {F : Option ι → BasisMatrix d} (hd : 2 ≤ d) (hF : Orthogonal F)
    {G : Full ι} (hG : PreservesTrace G) (hp : ((choi F G)^2).trace.re ≤ 1) :
    ((d : ℝ)^2 * ((choi F G)^2).trace.re - 1) / ((d : ℝ)^2 - 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := congrArg Complex.re (choi_trace (by omega : 0 < d) hF G)
  have he : (d : ℂ)^2 = (((d : ℝ)^2 : ℝ) : ℂ) := by simp
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at ht
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ)^2 - 1 := by nlinarith
  refine ⟨div_nonneg (sub_nonneg.mpr ((gram_trace_lower hG).trans_eq ht)) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos, one_mul]
  exact sub_le_sub_right (mul_le_of_le_one_right (sq_nonneg _) hp) _

end NoisyRCS.Twirl
