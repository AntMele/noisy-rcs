import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Qubit estimates for one noisy wire (Appendices B and C)

The input is a real affine Bloch map sending the closed unit ball into itself.
This assumption is weaker than being a completely positive, trace-preserving
qubit channel. We use six antipodal inputs in place of integration over Haar
measure. The argument works with a general real linear part, even in a fixed
basis where successive applications of the map are not diagonal.

We compute the normalized Choi purity in these coordinates, control all powers
of the wire map and derive the numerical lower bounds on the one- and two-wire
entropy loss coefficients. The entropy inequality in which these coefficients
occur is separate from these estimates. To characterize the zero-strength
endpoint we also require positivity of the explicit Choi matrix. The result
uses unitary conjugation on the four matrix units. We do not derive the
Bloch representation from an abstract channel.
-/

noncomputable section

namespace NoisyRCS.Noise

open Matrix

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Squared Euclidean length. -/
def sqLen (x : Vec) : ℝ := ∑ i, (x i)^2

/-- Squared Frobenius norm. -/
def frobSq (B : Mat) : ℝ := ∑ i, sqLen (B.col i)

/-- Noise strength, one minus the unitarity. -/
def strength (B : Mat) : ℝ := 1 - frobSq B / 3

/-- Inside the Bloch ball the affine action sends states to states. -/
def PreservesBall (t : Vec) (B : Mat) : Prop :=
  ∀ x : Vec, sqLen x ≤ 1 → sqLen (t + B *ᵥ x) ≤ 1

/-- Displacement after repeated application of the same affine map. -/
def drift (t : Vec) (B : Mat) : ℕ → Vec
  | 0 => 0
  | k + 1 => t + B *ᵥ drift t B k

variable {t : Vec} {B : Mat}

lemma sqLen_nonneg (x : Vec) : 0 ≤ sqLen x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_nonneg (A : Mat) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => sqLen_nonneg _

lemma sqLen_smul (r : ℝ) (x : Vec) : sqLen (r • x) = r^2 * sqLen x := by
  simp [sqLen, Finset.mul_sum, mul_pow]

lemma sqLen_neg (x : Vec) : sqLen (-x) = sqLen x := by simp [sqLen]

lemma parallelogram (x y : Vec) :
    sqLen (x + y) + sqLen (x + (-y)) = 2 * (sqLen x + sqLen y) := by
  unfold sqLen
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

/-- A useful joint estimate from the two antipodal inputs x and -x. -/
theorem antipodal (h : PreservesBall t B) (x : Vec) (hx : sqLen x ≤ 1) :
    sqLen t + sqLen (B *ᵥ x) ≤ 1 := by
  have hn := h (-x) (by rwa [sqLen_neg])
  rw [Matrix.mulVec_neg] at hn
  linarith only [parallelogram t (B *ᵥ x), hn, h x hx]

/-- Every iterate is a ball map, with linear part Bᵏ. -/
theorem iterate_ball (h : PreservesBall t B) (k : ℕ) :
    PreservesBall (drift t B k) (B^k) := by
  induction k with
  | zero =>
    intro x hx
    simpa [drift] using hx
  | succ k ih =>
    intro x hx
    have H := h _ (ih x hx)
    rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', ← add_assoc, ← drift] at H

/-- Average the antipodal estimate over the three coordinate axes. -/
theorem ball_budget (h : PreservesBall t B) :
    3 * sqLen t + frobSq B ≤ 3 := by
  have he (j : Fin 3) : sqLen t + sqLen (B.col j) ≤ 1 := by
    rw [← Matrix.mulVec_single_one]
    apply antipodal h
    simp [sqLen, Pi.single_apply]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  simpa [Finset.sum_add_distrib, frobSq] using hs

theorem strength_bounds (h : PreservesBall t B) :
    0 ≤ strength B ∧ strength B ≤ 1 := by
  unfold strength
  constructor <;> linarith only [ball_budget h, sqLen_nonneg t, frobSq_nonneg B]

/-- Nonexpansiveness of the linear part without any unitality assumption. -/
theorem linear_contraction (h : PreservesBall t B) (x : Vec) :
    sqLen (B *ᵥ x) ≤ sqLen x := by
  rcases (sqLen_nonneg x).eq_or_lt with hz | hp
  · have hx : x = 0 := by
      funext i
      have hi : (x i)^2 ≤ sqLen x :=
        Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      change x i = 0
      nlinarith
    simp [hx]
  · let r := (Real.sqrt (sqLen x))⁻¹
    have he : r^2 = (sqLen x)⁻¹ := by
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt hp.le]
    have hn : sqLen (r • x) ≤ 1 := by
      rw [sqLen_smul, he, inv_mul_cancel₀ hp.ne']
    have hv := antipodal h _ hn
    rw [Matrix.mulVec_smul, sqLen_smul, he, ← div_eq_inv_mul] at hv
    have hq : sqLen (B *ᵥ x) / sqLen x ≤ 1 := by linarith only [hv, sqLen_nonneg t]
    simpa using (div_le_iff₀ hp).mp hq

theorem frobSq_mul_le (h : PreservesBall t B) (A : Mat) :
    frobSq (B * A) ≤ frobSq A := by
  apply Finset.sum_le_sum
  intro j _
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  exact linear_contraction h _

theorem power_strength (h : PreservesBall t B) {k : ℕ} (hk : 1 ≤ k) :
    strength B ≤ strength (B^k) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ']
    unfold strength at *
    linarith only [frobSq_mul_le h (B^k), ih]

/-- The factor 2/3 is q/(q+1) for q=2, with no loss in the power estimate. -/
theorem wire_loss (h : PreservesBall t B) {k : ℕ} (hk : 1 ≤ k) :
    (2 / 3) * strength B ≤ 1 - (frobSq (B^k) + sqLen (drift t B k)) / 3 := by
  have hpow := power_strength h hk
  unfold strength at *
  linarith only [hpow, ball_budget (iterate_ball h k)]

/-! ## Choi purity in the Pauli basis -/

open Complex (I)

/-- A 2 × 2 block, scaled by the normalization of the two-qubit Choi matrix. -/
def pauliBlock (a : ℂ) (v : Fin 3 → ℂ) (i j : Fin 2) : ℂ :=
  (if i = j then a + (if i = 0 then v 2 else -v 2)
   else v 0 + (if i = 0 then -I else I) * v 1) / 4

lemma block_pair (a b : ℂ) (x y : Fin 3 → ℂ) :
    (∑ i, ∑ j, pauliBlock a x i j * pauliBlock b y j i)
      = (a*b + ∑ k, x k * y k) / 8 := by
  simp [Fin.sum_univ_succ, pauliBlock]
  linear_combination (-(x 1 * y 1) / 8) * Complex.I_sq

def coeff (t : Vec) (B : Mat) (a b : Fin 2) (u : Fin 3) : ℂ :=
  if a = b then (t u : ℂ) + if a = 0 then (B u 2 : ℂ) else -(B u 2 : ℂ)
  else (B u 0 : ℂ) + (if a = 0 then I else -I) * (B u 1 : ℂ)

abbrev Pair := Fin 2 × Fin 2

/-- Normalized Choi matrix, reference first. The diagonal blocks come from
the inputs (I ± Z)/2, the off-diagonal blocks from (X ± iY)/2. -/
def choi (t : Vec) (B : Mat) : Matrix Pair Pair ℂ :=
  Matrix.of fun i j =>
    pauliBlock (if i.1 = j.1 then 1 else 0) (coeff t B i.1 j.1) i.2 j.2

/-- Real matrix expression for the Choi purity. -/
def purity (t : Vec) (B : Mat) : ℝ := ((choi t B * choi t B).trace).re

private lemma trace_blocks (M : Matrix Pair Pair ℂ) :
    (M * M).trace = ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      M (a,i) (b,j) * M (b,j) (a,i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

set_option maxHeartbeats 600000 in
theorem trace_choi_sq (t : Vec) (B : Mat) :
    (choi t B * choi t B).trace = (((1 + sqLen t + frobSq B) / 4 : ℝ) : ℂ) := by
  rw [trace_blocks]
  have hb (a b : Fin 2) :
      (∑ i : Fin 2, ∑ j : Fin 2, choi t B (a,i) (b,j) * choi t B (b,j) (a,i)) =
        ((if a = b then 1 else 0) * (if b = a then 1 else 0)
        + ∑ k, coeff t B a b k * coeff t B b a k) / 8 := by
    simp only [choi, Matrix.of_apply]
    exact block_pair (if a=b then 1 else 0) (if b=a then 1 else 0)
      (coeff t B a b) (coeff t B b a)
  simp only [hb]
  simp [Fin.sum_univ_succ, coeff, sqLen, frobSq, Matrix.col_apply]
  linear_combination
    ((-((B 0 1 : ℂ)^2 + (B 1 1 : ℂ)^2 + (B 2 1 : ℂ)^2)) / 4) * Complex.I_sq

theorem purity_formula (t : Vec) (B : Mat) :
    purity t B = (1 + sqLen t + frobSq B) / 4 := by
  rw [purity, trace_choi_sq, Complex.ofReal_re]

theorem power_purity (h : PreservesBall t B) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ purity (drift t B k) (B^k) ∧
    purity (drift t B k) (B^k) ≤ 1 - strength B / 2 := by
  rw [purity_formula]
  constructor
  · linarith only [sqLen_nonneg (drift t B k), frobSq_nonneg (B^k)]
  · linarith only [wire_loss h hk]

open scoped Kronecker

/-- Two incoming wires, with output and reference indices grouped by wire. -/
def pairPurity (t : Vec) (B : Mat) (k l : ℕ) : ℝ :=
  let J := choi (drift t B k) (B^k) ⊗ₖ choi (drift t B l) (B^l)
  (J * J).trace.re

lemma pairPurity_mul (t : Vec) (B : Mat) (k l : ℕ) :
    pairPurity t B k l = purity (drift t B k) (B^k) * purity (drift t B l) (B^l) := by
  dsimp only [pairPurity]
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_choi_sq, trace_choi_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re, purity_formula, purity_formula]

theorem pairPurity_le (h : PreservesBall t B) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    pairPurity t B k l ≤ 1 - 3 * strength B / 4 := by
  rw [pairPurity_mul]
  obtain ⟨hl₀, hl₁⟩ := power_purity h hl
  obtain ⟨hp₀, hp₁⟩ := strength_bounds h
  have hh := mul_le_mul (power_purity h hk).2 hl₁ hl₀ (by linarith only [hp₁])
  linarith only [hh, mul_nonneg hp₀ (sub_nonneg.mpr hp₁)]

/-! ## Constant in the gate contraction estimate (Appendix C) -/

/-- For one or two qubits the paper sets C_d = 16. The argument is the
normalized purity tr(J²), not the noise strength p. -/
def kappa (u : ℝ) : ℝ := 32 / (45 * Real.log 16) * (1 - u)

theorem kappa_lower {u : ℝ} (hu : u ≤ 1) : (1 - u) / 4 ≤ kappa u := by
  have hp : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have he : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have hc : 1 / 4 ≤ (32:ℝ) / (45 * Real.log 16) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hp)).mpr
    rw [he]
    linarith only [Real.log_two_lt_d9]
  unfold kappa
  linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu)]

/-- The uniform p/8 bound, for every positive number of noise steps. -/
theorem kappa_single (h : PreservesBall t B) {k : ℕ} (hk : 1 ≤ k) :
    strength B / 8 ≤ kappa (purity (drift t B k) (B^k)) := by
  have hq := (power_purity h hk).2
  have hu : purity (drift t B k) (B^k) ≤ 1 := by linarith only [hq, (strength_bounds h).1]
  linarith only [hq, kappa_lower hu]

/-- The improved 3p/16 bound when both incoming wires are noisy. -/
theorem kappa_pair (h : PreservesBall t B) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    3 * strength B / 16 ≤ kappa (pairPurity t B k l) := by
  have hq := pairPurity_le h hk hl
  have hu : pairPurity t B k l ≤ 1 := by linarith only [hq, (strength_bounds h).1]
  linarith only [hq, kappa_lower hu]

/-! ## Amplitude damping -/

/-- The amplitude-damping channel in the basis X, Y, Z. -/
def dampingB (γ : ℝ) : Mat :=
  Matrix.diagonal (fun j => if j = (2 : Fin 3) then 1 - γ else Real.sqrt (1 - γ))

def dampingT (γ : ℝ) : Vec := Pi.single 2 γ

variable {γ : ℝ}

theorem damping_ball (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    PreservesBall (dampingT γ) (dampingB γ) := by
  intro x hx
  have he : sqLen (dampingT γ + dampingB γ *ᵥ x) =
      (1 - γ) * sqLen x + γ - γ * (1 - γ) * (1 - x 2)^2 := by
    simp [sqLen, dampingB, dampingT, Pi.single_apply, Fin.sum_univ_succ,
      Matrix.mulVec_diagonal, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h₁)]
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁),
    mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁)) (sq_nonneg (1 - x 2))]

theorem damping_strength (h₁ : γ ≤ 1) :
    strength (dampingB γ) = (4 * γ - γ^2) / 3 := by
  simp [strength, frobSq, sqLen, Fin.sum_univ_succ, Matrix.col_apply, dampingB,
    Matrix.diagonal_apply, Real.sq_sqrt (sub_nonneg.mpr h₁)]
  ring

theorem damping_purity (h₁ : γ ≤ 1) :
    purity (dampingT γ) (dampingB γ) = 1 - γ + γ^2 / 2 := by
  rw [purity_formula]
  have hs := damping_strength h₁
  unfold strength at hs
  have ht : sqLen (dampingT γ) = γ^2 := by
    simp [sqLen, dampingT, Pi.single_apply]
  linarith only [hs, ht]

theorem damping_kappa_pair (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    3 * γ / 16 ≤ kappa (pairPurity (dampingT γ) (dampingB γ) k l) := by
  have h := kappa_pair (damping_ball h₀ h₁) hk hl
  rw [damping_strength h₁] at h
  linarith only [h, mul_nonneg h₀ (sub_nonneg.mpr h₁)]

/-- The probability for k consecutive steps, including the identity at k = 0. -/
def dampingProb (γ : ℝ) (k : ℕ) := 1 - (1 - γ)^k

theorem damping_power (h₁ : γ ≤ 1) (k : ℕ) :
    dampingB γ ^ k = dampingB (dampingProb γ k) := by
  have hn := sub_nonneg.mpr h₁
  have hs : Real.sqrt (1 - γ) ^ k = Real.sqrt ((1 - γ)^k) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (1 - γ)) k), ← pow_mul,
      Nat.mul_comm, pow_mul, Real.sq_sqrt hn]
  unfold dampingB dampingProb
  rw [Matrix.diagonal_pow]
  apply congrArg Matrix.diagonal
  funext j
  by_cases hj : j = 2 <;> simp [hj, hs]

theorem damping_drift (γ : ℝ) (k : ℕ) :
    drift (dampingT γ) (dampingB γ) k = dampingT (dampingProb γ k) := by
  induction k with
  | zero => simp [drift, dampingT, dampingProb]
  | succ k ih =>
    rw [drift, ih]
    funext j
    by_cases hj : j = 2 <;>
      simp [dampingT, Pi.single_apply, dampingB, hj,
        dampingProb, pow_succ]
    ring

theorem damping_power_purity (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    purity (drift (dampingT γ) (dampingB γ) k) (dampingB γ ^ k)
      ≤ purity (dampingT γ) (dampingB γ) := by
  have hn := sub_nonneg.mpr h₁
  have hu : dampingProb γ k ≤ 1 := sub_le_self _ (pow_nonneg hn k)
  have hl : γ ≤ dampingProb γ k := by
    unfold dampingProb
    have hh := pow_le_pow_of_le_one hn (show 1 - γ ≤ 1 by linarith) hk
    rw [pow_one] at hh
    linarith
  rw [damping_power h₁, damping_drift, damping_purity hu, damping_purity h₁]
  linarith only [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2 - γ - dampingProb γ k by linarith only [hu, h₁])]

theorem damping_pair_sharp (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (1 - (1 - γ + γ^2 / 2)^2) / 4 ≤
      kappa (pairPurity (dampingT γ) (dampingB γ) k l) := by
  have h := damping_ball h₀ h₁
  have hu := pairPurity_le h hk hl
  have hu' : pairPurity (dampingT γ) (dampingB γ) k l ≤ 1 := by
    linarith only [hu, (strength_bounds h).1]
  have hp := mul_le_mul (damping_power_purity h₀ h₁ hk) (damping_power_purity h₀ h₁ hl)
    (power_purity h hl).1 (show 0 ≤ purity (dampingT γ) (dampingB γ) by
      rw [damping_purity h₁]
      linarith only [h₁, sq_nonneg γ])
  rw [← pairPurity_mul, ← pow_two, damping_purity h₁] at hp
  linarith only [hp, kappa_lower hu']

/-! ## The zero-noise endpoint

For this endpoint the extra hypothesis that the explicit Choi matrix is positive
semidefinite is essential. For example, transposition preserves the Bloch ball
and has p = 0. We identify the channel by its images of matrix units.
-/

open scoped ComplexOrder

lemma marginal (t : Vec) (B : Mat) (a b : Fin 2) :
    (∑ i, choi t B (a,i) (b,i)) = (if a = b then 1 else 0) / 2 := by
  simp [Fin.sum_univ_two, choi, pauliBlock]
  ring

lemma trace_choi (t : Vec) (B : Mat) : (choi t B).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, marginal]
  norm_num [Fin.sum_univ_two]

theorem strength_zero_iff_purity_one (h : PreservesBall t B) :
    strength B = 0 ↔ purity t B = 1 := by
  rw [purity_formula, strength]
  constructor <;> intro he <;> linarith only [he, ball_budget h, sqLen_nonneg t]

private lemma pure_spectrum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (h₁ : ∑ i, f i = 1) (h₂ : ∑ i, f i ^ 2 = 1) :
    ∃ k, ∀ i, f i = if i = k then 1 else 0 := by
  have hle (i : ι) : f i ≤ 1 :=
    (Finset.single_le_sum (f := f) (fun j _ => hn j) (Finset.mem_univ i)).trans_eq h₁
  have hsum : ∑ i, (f i - f i^2) = 0 := by rw [Finset.sum_sub_distrib, h₁, h₂, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => f i - f i^2) (fun i _ => by nlinarith only [hn i, hle i])).mp hsum
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by rw [h₁]; norm_num)
  have he : f k = 1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show f k * (f k - 1) = 0 by
      linarith only [hall k (Finset.mem_univ k)])).resolve_left hk
  have hz : ∑ i ∈ Finset.univ.erase k, f i = 0 := by
    linarith only [Finset.sum_erase_add _ f (Finset.mem_univ k), h₁, he]
  refine ⟨k, fun i => ?_⟩
  by_cases hi : i = k
  · simp [hi, he]
  · rw [if_neg hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (by simp [hi])

private lemma pure_factor {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ)
    (h : J.PosSemidef) (h₁ : J.trace = 1) (h₂ : (J * J).trace.re = 1) :
    ∃ v : ι → ℂ, ∀ i j, J i j = v i * star (v j) := by
  let f := h.1.eigenvalues
  let U : Matrix ι ι ℂ := h.1.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f i : ℂ))
  have hs : J = U * D * star U := h.1.spectral_theorem
  have hu : star U * U = 1 := unitary.star_mul_self_of_mem h.1.eigenvectorUnitary.2
  have ht : ∑ i, f i = 1 := by
    rw [hs, Matrix.trace_mul_cycle, hu, one_mul] at h₁
    simpa [D, Matrix.trace_diagonal] using congrArg Complex.re h₁
  have ht₂ : ∑ i, f i ^ 2 = 1 := by
    have H : J * J = U * (D * D) * star U := by
      rw [hs, Matrix.mul_assoc (U * D) (star U), ← Matrix.mul_assoc (star U),
        ← Matrix.mul_assoc (star U), hu, one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U D]
    rw [H, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hu, one_mul] at h₂
    simpa [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_mul,
      pow_two] using h₂
  obtain ⟨k, hk⟩ := pure_spectrum f h.eigenvalues_nonneg ht ht₂
  refine ⟨fun i => U i k, ?_⟩
  intro i j
  rw [hs, Matrix.mul_apply]
  rw [Finset.sum_eq_single k]
  · simp [D, Matrix.mul_diagonal, Matrix.star_apply, hk]
  · intro j _ hj
    simp [D, Matrix.mul_diagonal, hk, hj]
  · simp

/-- Unitary conjugation written on all four matrix units. The factor 1/2 is
from normalizing the input maximally entangled vector in the Choi construction. -/
def UnitaryConjugation (t : Vec) (B : Mat) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∀ a b i j, choi t B (a,i) (b,j) = U i a * star (U j b) / 2

/-- Under Choi positivity, vanishing noise strength characterizes unitary channels. -/
theorem strength_zero_iff_unitary (h : PreservesBall t B) (hc : (choi t B).PosSemidef) :
    strength B = 0 ↔ UnitaryConjugation t B := by
  rw [strength_zero_iff_purity_one h]
  constructor
  · intro hp
    obtain ⟨v, hv⟩ := pure_factor (choi t B) hc (trace_choi t B) hp
    let r : ℂ := (Real.sqrt 2 : ℝ)
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i a => r * v (a,i)
    have hr : r ^ 2 = 2 := by
      unfold r
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hrs : star r = r := by simp [r]
    have he (a b i j : Fin 2) :
        U i a * star (U j b) = 2 * choi t B (a,i) (b,j) := by
      simp only [U, Matrix.of_apply, StarMul.star_mul, hrs, hv]
      linear_combination (v (a,i) * star (v (b,j))) * hr
    refine ⟨U, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [Matrix.star_apply, mul_comm (star (U _ _)), he]
      rw [← Finset.mul_sum, marginal]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    · intro a b i j
      rw [he]
      ring
  · rintro ⟨U, _, hu⟩
    have hp : choi t B * choi t B = choi t B := by
      ext ⟨a,i⟩ ⟨b,j⟩
      rw [Matrix.mul_apply]
      calc
        _ = ∑ k : Pair, choi t B (a,i) (b,j) * choi t B k k := by
          apply Finset.sum_congr rfl
          rintro ⟨c,m⟩ _
          simp only [hu]
          ring
        _ = _ := by
          rw [← Finset.mul_sum]
          change choi t B (a,i) (b,j) * (choi t B).trace = _
          rw [trace_choi, mul_one]
    rw [purity, hp, trace_choi, Complex.one_re]

/-! ## Two checks on the scope of the estimates -/

/-- The depolarizing map with replacement probability η acts by (1 - η) I. -/
theorem depolarizing_strength (η : ℝ) :
    strength ((1 - η) • (1 : Mat)) = 2 * η - η ^ 2 := by
  simp [strength, frobSq, sqLen, Matrix.col_apply, Matrix.one_apply]
  ring

/-- For the mixture of the identity (weight 1/4) and replacement by |0⟩
(weight 3/4), the second Choi purity exceeds the first. Thus a monotonicity
argument for amplitude damping cannot be used for general affine ball maps. -/
theorem reset_purity_example :
    let A : Mat := (1/4 : ℝ) • (1 : Mat)
    let v : Vec := Pi.single 2 (3/4)
    PreservesBall v A ∧ purity v A = 7/16 ∧
    purity (drift v A 2) (A ^ 2) = 121/256 ∧
    purity v A < purity (drift v A 2) (A ^ 2) := by
  intro A v
  have ha (x : Vec) : A *ᵥ x = (1/4 : ℝ) • x := by simp [A, Matrix.smul_mulVec_assoc]
  have hv : PreservesBall v A := by
    intro x hx
    rw [ha]
    have he : sqLen (v + (1/4 : ℝ) • x) =
        (1/4) * sqLen x + 3/4 -
        (3/16) * ((x 0)^2 + (x 1)^2 + (1 - x 2)^2) := by
      simp [v, sqLen, Fin.sum_univ_succ, Pi.single_apply]
      ring
    rw [he]
    linarith only [hx, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (1 - x 2)]
  have he : purity v A = 7/16 := by
    rw [purity_formula]
    norm_num [A, v, sqLen, frobSq, Fin.sum_univ_succ, Matrix.col_apply, Matrix.one_apply,
      Pi.single_apply]
  have hf : purity (drift v A 2) (A^2) = 121/256 := by
    rw [purity_formula, drift, drift, drift, ha, ha, pow_two]
    have he' : A * A = (1/16 : ℝ) • (1 : Mat) := by
      unfold A
      rw [smul_mul_assoc, one_mul, smul_smul]
      norm_num
    rw [he']
    norm_num [v, sqLen, frobSq, Fin.sum_univ_succ, Matrix.col_apply, Matrix.one_apply,
      Pi.single_apply, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  exact ⟨hv, he, hf, by rw [he, hf]; norm_num⟩

end NoisyRCS.Noise
