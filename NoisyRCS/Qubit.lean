import NoisyRCS.Probability
import NoisyRCS.Noise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# An exact contraction calculation on a single Bloch ball

Each step applies a fresh random rotation followed by the same affine noise.
Two inputs see the *same* sequence of gates. We construct its product law
explicitly and compute the mean squared output separation for every depth.
Only the directional second moment of the rotations enters the calculation.
The affine translation need not vanish. We identify the Bloch separation with the matrix trace norm of the
difference, and derive a uniform logarithmic cutoff. Twelve
signed cyclic permutations supply the required moment.

This is a one-wire calculation. It does not treat entangling gates, a
reference system, or the many-qubit trace-norm inequality. It works in
Bloch coordinates without using a twirling or entropy-contraction theorem.
-/

noncomputable section

namespace NoisyRCS.Qubit

open NoisyRCS.Noise Matrix Finset

variable {Ω : Type} [Fintype Ω]

/-- A word of length m records independent draws from the same gate law. -/
def iid (P : Law Ω) : (m : ℕ) → Law (Fin m → Ω)
  | 0 => { mass := fun _ => 1, nonneg := fun _ => zero_le_one, total := by simp }
  | m + 1 =>
    { mass := fun w => P.mass (w 0) * (iid P m).mass (Fin.tail w)
      nonneg := fun _ => mul_nonneg (P.nonneg _) ((iid P m).nonneg _)
      total := by
        rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Ω)).sum_comp, Fintype.sum_prod_type]
        simp [Fin.consEquiv, ← mul_sum, Law.total] }

/-- Conditioning on the first independent draw leaves m independent draws. -/
theorem avg_iid_succ (P : Law Ω) (m : ℕ) (f : (Fin (m+1) → Ω) → ℝ) :
    avg (iid P (m+1)) f = avg P (fun g => avg (iid P m) (fun w => f (Fin.cons g w))) := by
  rw [avg, ← (Fin.consEquiv (fun _ : Fin (m+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  simp [avg, iid, Fin.consEquiv, mul_sum, mul_assoc]

/-- Isotropy of second moments of projected directions. -/
def Isotropic (P : Law Ω) (R : Ω → Mat) : Prop :=
  ∀ u v : Vec, avg P (fun g => (u ⬝ᵥ (R g *ᵥ v)) ^ 2) = sqLen u * sqLen v / 3

/-- Apply the selected gate and then the noise. -/
def step (t : Vec) (B : Mat) (A : Mat) (x : Vec) : Vec := t + B *ᵥ (A *ᵥ x)

/-- Evolve the input along a fixed word of gates in chronological order. -/
def evolve (t : Vec) (B : Mat) (R : Ω → Mat) : (m : ℕ) → (Fin m → Ω) → Vec → Vec
  | 0, _, x => x
  | m+1, w, x => evolve t B R m (Fin.tail w) (step t B (R (w 0)) x)

variable {P : Law Ω} {R : Ω → Mat} {t : Vec} {B : Mat}

omit [Fintype Ω] in
/-- All intermediate Bloch vectors stay in the ball for length-preserving gates. -/
theorem evolve_ball (h : PreservesBall t B) (hR : ∀ g v, sqLen (R g *ᵥ v) = sqLen v)
    (m : ℕ) (w : Fin m → Ω) (x : Vec) (hx : sqLen x ≤ 1) :
    sqLen (evolve t B R m w x) ≤ 1 := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih => exact ih _ _ (h _ ((hR _ _).trans_le hx))

/-- The expected squared length after applying a random gate and a fixed
linear map follows by taking the projection onto each row of B. -/
theorem avg_linear (hR : Isotropic P R) (B : Mat) (v : Vec) :
    avg P (fun g => sqLen (B *ᵥ (R g *ᵥ v))) = (1 - strength B) * sqLen v := by
  have rows : ∑ i, sqLen (B i) = frobSq B := by
    simp only [frobSq, sqLen, Matrix.col_apply]
    exact sum_comm
  calc
    _ = ∑ i, avg P (fun g => (B i ⬝ᵥ (R g *ᵥ v)) ^ 2) := by
      simp only [avg, sqLen, Matrix.mulVec, mul_sum]
      exact sum_comm
    _ = _ := by
      unfold Isotropic at hR
      simp_rw [hR]
      rw [← sum_div, ← sum_mul, rows, strength]
      ring

/-- The affine translation cancels under the coupling of the two inputs. -/
theorem avg_step (hR : Isotropic P R) (t : Vec) (B : Mat) (x y : Vec) :
    avg P (fun g => sqLen (step t B (R g) x - step t B (R g) y)) =
      (1 - strength B) * sqLen (x - y) := by
  simp only [step, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
  exact avg_linear hR B (x - y)

/-- Exact expected squared separation for any number of independent gates.
The identity is algebraic, so it also holds off the Bloch ball. -/
theorem avg_sq_distance (hR : Isotropic P R) (t : Vec) (B : Mat) (m : ℕ) (x y : Vec) :
    avg (iid P m) (fun w => sqLen (evolve t B R m w x - evolve t B R m w y)) =
      (1 - strength B) ^ m * sqLen (x - y) := by
  induction m generalizing x y with
  | zero => simp [evolve]
  | succ m ih =>
    rw [avg_iid_succ]
    simp only [evolve, Fin.cons_zero, Fin.tail_cons, ih]
    rw [avg_mul, avg_step hR, pow_succ, mul_assoc]

/-- Exponential decay of the expected Euclidean distance. For a qubit,
half this distance is the trace distance in Bloch coordinates. -/
theorem avg_distance (hR : Isotropic P R) (h : PreservesBall t B) (m : ℕ) (x y : Vec) :
    avg (iid P m) (fun w => Real.sqrt (sqLen (evolve t B R m w x - evolve t B R m w y))) ≤
      Real.exp (-(m : ℝ) * strength B / 2) * Real.sqrt (sqLen (x - y)) := by
  have hsq := avg_sq (iid P m)
    (fun w => Real.sqrt (sqLen (evolve t B R m w x - evolve t B R m w y)))
  simp only [Real.sq_sqrt (sqLen_nonneg _), avg_sq_distance hR] at hsq
  have he : (1 - strength B) ^ m ≤ (Real.exp (-(m : ℝ) * strength B / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (-(m : ℝ) * strength B / 2) =
      (m : ℝ) * (-strength B) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (strength_bounds h).2)
      (by linarith only [Real.add_one_le_exp (-strength B)]) m
  have hstep := hsq.trans (mul_le_mul_of_nonneg_right he (sqLen_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sqLen_nonneg _)]
  exact hstep

/-! ## A concrete ensemble of twelve rotations -/

/-- The four sign patterns with determinant one. -/
def signs : Fin 4 → Vec :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Cycle the three coordinates and apply an even number of sign changes. -/
def rotation (g : Fin 3 × Fin 4) : Mat :=
  Matrix.of fun i j => if j = i + g.1 then signs g.2 i else 0

def uniform12 : Law (Fin 3 × Fin 4) where
  mass _ := 1 / 12
  nonneg _ := by norm_num
  total := by norm_num

theorem rotation_apply (g : Fin 3 × Fin 4) (v : Vec) (i : Fin 3) :
    (rotation g *ᵥ v) i = signs g.2 i * v (i + g.1) := by
  simp [rotation, Matrix.mulVec, dotProduct, ite_mul]

private lemma sign_sq (s : Fin 4) (i : Fin 3) : (signs s i) ^ 2 = 1 := by
  fin_cases s <;> fin_cases i <;> norm_num [signs]

theorem rotation_length (g : Fin 3 × Fin 4) (v : Vec) :
    sqLen (rotation g *ᵥ v) = sqLen v := by
  simp only [sqLen, rotation_apply, mul_pow, sign_sq, one_mul]
  exact Equiv.sum_comp (Equiv.addRight g.1) (fun i => (v i)^2)

/-- Every matrix in the ensemble preserves orientation. -/
theorem rotation_det (g : Fin 3 × Fin 4) : (rotation g).det = 1 := by
  obtain ⟨r,s⟩ := g
  have hp : signs s 0 * signs s 1 * signs s 2 = 1 := by
    fin_cases s
    · change (1 : ℝ) * 1 * 1 = 1
      norm_num
    · change (1 : ℝ) * (-1) * (-1) = 1
      norm_num
    · change (-1 : ℝ) * 1 * (-1) = 1
      norm_num
    · change (-1 : ℝ) * (-1) * 1 = 1
      norm_num
  apply Eq.trans _ hp
  fin_cases r <;>
    simp (config := {decide := true}) [Matrix.det_fin_three, rotation]

private lemma sum_signs (u v : Vec) (r : Fin 3) :
    (∑ s : Fin 4, (u ⬝ᵥ (rotation (r,s) *ᵥ v)) ^ 2) =
      4 * ∑ i, (u i)^2 * (v (i + r))^2 := by
  simp [dotProduct, rotation_apply, Fin.sum_univ_succ, signs]
  ring

/-- All mixed terms cancel in the sign average, and the cyclic shifts
average the three diagonal terms. -/
theorem rotation_isotropic : Isotropic uniform12 rotation := by
  intro u v
  have shift (i : Fin 3) : (∑ r, (v (i + r))^2) = sqLen v :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => (v j)^2)
  rw [avg, Fintype.sum_prod_type]
  simp only [uniform12, ← mul_sum, sum_signs]
  rw [sum_comm]
  simp_rw [← mul_sum, shift]
  rw [← sum_mul]
  unfold sqLen
  ring

/-- A fully specified gate law, here with amplitude damping of any strength
between zero and one. The second moment calculation is exact at every depth. -/
theorem damping_exact {γ : ℝ} (h₁ : γ ≤ 1) (m : ℕ) (x y : Vec) :
    avg (iid uniform12 m) (fun w => sqLen
      (evolve (dampingT γ) (dampingB γ) rotation m w x -
       evolve (dampingT γ) (dampingB γ) rotation m w y)) =
      (1 - (4 * γ - γ^2) / 3) ^ m * sqLen (x - y) := by
  rw [avg_sq_distance rotation_isotropic, damping_strength h₁]

/-! ## A uniform bound, even for inputs selected after the gates -/

/-- Linear part of the composed affine map. -/
def linearPart (B : Mat) (R : Ω → Mat) : (m : ℕ) → (Fin m → Ω) → Mat
  | 0, _ => 1
  | m+1, w => linearPart B R m (Fin.tail w) * (B * R (w 0))

omit [Fintype Ω] in
theorem evolve_sub (t : Vec) (B : Mat) (R : Ω → Mat) (m : ℕ) (w : Fin m → Ω) (x y : Vec) :
    evolve t B R m w x - evolve t B R m w y = linearPart B R m w *ᵥ (x - y) := by
  induction m generalizing x y with
  | zero => simp [evolve, linearPart]
  | succ m ih =>
    simp only [evolve, ih, linearPart, step, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- Sum the fixed-input identity over the coordinate vectors. -/
theorem avg_frobSq (hR : Isotropic P R) (B : Mat) (m : ℕ) :
    avg (iid P m) (fun w => frobSq (linearPart B R m w)) =
      3 * (1 - strength B) ^ m := by
  have hc (j : Fin 3) : avg (iid P m) (fun w => sqLen ((linearPart B R m w).col j)) =
      (1 - strength B) ^ m := by
    have h := avg_sq_distance hR 0 B m (Pi.single j 1) 0
    have hj : sqLen (Pi.single j 1) = 1 := by simp [sqLen, Pi.single_apply]
    simpa only [evolve_sub, sub_zero, Matrix.mulVec_single_one, hj, mul_one] using h
  calc
    _ = ∑ j : Fin 3, avg (iid P m) (fun w => sqLen ((linearPart B R m w).col j)) := by
      simp only [avg, frobSq, mul_sum]
      exact sum_comm
    _ = _ := by simp [hc]

theorem sqLen_le_frobSq (A : Mat) (v : Vec) :
    sqLen (A *ᵥ v) ≤ frobSq A * sqLen v := by
  have rows : ∑ i, sqLen (A i) = frobSq A := by
    simp only [frobSq, sqLen, Matrix.col_apply]
    exact sum_comm
  rw [← rows, sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) v

/-- Bad gate words are defined without fixing either input. Outside this
set the contraction factor bounds all pairs of Bloch vectors at once. -/
theorem uniform_tail (hR : Isotropic P R) (B : Mat) (t : Vec) (m : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ bad : (Fin m → Ω) → ℝ,
      tail (iid P m) bad (ε^2) ≤ 3 * (1 - strength B)^m / ε^2 ∧
      ∀ w, bad w ≤ ε^2 → ∀ x y,
        sqLen (evolve t B R m w x - evolve t B R m w y) ≤ ε^2 * sqLen (x - y) := by
  let f := fun w => frobSq (linearPart B R m w)
  refine ⟨f, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
    rw [mul_comm, ← avg_frobSq hR]
    exact tail_le _ (fun _ => frobSq_nonneg _) (fun _ hw => hw.le)
  · intro w hw x y
    rw [evolve_sub]
    exact (sqLen_le_frobSq _ _).trans (mul_le_mul_of_nonneg_right hw (sqLen_nonneg _))

/-! ## Exact trace norm of the difference of two qubit matrices -/

open scoped ComplexOrder
open Complex (I)

abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrix (I + x⋅σ)/2 in the computational basis. -/
def bloch (x : Vec) : QMat :=
  !![(1 + (x 2 : ℂ))/2, ((x 0 : ℂ) - I * x 1)/2;
     ((x 0 : ℂ) + I * x 1)/2, (1 - (x 2 : ℂ))/2]

private def delta (x : Vec) : QMat :=
  !![(x 2 : ℂ)/2, ((x 0 : ℂ) - I * x 1)/2;
     ((x 0 : ℂ) + I * x 1)/2, -(x 2 : ℂ)/2]

private theorem bloch_sub (x y : Vec) : bloch x - bloch y = delta (x - y) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch, delta] <;> ring

private theorem delta_gram (x : Vec) : (delta x)ᴴ * delta x =
    Matrix.diagonal (fun _ : Fin 2 => (sqLen x : ℂ) / 4) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, delta, sqLen, map_ofNat]
  · linear_combination (-((x 1 : ℂ)^2)/4) * Complex.I_sq
  · ring
  · ring
  · linear_combination (-((x 1 : ℂ)^2)/4) * Complex.I_sq

/-- Schatten 1-norm evaluated as the trace of the positive square root. -/
def traceNorm (A : QMat) : ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self A).sqrt.trace.re

theorem bloch_traceNorm (x y : Vec) :
    traceNorm (bloch x - bloch y) = Real.sqrt (sqLen (x - y)) := by
  rw [bloch_sub]
  let r := Real.sqrt (sqLen (x - y)) / 2
  have hd : (Matrix.diagonal (fun _ : Fin 2 => (r : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ => by
      change (0 : ℂ) ≤ (r : ℂ)
      rw [Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; unfold r; positivity, (Complex.ofReal_im r).symm⟩
  have hs : (Matrix.posSemidef_conjTranspose_mul_self (delta (x - y))).sqrt =
      Matrix.diagonal (fun _ : Fin 2 => (r : ℂ)) := by
    rw [Matrix.PosSemidef.sqrt_eq_iff_eq_sq _ hd, delta_gram, Matrix.diagonal_pow]
    apply congrArg Matrix.diagonal
    funext j
    rw [Pi.pow_apply, ← Complex.ofReal_pow]
    unfold r
    rw [div_pow, Real.sq_sqrt (sqLen_nonneg _)]
    norm_num
  rw [traceNorm, hs, Matrix.trace_diagonal]
  simp [r]
  ring

/-- An exponential bound directly in matrix trace norm. -/
theorem avg_traceNorm (hR : Isotropic P R) (h : PreservesBall t B) (m : ℕ) (x y : Vec) :
    avg (iid P m) (fun w => traceNorm
      (bloch (evolve t B R m w x) - bloch (evolve t B R m w y))) ≤
        Real.exp (-(m : ℝ) * strength B / 2) * traceNorm (bloch x - bloch y) := by
  simp only [bloch_traceNorm]
  exact avg_distance hR h m x y

/-- For logarithmic depth, all pairs of qubit inputs contract in trace
norm by a factor ε outside a single exceptional set of probability ≤ δ.
The two inputs may be chosen after observing the gates. -/
theorem logarithmic_depth (hR : Isotropic P R) (h : PreservesBall t B)
    (hp : 0 < strength B) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (3 / (δ * ε^2)) / strength B ≤ m) :
    ∃ score : (Fin m → Ω) → ℝ,
      tail (iid P m) score (ε^2) ≤ δ ∧
      ∀ w, score w ≤ ε^2 → ∀ x y,
        traceNorm (bloch (evolve t B R m w x) - bloch (evolve t B R m w y)) ≤
          ε * traceNorm (bloch x - bloch y) := by
  obtain ⟨f, hf, hall⟩ := uniform_tail hR B t m ε hε
  refine ⟨f, hf.trans ?_, ?_⟩
  · have hs : (1 - strength B)^m ≤ δ * ε^2 / 3 := by
      calc
        _ ≤ Real.exp (-(m : ℝ) * strength B) := by
          rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (sub_nonneg.mpr (strength_bounds h).2)
            (by linarith only [Real.add_one_le_exp (-strength B)]) _
        _ ≤ Real.exp (-Real.log (3 / (δ * ε^2))) := by
          apply Real.exp_le_exp.mpr
          linarith only [(div_le_iff₀ hp).mp hm]
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mpr (by linarith only [hs])
  · intro w hw x y
    rw [bloch_traceNorm, bloch_traceNorm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sqLen_nonneg _), Real.sq_sqrt (sqLen_nonneg _)]
    exact hall w hw x y

/-- Explicit gate ensemble and noise, with no remaining moment or
ball-preservation hypotheses. -/
theorem damping_logarithmic {γ ε δ : ℝ} {m : ℕ} (hγ : 0 < γ) (h₁ : γ ≤ 1)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (3 / (δ * ε^2)) / ((4 * γ - γ^2) / 3) ≤ m) :
    let output := fun w x => bloch (evolve (dampingT γ) (dampingB γ) rotation m w x)
    ∃ score : (Fin m → Fin 3 × Fin 4) → ℝ,
      tail (iid uniform12 m) score (ε^2) ≤ δ ∧
      ∀ w, score w ≤ ε^2 → ∀ x y, traceNorm (output w x - output w y) ≤
          ε * traceNorm (bloch x - bloch y) := by
  have hp : 0 < strength (dampingB γ) := by
    rw [damping_strength h₁]
    nlinarith only [hγ, mul_nonneg hγ.le (sub_nonneg.mpr h₁)]
  exact logarithmic_depth rotation_isotropic (damping_ball hγ.le h₁) hp hε hδ
    (by rwa [damping_strength h₁])

end NoisyRCS.Qubit
