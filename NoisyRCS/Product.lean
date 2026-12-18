import NoisyRCS.Lower
import NoisyRCS.Qubit

/-!
# A measured product circuit at logarithmic depth

At every site and step we independently choose one of the twelve rotations
in `Qubit.rotation`, then apply amplitude damping. The final outcome at each
site is a computational-basis bit. The two inputs see exactly the same gates.
They may even depend on the complete record of gates, provided each input
is a product of Bloch vectors in the closed ball.

The TV distances are taken between full bit-string distributions conditional
on the gate record. The failure probability is over the gates. The theorem
`restart` compares a depth k + m circuit to its final m layers run from the
maximally mixed state. It holds for every discarded depth k. This module
does not address entangling circuits or the cost of generating samples.
-/

noncomputable section

namespace NoisyRCS.Product

open NoisyRCS.Noise NoisyRCS.Qubit NoisyRCS.Lower Finset Real

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]

private theorem overlap (P Q : Law X) :
    (∑ x, min (P.mass x) (Q.mass x)) = 1 - tv P Q := by
  have he (x : X) : 2 * min (P.mass x) (Q.mass x) =
      P.mass x + Q.mass x - |P.mass x - Q.mass x| := by
    rcases le_total (P.mass x) (Q.mass x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have h := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, P.total, Q.total] at h
  unfold tv
  linarith

omit [Fintype I] in
private theorem product_lower (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i ≤ 1)
    (s : Finset I) : 1 - ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 - d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    apply LE.le.trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hd' i)))
    linarith only [mul_nonneg (hd i) (sum_nonneg (s := s) fun j _ => hd j)]

/-- Total variation of product laws is bounded by the sum of local distances. -/
theorem tensor_tv (P Q : I → Law X) :
    tv (tensor P) (tensor Q) ≤ ∑ i, tv (P i) (Q i) := by
  let f := fun i x => min ((P i).mass x) ((Q i).mass x)
  have hn (i : I) (x : X) : 0 ≤ f i x := le_min ((P i).nonneg x) ((Q i).nonneg x)
  have h : 1 - (∑ i, tv (P i) (Q i)) ≤ 1 - tv (tensor P) (tensor Q) := by
    calc
      _ ≤ ∏ i, (1 - tv (P i) (Q i)) :=
        product_lower _ (fun i => by unfold tv; positivity) (fun i => tv_le_one _ _) _
      _ = ∑ x : I → X, ∏ i, f i (x i) := by
        rw [← Fintype.prod_sum f]
        simp only [f, overlap]
      _ ≤ _ := by
        rw [← overlap]
        apply sum_le_sum
        intro x _
        exact le_min (prod_le_prod (fun i _ => hn i (x i)) (fun _ _ => min_le_left _ _))
          (prod_le_prod (fun i _ => hn i (x i)) (fun _ _ => min_le_right _ _))
  linarith

/-- Each marginal of the product law has its specified distribution. -/
theorem tensor_coordinate (P : I → Law X) (i : I) (f : X → ℝ) :
    avg (tensor P) (fun x => f (x i)) = avg (P i) f := by
  have h := avg_tensor P (fun j y => if j = i then f y else 1)
  have he (j : I) : avg (P j) (fun y => if j = i then f y else 1) =
      if j = i then avg (P i) f else 1 := by
    by_cases hj : j = i <;> simp [hj]
  simpa [he] using h

/-! ## The one-site measurement -/

abbrev Ball := {x : Vec // sqLen x ≤ 1}

private theorem coord_sq (x : Vec) : (x 2)^2 ≤ sqLen x :=
  single_le_sum (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _) (mem_univ 2)

/-- Born probabilities for the Z measurement, with outcome zero on +Z. -/
def measure (x : Ball) : Law (Fin 2) where
  mass b := if b = 0 then (1 + x.val 2) / 2 else (1 - x.val 2) / 2
  nonneg b := by
    have h := (coord_sq x.val).trans x.property
    split <;> nlinarith
  total := by simp [Fin.sum_univ_two]; ring

theorem measure_tv (x y : Ball) :
    tv (measure x) (measure y) = |x.val 2 - y.val 2| / 2 := by
  simp only [tv, Fin.sum_univ_two, measure, if_true, one_ne_zero, if_false]
  rw [show (1 + x.val 2) / 2 - (1 + y.val 2) / 2 = (x.val 2 - y.val 2) / 2 by ring,
      show (1 - x.val 2) / 2 - (1 - y.val 2) / 2 = -((x.val 2 - y.val 2) / 2) by ring,
      abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

variable {m n : ℕ} {γ : ℝ}

abbrev Record (m : ℕ) := Fin m → Fin 3 × Fin 4

/-- Gate choices are independent across sites and layers. -/
def gates (n m : ℕ) : Law (Fin n → Record m) :=
  tensor (fun _ => iid uniform12 m)

def output (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : Record m) (x : Ball) : Ball :=
  ⟨evolve (dampingT γ) (dampingB γ) rotation m w x.val,
    evolve_ball (damping_ball h₀ h₁) rotation_length m w x.val x.property⟩

/-- Conditional output distribution of the n bits, for one gate record. -/
def measured (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : Fin n → Record m) (x : Fin n → Ball) :
    Law (Fin n → Fin 2) := tensor fun i => measure (output h₀ h₁ (w i) (x i))

def cost (γ : ℝ) (w : Record m) : ℝ :=
  frobSq (linearPart (dampingB γ) rotation m w)

theorem local_sq (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : Record m) (x y : Ball) :
    tv (measure (output h₀ h₁ w x)) (measure (output h₀ h₁ w y)) ^ 2 ≤ cost γ w := by
  have diam : sqLen (x.val - y.val) ≤ 4 := by
    rw [sub_eq_add_neg]
    linarith only [parallelogram x.val y.val, x.property, y.property,
      sqLen_nonneg (x.val + y.val)]
  have he : sqLen ((output h₀ h₁ w x).val - (output h₀ h₁ w y).val) ≤ cost γ w * 4 := by
    simp only [output, evolve_sub]
    exact (sqLen_le_frobSq _ _).trans (mul_le_mul_of_nonneg_left diam (frobSq_nonneg _))
  rw [measure_tv, div_pow, sq_abs]
  have hs := (coord_sq _).trans he
  rw [Pi.sub_apply] at hs
  linarith

/-! ## Full bit-string error and logarithmic cutoff -/

/-- The same score works simultaneously for every pair of product inputs. -/
def score (γ : ℝ) (w : Fin n → Record m) : ℝ := (n : ℝ) * ∑ i, cost γ (w i)

theorem measured_sq (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : Fin n → Record m)
    (x y : Fin n → Ball) :
    tv (measured h₀ h₁ w x) (measured h₀ h₁ w y) ^ 2 ≤ score γ w := by
  let P := fun i => measure (output h₀ h₁ (w i) (x i))
  let Q := fun i => measure (output h₀ h₁ (w i) (y i))
  let d := fun i => tv (P i) (Q i)
  apply (pow_le_pow_left₀ (by unfold tv; positivity) (tensor_tv P Q) 2).trans
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => local_sq h₀ h₁ (w i) (x i) (y i)) (Nat.cast_nonneg _))

/-- Exact first moment of the simultaneous upper bound. -/
theorem avg_score (h₁ : γ ≤ 1) (n m : ℕ) :
    avg (gates n m) (score γ) =
      3 * (n : ℝ)^2 * (1 - (4 * γ - γ^2) / 3)^m := by
  have hi (i : Fin n) : avg (gates n m) (fun w => cost γ (w i)) =
      3 * (1 - (4 * γ - γ^2) / 3)^m := by
    rw [gates, tensor_coordinate]
    unfold cost
    rw [avg_frobSq rotation_isotropic, damping_strength h₁]
  calc
    _ = (n : ℝ) * ∑ i : Fin n, avg (gates n m) (fun w => cost γ (w i)) := by
      unfold score
      rw [avg_mul]
      congr 1
      simp only [avg, mul_sum]
      exact sum_comm
    _ = _ := by simp [hi]; ring

/-- Uniform failure bound at an arbitrary depth. -/
theorem failure (h₁ : γ ≤ 1) (n m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tail (gates n m) (score γ) (ε^2) ≤
      3 * (n : ℝ)^2 * (1 - (4 * γ - γ^2) / 3)^m / ε^2 := by
  apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
  rw [mul_comm, ← avg_score h₁]
  exact tail_le _ (fun _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => frobSq_nonneg _)) (fun _ hw => hw.le)

/-- A single high-probability event controls all product inputs, with
no restrictions on the Bloch directions or on the positive damping rate. -/
theorem uniform_cutoff (hn : 0 < n) (hγ : 0 < γ) (h₁ : γ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (3 * (n : ℝ)^2 / (δ * ε^2)) / ((4 * γ - γ^2) / 3) ≤ m) :
    tail (gates n m) (score γ) (ε^2) ≤ δ ∧
    ∀ w : Fin n → Record m, score γ w ≤ ε^2 → ∀ x y,
      tv (measured hγ.le h₁ w x) (measured hγ.le h₁ w y) ≤ ε := by
  constructor
  · have hp : 0 < (4 * γ - γ^2) / 3 := by
      nlinarith only [hγ, mul_nonneg hγ.le (sub_nonneg.mpr h₁)]
    have hu := (strength_bounds (damping_ball hγ.le h₁)).2
    rw [damping_strength h₁] at hu
    apply (failure h₁ n m hε).trans
    apply (div_le_iff₀ (by positivity : 0 < ε^2)).mpr
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < 3 * (n : ℝ)^2)).mp
    calc
      _ ≤ Real.exp (-(m : ℝ) * ((4 * γ - γ^2) / 3)) := by
        rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hu)
          (by linarith only [Real.add_one_le_exp (-((4 * γ - γ^2) / 3))]) _
      _ ≤ Real.exp (-Real.log (3 * (n : ℝ)^2 / (δ * ε^2))) := by
        apply Real.exp_le_exp.mpr
        linarith only [(div_le_iff₀ hp).mp hm]
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  · intro w hw x y
    exact le_of_sq_le_sq ((measured_sq hγ.le h₁ w x y).trans hw) hε.le

/-- The probability statement directly for TV. In particular, one may
restart all sites in the maximally mixed state instead of the true input. -/
theorem logarithmic_depth (hn : 0 < n) (hγ : 0 < γ) (h₁ : γ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (3 * (n : ℝ)^2 / (δ * ε^2)) / ((4 * γ - γ^2) / 3) ≤ m)
    (x y : (Fin n → Record m) → Fin n → Ball) :
    tail (gates n m) (fun w =>
      tv (measured hγ.le h₁ w (x w)) (measured hγ.le h₁ w (y w))) ε ≤ δ := by
  obtain ⟨hb, hg⟩ := uniform_cutoff hn hγ h₁ hε hδ hm
  apply LE.le.trans _ hb
  apply avg_mono
  intro w
  split
  · next h =>
      have hw : ε^2 < score γ w := lt_of_not_ge (fun he => (not_lt.mpr (hg w he _ _)) h)
      rw [if_pos hw]
  · split <;> norm_num

/-! ## A retained suffix with a maximally mixed restart -/

/-- The measurement law agrees with the diagonal of the qubit matrix. -/
theorem measure_diagonal (x : Ball) (b : Fin 2) :
    (measure x).mass b = (bloch x.val b b).re := by
  fin_cases b <;> simp [measure, bloch]

def mixed : Ball := ⟨0, by simp [sqLen]⟩

/-- Separate independent words for the discarded and retained layers.
The first component of a record is run first. -/
def splitGates (n k m : ℕ) :
    Law ((Fin n → Record k) × (Fin n → Record m)) where
  mass w := (gates n k).mass w.1 * (gates n m).mass w.2
  nonneg w := mul_nonneg ((gates n k).nonneg _) ((gates n m).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Law.total]

/-- Apply the prefix to the given product input and feed its outputs to the
retained layers before measuring. No measurement occurs at the cut. -/
def fullLaw {k : ℕ} (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (x : Fin n → Ball)
    (w : (Fin n → Record k) × (Fin n → Record m)) : Law (Fin n → Fin 2) :=
  measured h₀ h₁ w.2 (fun i => output h₀ h₁ (w.1 i) (x i))

/-- The restarted law has no argument for the discarded gates or initial state. -/
def suffixLaw (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : Fin n → Record m) : Law (Fin n → Fin 2) :=
  measured h₀ h₁ w (fun _ => mixed)

/-- The last m layers suffice at arbitrary total depth k + m. This tail
bound averages over every gate, including the gates that were discarded. -/
theorem restart (hn : 0 < n) (hγ : 0 < γ) (h₁ : γ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : Real.log (3 * (n : ℝ)^2 / (δ * ε^2)) / ((4 * γ - γ^2) / 3) ≤ m)
    (k : ℕ) (x : Fin n → Ball) :
    tail (splitGates n k m)
      (fun w => tv (fullLaw hγ.le h₁ x w) (suffixLaw hγ.le h₁ w.2)) ε ≤ δ := by
  let d := fun (a : Fin n → Record k) (b : Fin n → Record m) =>
    tv (fullLaw hγ.le h₁ x (a,b)) (suffixLaw hγ.le h₁ b)
  calc
    _ = avg (gates n k) (fun a => tail (gates n m) (d a) ε) := by
      simp only [tail, avg, splitGates, Fintype.sum_prod_type, d, mul_assoc, mul_sum]
    _ ≤ _ := avg_le _ fun a =>
      logarithmic_depth hn hγ h₁ hε hδ hm
        (fun _ i => output hγ.le h₁ (a i) (x i)) (fun _ _ => mixed)

end NoisyRCS.Product
