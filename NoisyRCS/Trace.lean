import NoisyRCS.Pinsker
import NoisyRCS.Entropy

/-! # Theorem 1 from local entropy data

The input consists of inequalities for each individual gate, together with a
preparation bound in relative entropy. We do not assume a global decay
estimate. All averages are with respect to finite gate laws.
-/

namespace NoisyRCS.Trace
noncomputable section
open Real Entropy

variable {n b m : ℕ} {p : ℝ} {S P : Type} [Fintype S] [Fintype P]

/-- One backward block. F and h are the successive mean information and
mean local deficits. H is the conditional-entropy set function at entry.
The two local inequalities are obligations of the quantum argument. -/
structure Block (n : ℕ) (p a z : ℝ) where
  steps : ℕ
  support : ℕ → Finset (Fin n)
  covered : ∀ i ∈ Finset.univ, ∃ j < steps, i ∈ support j
  F : ℕ → ℝ
  h : ℕ → ℝ
  H : Finset (Fin n) → ℝ
  empty : H ∅ = 0
  start : F 0 = a
  finish : F steps = z
  initial : F 0 = (n : ℝ) * log 2 - H Finset.univ
  loss : ∀ j < steps, p / 8 * h j ≤ F j - F (j + 1)
  localDeficit : ∀ j < steps,
    ((untouched Finset.univ support j ∩ support j).card : ℝ) * log 2 -
      (H (untouched Finset.univ support j) - H (untouched Finset.univ support (j + 1))) ≤ h j

theorem Block.step {a z : ℝ} (B : Block n p a z) (hp : 0 ≤ p) : z ≤ (1 - p / 8) * a := by
  have h := cover (κ := p/8) (q := 2) (by positivity) _ _ _ B.covered B.F B.h B.H B.empty
    (by simpa using B.initial) B.loss B.localDeficit
  rwa [B.start, B.finish] at h

abbrev Q (n : ℕ) := State (2 ^ n)

/-- The outstanding quantum lemmas. The same center state is used for every
input. Use finite gate records with zero-probability atoms removed. -/
structure Data (n r : ℕ) (p : ℝ) (μ : Law S) (ψ : S → Q n → Q n) where
  I : ℕ → ℝ
  terminal : I 0 ≤ 2 * n * log 2
  blocks : ∀ i, i < r → Block n p (I i) (I (i+1))
  center : S → Q n
  supported : ∀ x s, Pinsker.Supported (ψ s x) (center s)
  prepare : ∀ x, avg μ (fun s =>
    Pinsker.relative (ψ s x) (center s) (supported x s)) ≤ I r

variable {μ : Law S} {ψ : S → Q n → Q n} {r : ℕ}

theorem information (A : Data n r p μ ψ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    A.I r ≤ exp (-(p / 8) * r) * (2 * n * log 2) := by
  have h := block_decay (κ := p/8) (by positivity) (by linarith) A.I r
    (fun i hi => (A.blocks i hi).step hp)
  apply h.trans
  rw [mul_comm (-(p / 8)), exp_nat_mul]
  have hw : (1 - p / 8) ^ r ≤ exp (-(p / 8)) ^ r :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(p/8))]) _
  exact (mul_le_mul_of_nonneg_left A.terminal (pow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_right hw (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity))

theorem pair_mean (A : Data n r p μ ψ) (x y : Q n) :
    (avg μ fun s => td (ψ s x) (ψ s y)) ^ 2 ≤ 2 * A.I r := by
  apply (avg_sq μ _).trans
  have hh : ∀ s, td (ψ s x) (ψ s y) ^ 2 ≤
      Pinsker.relative (ψ s x) (A.center s) (A.supported x s) +
      Pinsker.relative (ψ s y) (A.center s) (A.supported y s) := by
    intro s
    apply ((sq_le_sq₀ (td_nonneg _ _) (add_nonneg (td_nonneg _ _) (td_nonneg _ _))).mpr
      (td_triangle (ψ s x) (ψ s y) (A.center s))).trans
    nlinarith only [Pinsker.quantum _ _ (A.supported x s),
      Pinsker.quantum _ _ (A.supported y s),
      sq_nonneg (td (ψ s x) (A.center s) - td (ψ s y) (A.center s))]
  apply (avg_mono μ hh).trans
  rw [avg_add]
  linarith only [A.prepare x, A.prepare y]

def C (p : ℝ) := 2 * exp (p / 8) * √(log 2)

def bound (n b m : ℕ) (p : ℝ) := C p * √(n : ℝ) * exp (-p * m / (16 * b))

theorem log_two : (1:ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem bound_eq (n b m : ℕ) (p : ℝ) :
    bound n b m p = 2 * √(log 2) * √(n : ℝ) * exp (p/8 - p * m / (16 * b)) := by
  rw [bound, C, sub_eq_add_neg, exp_add, neg_mul, neg_div]
  ring

theorem exponent (hp : 0 ≤ p) (hb : 0 < b) (m : ℕ) :
    -(p/8) * ↑(m/b - 1) ≤ 2 * (p/8 - p * m / (16 * b)) := by
  have hh : m ≤ (m / b - 1 + 2) * b := by
    have := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (m / b))
    exact this.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hr : (m : ℝ) ≤ ((↑(m / b - 1) : ℝ) + 2) * b := by exact_mod_cast hh
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hw : p * m / (16 * b) ≤ p * (↑(m / b - 1) + 2) / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hr hp]
  linarith only [hw]

theorem fixed_pair (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b)
    (h : b ≤ m → Nonempty (Data n (m / b - 1) p μ ψ)) (x y : Q n) :
    (avg μ fun s => td (ψ s x) (ψ s y)) ≤ bound n b m p := by
  have hl : 0 ≤ log 2 := by linarith [log_two]
  rw [bound_eq]
  by_cases hm : b ≤ m
  · obtain ⟨A⟩ := h hm
    apply (sq_le_sq₀ (avg_nonneg μ (fun _ => td_nonneg _ _)) (by positivity)).mp
    apply (pair_mean A x y).trans
    apply (mul_le_mul_of_nonneg_left (information A hp hp') (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hl, sq_sqrt (Nat.cast_nonneg n), ← exp_nat_mul]
    push_cast
    have hh := exp_le_exp.mpr (exponent hp hb m)
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ) * log 2 by positivity)]
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hm' : (m:ℝ) ≤ b := by exact_mod_cast (not_le.mp hm).le
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have he : 1 ≤ exp (p/8 - p * m / (16 * b)) := by
      rw [one_le_exp_iff, sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    have hc : 1 ≤ 2 * √(log 2) * √(n : ℝ) := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, mul_pow, sq_sqrt hl, sq_sqrt (Nat.cast_nonneg n)]
      nlinarith only [mul_le_mul log_two hn' (by norm_num) hl]
    exact (avg_le μ (fun s => td_le_one (ψ s x) (ψ s y))).trans (one_le_mul_of_one_le_of_one_le hc he)

/-- Taking a supremum *outside* the expectation. -/
def worst (μ : Law S) (ψ : S → Q n → Q n) : ℝ :=
  ⨆ z : Q n × Q n, avg μ (fun s => td (ψ s z.1) (ψ s z.2))

theorem below_worst (μ : Law S) (ψ : S → Q n → Q n) (x y : Q n) :
    (avg μ fun s => td (ψ s x) (ψ s y)) ≤ worst μ ψ := by
  apply le_ciSup (f := fun z : Q n × Q n => avg μ (fun s => td (ψ s z.1) (ψ s z.2))) _ (x,y)
  exact ⟨1, by rintro _ ⟨z, rfl⟩; exact avg_le μ (fun _ => td_le_one _ _)⟩

/-- Both inequalities in Eq. (1). The independent prefix may be any family of
state-valued maps. Only the suffix needs the local hypotheses. -/
theorem effective_depth (ν : Law P) (φ : P → Q n → Q n)
    (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b)
    (h : b ≤ m → Nonempty (Data n (m / b - 1) p μ ψ)) :
    (⨆ z : Q n × Q n, avg ν (fun t =>
      avg μ (fun s => td (ψ s (φ t z.1)) (ψ s z.2)))) ≤ worst μ ψ ∧
        worst μ ψ ≤ C p * √(n : ℝ) * exp (-p * m / (16 * b)) := by
  letI : Nonempty (Q n) := ⟨TraceNorm.basisState 1 0⟩
  constructor
  · exact ciSup_le fun z => avg_le ν fun t => below_worst μ ψ (φ t z.1) z.2
  · exact ciSup_le fun z => fixed_pair hn hp hp' hb h z.1 z.2

/-- The ceiling in Eq. (3). -/
def cutoff (n b : ℕ) (p ε δ : ℝ) : ℕ :=
  ⌈16 * b / p * log (2 * C p * √(n : ℝ) / (ε * δ))⌉₊

theorem after_cutoff {ε δ : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hp : 0 < p)
    (he : 0 < ε) (hd : 0 < δ) (hm : cutoff n b p ε δ ≤ m) :
    bound n b m p ≤ ε / 2 * δ := by
  let a := 2 * C p * √(n : ℝ) / (ε * δ)
  have hn' : 0 < n := by omega
  have hc : 0 < C p := by
    have hl : 0 < log 2 := by linarith [log_two]
    unfold C
    positivity
  have ha : 0 < a := by unfold a; positivity
  have hx : 16 * b / p * log a ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have ht : log a ≤ p * m / (16 * b) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hx
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hy : a ≤ exp (p * m / (16 * b)) := (log_le_iff_le_exp ha).mp ht
  unfold bound
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  unfold a at hy
  rw [div_le_iff₀ (by positivity)] at hy
  linarith

end
end NoisyRCS.Trace
