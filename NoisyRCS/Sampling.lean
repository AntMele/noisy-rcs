import NoisyRCS.Probability
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling from approximate prefix probabilities (Appendix C.4)

This file proves a distributional error guarantee for the classical part of the
one-dimensional sampler. The input is a consistent family of exact prefix
probabilities and a function approximating the unconditional child masses.
If every entry in a row is nonpositive, the conditional law is uniform.
Rounding the cumulative probabilities gives the law in `dyadic_error`.
The theorem `seeded_error` bounds TV directly for the inverse CDF algorithm
driven by one uniform integer per site. The real-valued arithmetic in this
model is noncomputable.

The approximation guarantee for a contraction of the noisy circuit, its cost,
and the error from the initial quantum truncation are separate questions.
-/

noncomputable section

namespace NoisyRCS.Sampling
open Finset

variable {q n k : ℕ}

theorem tv_triangle {α : Type} [Fintype α] (p r s : Law α) :
    tv p s ≤ tv p r + tv r s := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => abs_sub_le _ (r.mass i) _) (by norm_num)

/-! ## Nonnegative clipping without a lower bound on the prefix probability -/

/-- Normalization constant after clipping. -/
def clipSum (a : Fin q → ℝ) : ℝ := ∑ x, max (a x) 0

private theorem clip_le_total (a : Fin q → ℝ) (x : Fin q) :
    max (a x) 0 ≤ clipSum a :=
  single_le_sum (f := fun i => max (a i) 0) (fun _ _ => le_max_right _ _) (mem_univ x)

/-- Clip and normalize. At zero total mass, use a uniform conditional law. -/
def clipped (hq : 0 < q) (a : Fin q → ℝ) : Law (Fin q) where
  mass x := if clipSum a = 0 then 1 / (q : ℝ) else max (a x) 0 / clipSum a
  nonneg x := by
    split
    · positivity
    · exact div_nonneg (le_max_right _ _) ((le_max_right _ _).trans (clip_le_total a x))
  total := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    by_cases h : clipSum a = 0
    · simp [h, hq'.ne']
    · simp only [h, if_false, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h

theorem clip_scaled (hq : 0 < q) (a : Fin q → ℝ) (x : Fin q) :
    clipSum a * (clipped hq a).mass x = max (a x) 0 := by
  by_cases h : clipSum a = 0
  · have hle := clip_le_total a x
    rw [h] at hle
    rw [h, zero_mul]
    exact le_antisymm (le_max_right _ _) hle
  · simp only [clipped, h, if_false]
    exact mul_div_cancel₀ _ h

/-- Scaling a law changes its ℓ¹ mass by exactly the difference of scales. -/
theorem scale_l1 {α : Type} [Fintype α] (K : Law α) (a b : ℝ) :
    ∑ i, |a * K.mass i - b * K.mass i| = |a - b| := by
  simp_rw [← sub_mul, abs_mul, abs_of_nonneg (K.nonneg _)]
  rw [← mul_sum, K.total, mul_one]

/-- The unclipped vector may be signed. The left side is twice the prefix
mass times the conditional TV error when the prefix has positive mass.
At an impossible prefix the inequality still holds. -/
theorem clip_bound (hq : 0 < q) (v a : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, |v i - (∑ j, v j) * (clipped hq a).mass i| ≤
      2 * ∑ i, |v i - a i| := by
  have hclip : ∑ i, |v i - max (a i) 0| ≤ ∑ i, |v i - a i| := by
    apply sum_le_sum
    intro i _
    rcases le_total (a i) 0 with hi | hi
    · rw [max_eq_right hi, sub_zero, abs_of_nonneg (hv i),
        abs_of_nonneg (sub_nonneg.mpr (hi.trans (hv i)))]
      linarith
    · rw [max_eq_left hi]
  have hdiff : |clipSum a - ∑ j, v j| ≤ ∑ i, |v i - a i| := by
    rw [abs_sub_comm, clipSum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans hclip
  calc
    _ ≤ ∑ i, (|v i - max (a i) 0| +
          |clipSum a * (clipped hq a).mass i - (∑ j, v j) * (clipped hq a).mass i|) := by
        apply sum_le_sum
        intro i _
        rw [clip_scaled]
        exact abs_sub_le _ _ _
    _ ≤ _ := by
        rw [sum_add_distrib, scale_l1, two_mul]
        exact add_le_add hclip hdiff

/-- The same normalization estimate for an already normalized target. -/
theorem normalize_tv (hq : 0 < q) (p : Law (Fin q)) (a : Fin q → ℝ) :
    tv p (clipped hq a) ≤ ∑ i, |p.mass i - a i| := by
  have h := clip_bound hq p.mass a p.nonneg
  simp only [p.total, one_mul] at h
  unfold tv
  linarith

/-! ## Rounding a cumulative distribution on a uniform mesh -/

/-- Mass strictly below the integer cutoff j. -/
def cdf (p : Law (Fin q)) (j : ℕ) : ℝ :=
  ∑ i, if i.val < j then p.mass i else 0

@[simp] theorem cdf_zero (p : Law (Fin q)) : cdf p 0 = 0 := by simp [cdf]

@[simp] theorem cdf_end (p : Law (Fin q)) : cdf p q = 1 := by
  simpa [cdf] using p.total

theorem cdf_nonneg (p : Law (Fin q)) (j : ℕ) : 0 ≤ cdf p j := by
  apply sum_nonneg
  intro i _
  split
  · exact p.nonneg i
  · exact le_rfl

theorem cdf_step (p : Law (Fin q)) (x : Fin q) :
    cdf p (x.val + 1) - cdf p x.val = p.mass x := by
  unfold cdf
  rw [← sum_sub_distrib, sum_eq_single x]
  · simp
  · intro j _ hj
    have hne : j.val ≠ x.val := fun e => hj (Fin.ext e)
    have hiff : j.val < x.val + 1 ↔ j.val < x.val := by omega
    simp [hiff]
  · simp

/-- CDF rounded down to the grid 0, 1/M, …, 1. -/
def gridCDF (M : ℕ) (p : Law (Fin q)) (j : ℕ) : ℝ :=
  (⌊cdf p j * M⌋₊ : ℝ) / M

theorem grid_error {M : ℕ} (hM : 0 < M) (p : Law (Fin q)) (j : ℕ) :
    |cdf p j - gridCDF M p j| ≤ 1 / (M : ℝ) := by
  have h : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [gridCDF]
  nth_rw 1 [← mul_div_cancel_right₀ (cdf p j) h.ne']
  rw [← sub_div, abs_div,
    abs_of_pos h]
  exact div_le_div_of_nonneg_right (Nat.abs_sub_floor_le
    (mul_nonneg (cdf_nonneg p _) h.le)) h.le

/-- Law obtained by differencing adjacent rounded cutoffs. With M = 2^b
the cutoffs are dyadic, and the final cutoff equals one exactly. -/
def rounded {M : ℕ} (hM : 0 < M) (p : Law (Fin q)) : Law (Fin q) where
  mass x := gridCDF M p (x.val + 1) - gridCDF M p x.val
  nonneg x := by
    have h : cdf p x.val ≤ cdf p (x.val + 1) := by
      rw [← sub_nonneg, cdf_step]
      exact p.nonneg _
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
    exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  total := by
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    rw [Fin.sum_univ_eq_sum_range (fun i => gridCDF M p (i + 1) - gridCDF M p i),
        sum_range_sub]
    simp [gridCDF, hm.ne']

theorem rounded_pointwise {M : ℕ} (hM : 0 < M) (p : Law (Fin q)) (x : Fin q) :
    |p.mass x - (rounded hM p).mass x| ≤ 2 * (1 / (M : ℝ)) := by
  have eq : p.mass x - (rounded hM p).mass x =
      (cdf p (x.val + 1) - gridCDF M p (x.val + 1)) -
      (cdf p x.val - gridCDF M p x.val) := by
    change p.mass x - (gridCDF M p (x.val + 1) - gridCDF M p x.val) = _
    rw [← cdf_step p x]
    ring
  rw [eq, two_mul]
  exact (abs_sub _ _).trans (add_le_add (grid_error hM p _) (grid_error hM p _))

theorem rounded_tv {M : ℕ} (hM : 0 < M) (p : Law (Fin q)) :
    tv p (rounded hM p) ≤ (q : ℝ) * (1 / (M : ℝ)) := by
  have h := sum_le_sum (s := (univ : Finset (Fin q)))
    (fun x _ => rounded_pointwise hM p x)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold tv
  linarith

/-! ## The joint output law, including arbitrary dependencies on the prefix -/

/-- Strings of length k over the alphabet of size q. -/
abbrev Word (q k : ℕ) := Fin k → Fin q

/-- Pair the previous prefix with the new symbol, in chronological order. -/
def appendEquiv (q k : ℕ) : Word q k × Fin q ≃ Word q (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (k+1) => Fin q))

def child (y : Word q k) (x : Fin q) : Word q (k+1) :=
  appendEquiv q k (y, x)

theorem sum_children (f : Word q (k+1) → ℝ) :
    ∑ w, f w = ∑ y : Word q k, ∑ x : Fin q, f (child y x) := by
  rw [← (appendEquiv q k).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Canonical law on the sole empty string. -/
def start (q : ℕ) : Law (Word q 0) where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp [Word]

/-- A step first drawing the previous prefix from P and then drawing the new
symbol according to the conditional law K of that prefix. -/
def extend (P : Law (Word q k)) (K : Word q k → Law (Fin q)) :
    Law (Word q (k+1)) where
  mass w := let u := (appendEquiv q k).symm w
            P.mass u.1 * (K u.1).mass u.2
  nonneg w := mul_nonneg (P.nonneg _) ((K _).nonneg _)
  total := by
    rw [sum_children]
    simp only [child, Equiv.symm_apply_apply, ← mul_sum, Law.total, mul_one]

@[simp] theorem extend_child (P : Law (Word q k)) (K : Word q k → Law (Fin q))
    (y : Word q k) (x : Fin q) :
    (extend P K).mass (child y x) = P.mass y * (K y).mass x := by
  simp [extend, child]

abbrev Kernels (q : ℕ) := ∀ k, Word q k → Law (Fin q)

/-- Joint distribution generated from the empty prefix by K. -/
def run (K : Kernels q) : (k : ℕ) → Law (Word q k)
  | 0 => start q
  | k+1 => extend (run K k) (K k)

theorem initial_tv (P : Law (Word q 0)) : tv P (start q) = 0 := by
  have hh (w : Word q 0) : P.mass w = 1 := by
    have hu : (univ : Finset (Word q 0)) = {w} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun _ => Subsingleton.elim z w, fun _ => mem_univ z⟩
    simpa only [hu, sum_singleton] using P.total
  simp [tv, start, hh]

/-- Consistency of a family of exact prefix laws, only to the required depth. -/
def Consistent (P : ∀ k, Law (Word q k)) (n : ℕ) : Prop :=
  ∀ k, k < n → ∀ y : Word q k, ∑ x, (P (k+1)).mass (child y x) = (P k).mass y

theorem run_consistent (K : Kernels q) (n : ℕ) : Consistent (run K) n := by
  intro k _ y
  rw [show run K (k+1) = extend (run K k) (K k) from rfl]
  simp only [extend_child, ← mul_sum, Law.total, mul_one]

/-- Weighted local error. This uses child masses directly, so it remains
well-defined at a prefix with vanishing probability. -/
def localError (R : Law (Word q (k+1))) (P : Law (Word q k))
    (K : Word q k → Law (Fin q)) (y : Word q k) : ℝ :=
  (∑ x, |R.mass (child y x) - P.mass y * (K y).mass x|) / 2

/-- Propagate one step using the *exact* prefix weights. -/
theorem one_step (R : Law (Word q (k+1))) (P Q : Law (Word q k))
    (K : Word q k → Law (Fin q)) :
    tv R (extend Q K) ≤ (∑ y, localError R P K y) + tv P Q := by
  have h : ∀ y : Word q k,
      ∑ x, |R.mass (child y x) - Q.mass y * (K y).mass x| ≤
        2 * localError R P K y + |P.mass y - Q.mass y| := by
    intro y
    rw [← scale_l1 (K y) (P.mass y) (Q.mass y), localError, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact abs_sub_le _ _ _
  have g := sum_le_sum (s := (univ : Finset (Word q k))) (fun y _ => h y)
  rw [sum_add_distrib, ← mul_sum] at g
  unfold tv
  rw [sum_children]
  simp only [extend_child]
  linarith

/-- Telescoping the local TV losses gives the cost of the whole sample. -/
theorem sequential_tv (P : ∀ k, Law (Word q k)) (K : Kernels q) (n : ℕ) :
    tv (P n) (run K n) ≤
      ∑ k ∈ range n, ∑ y, localError (P (k+1)) (P k) (K k) y := by
  induction n with
  | zero => simp [run, initial_tv]
  | succ k ih =>
    rw [sum_range_succ, add_comm (_ : ℝ)]
    exact (one_step (P (k+1)) (P k) (run K k) (K k)).trans (add_le_add le_rfl ih)

/-- In particular, if P itself comes from kernels J, each summand is
a TV distance weighted by the probability of its prefix under J. -/
theorem tv_of_kernels (J K : Kernels q) (n : ℕ) :
    tv (run J n) (run K n) ≤
      ∑ k ∈ range n, ∑ y, (run J k).mass y * tv (J k y) (K k y) := by
  apply (sequential_tv (run J) K n).trans
  apply le_of_eq
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  unfold localError tv
  rw [show run J (k+1) = extend (run J k) (J k) from rfl]
  simp_rw [extend_child, ← mul_sub, abs_mul, abs_of_nonneg ((run J k).nonneg y)]
  rw [← mul_sum, mul_div_assoc]

/-! ## Precision budget in Appendix C.4 -/

/-- The table stores approximations of unconditional child masses, which
may be negative. Only rows with k less than the output length are used. -/
abbrev Estimates (q : ℕ) := ∀ k, Word q k → Fin q → ℝ

def clipKernels (hq : 0 < q) (E : Estimates q) : Kernels q :=
  fun k y => clipped hq (E k y)

def roundKernels {M : ℕ} (hM : 0 < M) (K : Kernels q) : Kernels q :=
  fun k y => rounded hM (K k y)

/-- No loss proportional to the reciprocal of the minimum prefix mass. -/
theorem clipped_tv (hq : 0 < q) (P : ∀ k, Law (Word q k)) (E : Estimates q)
    (hP : Consistent P n) :
    tv (P n) (run (clipKernels hq E) n) ≤
      ∑ k ∈ range n, ∑ y : Word q k, ∑ x, |(P (k+1)).mass (child y x) - E k y x| := by
  apply (sequential_tv P (clipKernels hq E) n).trans
  refine sum_le_sum fun k hk => sum_le_sum fun y _ => ?_
  have h := clip_bound hq (fun x => (P (k+1)).mass (child y x)) (E k y)
    (fun _ => (P (k+1)).nonneg _)
  rw [hP k (mem_range.mp hk) y] at h
  unfold localError clipKernels
  linarith

theorem rounded_process_tv {M : ℕ} (hM : 0 < M) (K : Kernels q) (n : ℕ) :
    tv (run K n) (run (roundKernels hM K) n) ≤
      (n : ℝ) * ((q : ℝ) * (1 / (M : ℝ))) := by
  apply (tv_of_kernels K (roundKernels hM K) n).trans
  calc
    _ ≤ ∑ _k ∈ range n, (q : ℝ) * (1 / (M : ℝ)) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ y, (run K k).mass y * ((q : ℝ) * (1 / (M : ℝ))) :=
          sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (rounded_tv hM (K k y)) ((run K k).nonneg y)
        _ = _ := by rw [← sum_mul, Law.total, one_mul]
    _ = _ := by simp

/-- Count all nonempty prefixes across levels 1 through n. -/
theorem prefix_count (hq : 2 ≤ q) (n : ℕ) :
    (∑ k ∈ range n, (q : ℝ) ^ (k+1)) ≤ (q : ℝ) ^ (n+1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ _ (k+1)]
    calc
      _ ≤ (q : ℝ) ^ (k+1) + (q : ℝ) ^ (k+1) := add_le_add ih le_rfl
      _ = (q : ℝ) ^ (k+1) * 2 := (mul_two _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)

/-- The q-ary sampler with denominator M for rounding each conditional CDF. -/
def sampleLaw {M : ℕ} (hq : 2 ≤ q) (hM : 0 < M) (E : Estimates q) (n : ℕ) :
    Law (Word q n) :=
  run (roundKernels hM (clipKernels (by omega : 0 < q) E)) n

/-- Deterministic accuracy of the classical postprocessing at any precision. -/
theorem sampling_error {M : ℕ} (hq : 2 ≤ q) (hM : 0 < M)
    (P : ∀ k, Law (Word q k)) (E : Estimates q) (hP : Consistent P n)
    (η : ℝ) (hη : 0 ≤ η)
    (hE : ∀ k, k < n → ∀ (y : Word q k) x, |(P (k+1)).mass (child y x) - E k y x| ≤ η) :
    tv (P n) (sampleLaw hq hM E n) ≤
      (q : ℝ) ^ (n+1) * η + (n : ℝ) * ((q : ℝ) * (1 / (M : ℝ))) := by
  have hqpos : 0 < q := by omega
  apply (tv_triangle (P n) (run (clipKernels hqpos E) n) _).trans
  refine add_le_add ((clipped_tv hqpos P E hP).trans ?_)
    (rounded_process_tv hM (clipKernels hqpos E) n)
  calc
    _ ≤ ∑ k ∈ range n, (q : ℝ) ^ (k+1) * η := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ ≤ ∑ _y : Word q k, ∑ _x : Fin q, η :=
          sum_le_sum fun y _ => sum_le_sum fun x _ => hE k (mem_range.mp hk) y x
        _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Word,
            Fintype.card_fun, Nat.cast_pow, pow_succ, mul_assoc]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (prefix_count hq n) hη

/-- With the two budgets of the manuscript, the sampling error is at most ε/2.
For a dyadic mesh take M to be a sufficiently large power of two. -/
theorem half_epsilon {M : ℕ} (hq : 2 ≤ q) (hM : 0 < M)
    (P : ∀ k, Law (Word q k)) (E : Estimates q) (hP : Consistent P n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hE : ∀ k, k < n → ∀ (y : Word q k) x,
      |(P (k+1)).mass (child y x) - E k y x| ≤ ε / (4 * (q : ℝ) ^ (n+1)))
    (hGrid : (n : ℝ) * ((q : ℝ) * (1 / (M : ℝ))) ≤ ε / 4) :
    tv (P n) (sampleLaw hq hM E n) ≤ ε / 2 := by
  have hqpos : 0 < q := by omega
  have h : (0 : ℝ) < (q : ℝ) ^ (n+1) := by positivity
  apply (sampling_error hq hM P E hP _ (by positivity) hE).trans
  rw [← div_div, mul_div_cancel₀ _ h.ne']
  linarith

/-- Number of random bits for a dyadic mesh meeting the rounding budget. -/
def meshBits (q n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈4 * (n : ℝ) * (q : ℝ) / ε⌉₊

/-- This choice gives the coarsest admissible dyadic mesh. -/
theorem meshBits_le_iff {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    meshBits q n ε ≤ b ↔
      (n : ℝ) * ((q : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ))) ≤ ε / 4 := by
  have hb : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  rw [meshBits, ← Nat.le_pow_iff_clog_le (by decide : 1 < 2), Nat.ceil_le,
    div_le_iff₀ hε, ← mul_div_assoc, mul_one, ← mul_div_assoc,
    div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

/-- The sampled joint law using the coarsest admissible dyadic mesh. -/
def dyadicLaw (hq : 2 ≤ q) (E : Estimates q) (n : ℕ) (ε : ℝ) : Law (Word q n) :=
  sampleLaw hq (by positivity : 0 < 2 ^ meshBits q n ε) E n

/-- Appendix C.4 with the dyadic precision chosen explicitly. -/
theorem dyadic_error (hq : 2 ≤ q) (P : ∀ k, Law (Word q k)) (E : Estimates q)
    (hP : Consistent P n) {ε : ℝ} (hε : 0 < ε)
    (hE : ∀ k, k < n → ∀ (y : Word q k) x,
      |(P (k+1)).mass (child y x) - E k y x| ≤ ε / (4 * (q : ℝ) ^ (n+1))) :
    tv (P n) (dyadicLaw hq E n ε) ≤ ε / 2 :=
  half_epsilon hq _ P E hP ε hε.le hE ((meshBits_le_iff hε _).mp le_rfl)

/-! ## Exact sampling of a rounded conditional law -/

variable {M : ℕ}

/-- An integer threshold for a random draw from 0 through M − 1. -/
def cutoff (p : Law (Fin q)) (M j : ℕ) : ℕ :=
  ⌊cdf p j * M⌋₊

@[simp] theorem cutoff_end (p : Law (Fin q)) : cutoff p M q = M := by
  simp [cutoff]

theorem cutoff_mono (p : Law (Fin q)) (M : ℕ) : Monotone (cutoff p M) := by
  intro i j hij
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
  apply sum_le_sum
  intro x _
  by_cases hx : x.val < i
  · simp [hx, lt_of_lt_of_le hx hij]
  · simp only [hx, if_false]
    split
    · exact p.nonneg _
    · exact le_rfl

private theorem last_cutoff (hq : 0 < q) (p : Law (Fin q)) (u : Fin M) :
    u.val < cutoff p M (q - 1 + 1) := by
  rw [Nat.sub_add_cancel hq, cutoff_end]
  exact u.isLt

private theorem exists_cutoff (hq : 0 < q) (p : Law (Fin q)) (u : Fin M) :
    ∃ j, u.val < cutoff p M (j + 1) :=
  ⟨_, last_cutoff hq p u⟩

/-- Inverse CDF sampling, choosing the first upper endpoint strictly above u. -/
def draw (hq : 0 < q) (p : Law (Fin q)) (u : Fin M) : Fin q :=
  ⟨Nat.find (exists_cutoff hq p u),
    lt_of_le_of_lt (Nat.find_min' (exists_cutoff hq p u) (last_cutoff hq p u)) (by omega)⟩

theorem draw_eq_iff (hq : 0 < q) (p : Law (Fin q)) (u : Fin M) (x : Fin q) :
    draw hq p u = x ↔
      cutoff p M x.val ≤ u.val ∧ u.val < cutoff p M (x.val + 1) := by
  have hs : u.val < cutoff p M ((draw hq p u).val + 1) :=
    Nat.find_spec (exists_cutoff hq p u)
  constructor
  · rintro rfl
    refine ⟨?_, hs⟩
    by_cases hz : (draw hq p u).val = 0
    · simp [hz, cutoff]
    have hlt : (draw hq p u).val - 1 < (draw hq p u).val := by omega
    have h := Nat.find_min (exists_cutoff hq p u) hlt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ (draw hq p u).val)] at h
    exact le_of_not_gt h
  · rintro ⟨ha, hb⟩
    apply Fin.ext
    apply le_antisymm (Nat.find_min' (exists_cutoff hq p u) hb)
    by_contra! h
    exact (not_lt_of_ge ((cutoff_mono p M (Nat.succ_le_of_lt h)).trans ha)) hs

/-- Sampling one symbol from a uniform integer reproduces the rounded law
exactly, including empty bins. Set M = 2^b to use b uniform bits. -/
theorem draw_frequency (hq : 0 < q) (hM : 0 < M) (p : Law (Fin q)) (x : Fin q) :
    ((univ.filter fun u : Fin M => draw hq p u = x).card : ℝ) / M =
      (rounded hM p).mass x := by
  have hbound : cutoff p M (x.val + 1) ≤ M :=
    (cutoff_mono p M x.isLt).trans_eq (cutoff_end p)
  have heq : (univ.filter fun u : Fin M => draw hq p u = x).map Fin.valEmbedding =
      Ico (cutoff p M x.val) (cutoff p M (x.val + 1)) := by
    ext i
    rw [mem_map, mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (draw_eq_iff hq p u x).mp (mem_filter.mp hu).2
    · intro hi
      let u : Fin M := ⟨i, hi.2.trans_le hbound⟩
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, (draw_eq_iff hq p u x).mpr hi⟩, rfl⟩
  rw [← card_map Fin.valEmbedding, heq, Nat.card_Ico,
    Nat.cast_sub (cutoff_mono p M (Nat.le_succ x.val)), sub_div]
  rfl

/-- Feed the sampler a string of independent uniform integers, one per site. -/
def generate (hq : 0 < q) (K : Kernels q) : (n : ℕ) → Word M n → Word q n
  | 0, _ => Fin.elim0
  | k+1, seed =>
    let u := (appendEquiv M k).symm seed
    let y := generate hq K k u.1
    child y (draw hq (K k y) u.2)

private theorem generate_child (hq : 0 < q) (K : Kernels q) (seed : Word M k) (u : Fin M) :
    generate hq K (k+1) (child seed u) =
      child (generate hq K k seed) (draw hq (K k (generate hq K k seed)) u) := by
  simp [generate, child]

/-- Every length-n output has exactly the probability assigned to it by
the recursive law. The left side counts its preimages among all M^n seeds. -/
theorem generate_frequency (hq : 0 < q) (hM : 0 < M) (K : Kernels q) (w : Word q n) :
    (∑ u : Word M n, if generate hq K n u = w then (1 : ℝ) else 0) / (M : ℝ) ^ n =
      (run (roundKernels hM K) n).mass w := by
  induction n with
  | zero =>
    have h (u : Word M 0) : generate hq K 0 u = w := Subsingleton.elim _ _
    simp [h, Word, run, start]
  | succ k ih =>
    obtain ⟨⟨y, x⟩, rfl⟩ := (appendEquiv q k).surjective w
    have eq (s : Word M k) (u : Fin M) :
        (if generate hq K (k+1) (child s u) = child y x then (1 : ℝ) else 0) =
        (if generate hq K k s = y then 1 else 0) *
        (if draw hq (K k y) u = x then 1 else 0) := by
      rw [generate_child]
      by_cases hs : generate hq K k s = y <;> simp [child, hs]
    change (∑ u : Word M (k+1),
        if generate hq K (k+1) u = child y x then (1 : ℝ) else 0) / (M : ℝ) ^ (k+1) =
      (extend (run (roundKernels hM K) k) (roundKernels hM K k)).mass (child y x)
    rw [sum_children, extend_child]
    simp_rw [eq, ← mul_sum]
    rw [← sum_mul, pow_succ, ← div_mul_div_comm, ih y]
    congr 1
    simpa [sum_boole, roundKernels] using draw_frequency hq hM (K k y) x

/-- TV guarantee for the actual map from uniform seeds to length-n words.
The mesh uses the minimum number of bits meeting the prescribed budget. -/
theorem seeded_error (hq : 2 ≤ q) (P : ∀ k, Law (Word q k)) (E : Estimates q)
    (hP : Consistent P n) {ε : ℝ} (hε : 0 < ε)
    (hE : ∀ k, k < n → ∀ (y : Word q k) x,
      |(P (k+1)).mass (child y x) - E k y x| ≤ ε / (4 * (q : ℝ) ^ (n+1))) :
    let B := 2 ^ meshBits q n ε
    let pos : 0 < q := by omega
    let K := clipKernels pos E
    (∑ w : Word q n, |(P n).mass w -
      (∑ u : Word B n, if generate pos K n u = w then (1 : ℝ) else 0) / (B : ℝ) ^ n|) / 2 ≤
        ε / 2 := by
  intro B pos K
  have hB : 0 < B := by unfold B; positivity
  simp_rw [generate_frequency pos hB K]
  exact dyadic_error hq P E hP hε hE

end NoisyRCS.Sampling
