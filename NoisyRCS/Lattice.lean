import NoisyRCS.Sampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix E — stability of the truncated recursion

A node stores the pair `(a, z)` in the probability fitting argument. An edge of
coefficient `d i j` uses the pair `(z, z_j)` at its child. The variable `z` can
vanish or have either sign. Empty-frontier terms are absorbed into the diagonal
coefficient `alpha`. The residual accounts for omitted terms.

The finite graph can be a tree or a DAG. The rank is a decreasing natural number,
for example the remaining path-cost budget. The loss is the sum of absolute
residuals weighted by products of absolute edge coefficients, counting paths
with multiplicity. We derive a root error estimate without dividing by any
of the fitted variables. Only the cap, consistency of shared variables, and
a comparison of the two objectives enter the deterministic bound.

For a retained tree, compactness guarantees existence of a minimizing fit.
For a finite ensemble, `sampling_criterion` bounds the probability that
the total variation error exceeds ε. Its inputs include the omitted-term
expansion, the two weighted parity moments, the count of paths, the mean
envelope of the true variables, and a minimizing fit for each symbol.

This module does not derive these inputs from quantum circuits or analyze
the cost of obtaining coefficients and solving the linear programs.
The checks of the explicit square-lattice parameters concern the cover
expression and the closing inequalities only.
-/

namespace NoisyRCS.Lattice

noncomputable section

/-- Finite truncated system of linear equations. A zero coefficient means no edge. -/
structure System (V : Type*) where
  root : V
  alpha : V → ℝ
  d : V → V → ℝ
  rank : V → ℕ
  down : ∀ i j, d i j ≠ 0 → rank j < rank i

/-- Values at every node. The same representation describes true and fitted values. -/
structure Values (V : Type*) where
  a : V → ℝ
  z : V → ℝ

variable {V : Type*} (T : System V)

/-- The child uses the denominator of its parent as its numerator. -/
def Shared (x : Values V) : Prop :=
  ∀ i j, T.d i j ≠ 0 → x.a j = x.z i

/-- The box constraints and equalities in the fitting problem.
The residual equations are soft constraints and are *not* assumed exact. -/
structure Admissible (x : Values V) (C : ℝ) : Prop where
  share : Shared T x
  base : x.z T.root = 1
  lo : 0 ≤ x.a T.root
  hi : x.a T.root ≤ 1
  bounded : ∀ i, |x.z i| ≤ C

/-- Cross-multiplication transports errors even when a denominator is zero. -/
def det (x y : Values V) (i : V) : ℝ := x.a i * y.z i - y.a i * x.z i

variable [Fintype V]

/-- Difference between the numerator and its retained expansion. -/
def residual (x : Values V) (i : V) : ℝ :=
  x.a i - T.alpha i * x.z i - ∑ j, T.d i j * x.z j

/-- Weighted residuals along paths of length at most `k` from `i`. -/
def lossAt (x : Values V) : ℕ → V → ℝ
  | 0, i => |residual T x i|
  | k + 1, i => |residual T x i| + ∑ j, |T.d i j| * lossAt x k j

/-- The complete weighted objective. Every edge strictly decreases the rank. -/
def loss (x : Values V) : ℝ := lossAt T x (T.rank T.root) T.root

theorem lossAt_nonneg (x : Values V) (k : ℕ) (i : V) :
    0 ≤ lossAt T x k i := by
  induction k generalizing i with
  | zero => exact abs_nonneg _
  | succ k ih =>
    rw [lossAt]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (ih j))

/-- The sign on the child determinants is negative because shared variables
appear on opposite sides in the parent and child pairs. -/
theorem det_recursion {x y : Values V} (hx : Shared T x) (hy : Shared T y) (i : V) :
    det x y i = residual T x i * y.z i - residual T y i * x.z i -
      ∑ j, T.d i j * det x y j := by
  have swap : (∑ j, T.d i j * det x y j) =
      (∑ j, T.d i j * y.z j) * x.z i - (∑ j, T.d i j * x.z j) * y.z i := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : T.d i j = 0
    · simp [h]
    · rw [det, hx i j h, hy i j h]
      ring
  rw [swap, residual, residual, det]
  ring

private theorem abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add a (-b)

/-- A nodewise bound with its full finite descendant expansion. -/
theorem det_bound {C : ℝ} {x y : Values V} (hx : Admissible T x C)
    (hy : Admissible T y C) (k : ℕ) (i : V) (h : T.rank i ≤ k) :
    |det x y i| ≤ C * (lossAt T x k i + lossAt T y k i) := by
  have step (j : V) :
      |residual T x j * y.z j - residual T y j * x.z j| ≤
      C * (|residual T x j| + |residual T y j|) := by
    refine (abs_sub_bound _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add, mul_comm C, mul_comm C]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.bounded j) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hx.bounded j) (abs_nonneg _))
  induction k generalizing i with
  | zero =>
    have leaf (j : V) : T.d i j = 0 := by
      by_contra hn
      exact Nat.not_lt_zero (T.rank j) (lt_of_lt_of_le (T.down i j hn) h)
    rw [det_recursion T hx.share hy.share, lossAt, lossAt]
    simpa only [leaf, zero_mul, Finset.sum_const_zero, sub_zero] using step i
  | succ k ih =>
    rw [det_recursion T hx.share hy.share, lossAt, lossAt]
    refine (abs_sub_bound _ _).trans ?_
    have child : |∑ j, T.d i j * det x y j| ≤
        C * ((∑ j, |T.d i j| * lossAt T x k j) + ∑ j, |T.d i j| * lossAt T y k j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hn : T.d i j = 0
      · simp [hn]
      · rw [abs_mul]
        have hj := Nat.le_of_lt_succ (lt_of_lt_of_le (T.down i j hn) h)
        refine (mul_le_mul_of_nonneg_left (ih j hj) (abs_nonneg (T.d i j))).trans_eq ?_
        ring
    exact (add_le_add (step i) child).trans_eq (by ring)

/-- Stability of the fitted probability. An additive suboptimality of `err` in
the weighted objective costs at most `C * err` at the root. -/
theorem root_error {C err : ℝ} {x y : Values V} (hx : Admissible T x C)
    (hy : Admissible T y C) (fit : loss T y ≤ loss T x + err) :
    |x.a T.root - y.a T.root| ≤ C * (2 * loss T x + err) := by
  have h : |det x y T.root| ≤ C * (loss T x + loss T y) :=
    det_bound T hx hy _ T.root le_rfl
  rw [det, hx.base, hy.base, mul_one, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith)
    ((abs_nonneg _).trans (hx.bounded T.root)))

/-- Optimizing a uniformly perturbed objective adds at most twice its
uniform error to the comparison against a feasible point. -/
theorem rounded_objective {C r : ℝ} {x y : Values V} (hx : Admissible T x C)
    (hy : Admissible T y C) (f : Values V → ℝ)
    (approx : ∀ w, Admissible T w C → |f w - loss T w| ≤ r)
    (opt : ∀ w, Admissible T w C → f y ≤ f w) :
    loss T y ≤ loss T x + 2 * r := by
  linarith [(abs_le.mp (approx x hx)).2, (abs_le.mp (approx y hy)).1, opt x hx]

/-- Pointwise estimate including failure of the cap. Here `M` bounds all true
ratios. The optimizer is only compared with the truth when this is feasible. -/
theorem root_error_with_cap {C M : ℝ} {x y : Values V} (hC : 0 < C)
    (hx : Admissible T x M) (hy : Admissible T y C)
    (fit : Admissible T x C → loss T y ≤ loss T x) :
    |x.a T.root - y.a T.root| ≤ M / C + 2 * C * loss T x := by
  have hl : 0 ≤ loss T x := lossAt_nonneg T x _ _
  rcases le_total M C with h | h
  · have hx' : Admissible T x C := { hx with bounded := fun i => (hx.bounded i).trans h }
    have hh := root_error T (err := 0) hx' hy (by simpa using fit hx')
    have hM := (abs_nonneg _).trans (hx.bounded T.root)
    linarith [div_nonneg hM hC.le]
  · have hone := (le_div_iff₀ hC).mpr (show (1 : ℝ) * C ≤ M by simpa using h)
    have hprob : |x.a T.root - y.a T.root| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx.lo, hy.hi], by linarith [hx.hi, hy.lo]⟩
    exact hprob.trans (hone.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hC.le) hl)))

/-! ## Existence of an exact fit minimizing the weighted objective -/

/-- The loss depends continuously on any continuous choice of all node variables. -/
theorem continuous_loss {X : Type*} [TopologicalSpace X] (f : X → Values V)
    (ha : ∀ i, Continuous fun w => (f w).a i)
    (hz : ∀ i, Continuous fun w => (f w).z i) :
    Continuous fun w => loss T (f w) := by
  have he (i : V) : Continuous fun w => |residual T (f w) i| := by
    unfold residual
    exact (((ha i).sub (continuous_const.mul (hz i))).sub
      (continuous_finset_sum _ (fun j _ => continuous_const.mul (hz j)))).abs
  have h (k : ℕ) (i : V) : Continuous fun w => lossAt T (f w) k i := by
    induction k generalizing i with
    | zero => exact he i
    | succ k ih =>
      simp only [lossAt]
      exact (he i).add (continuous_finset_sum _ fun j _ => continuous_const.mul (ih j))
  exact h _ _

/-- On a retained tree the box-constrained minimization always attains its
minimum. `parent` lists each nonroot vertex's unique parent and there are no
edges into the root. Vertices below zero-weight edges can be pruned.
This is an existence result over the reals, independent of how the LP is solved. -/
theorem exists_minimizer {C : ℝ} (hC : 1 ≤ C) (parent : V → V)
    (edge : ∀ i j, T.d i j ≠ 0 → j ≠ T.root ∧ parent j = i)
    (incoming : ∀ j, j ≠ T.root → T.d (parent j) j ≠ 0) :
    ∃ y, Admissible T y C ∧ ∀ x, Admissible T x C → loss T y ≤ loss T x := by
  classical
  let L : ℝ × (V → ℝ) := (0, fun _ => -C)
  let U : ℝ × (V → ℝ) := (1, fun _ => C)
  let z (w : ℝ × (V → ℝ)) (i : V) := if i = T.root then (1 : ℝ) else w.2 i
  let f (w : ℝ × (V → ℝ)) : Values V :=
    ⟨fun i => if i = T.root then w.1 else z w (parent i), z w⟩
  have hz (i : V) : Continuous fun w => z w i := by
    by_cases h : i = T.root
    · simp only [z, if_pos h]
      exact continuous_const
    · simp only [z, if_neg h]
      exact (continuous_apply i).comp continuous_snd
  have ha (i : V) : Continuous fun w => (f w).a i := by
    by_cases h : i = T.root
    · simp only [f, if_pos h]
      exact continuous_fst
    · simp only [f, if_neg h]
      exact hz _
  have hlu : L ≤ U := ⟨zero_le_one, fun _ => (show -C ≤ C by linarith)⟩
  obtain ⟨w, hw, hopt⟩ := (isCompact_Icc (a := L) (b := U)).exists_isMinOn
    ⟨L, le_rfl, hlu⟩ (continuous_loss T f ha hz).continuousOn
  refine ⟨f w, ?_, ?_⟩
  · have hlo : 0 ≤ w.1 := hw.1.1
    have hhi : w.1 ≤ 1 := hw.2.1
    refine ⟨?_, by simp [f, z], by simpa [f] using hlo, by simpa [f] using hhi, ?_⟩
    · intro i j h
      simp only [f, if_neg (edge i j h).1, (edge i j h).2]
    · intro i
      by_cases h : i = T.root
      · simpa [f, z, h] using hC
      · simp only [f, z, if_neg h]
        exact abs_le.mpr ⟨hw.1.2 i, hw.2.2 i⟩
  · intro x hx
    let u : ℝ × (V → ℝ) := (x.a T.root, x.z)
    have hu : u ∈ Set.Icc L U :=
      ⟨⟨hx.lo, fun i => (abs_le.mp (hx.bounded i)).1⟩,
       ⟨hx.hi, fun i => (abs_le.mp (hx.bounded i)).2⟩⟩
    have hz' : z u = x.z := by
      funext i
      by_cases h : i = T.root <;> simp [z, u, h, hx.base]
    have ha' : (f u).a = x.a := by
      funext i
      by_cases h : i = T.root
      · simp [f, h, u]
      · simp only [f, if_neg h, hz']
        exact (hx.share (parent i) i (incoming i h)).symm
    have hu' : f u = x := congrArg₂ Values.mk ha' hz'
    exact (hopt hu).trans_eq (congrArg (loss T) hu')

/-! ## Finite averages and omitted paths -/

section Averaging

variable {Ω P : Type*} [Fintype Ω] [Fintype P]

/-- Finite averaging over gate draws and true prefixes. We allow unnormalized
weights, in particular the statement also applies to subprobabilities. -/
theorem mean_root_error (S : Ω → System V) (x y : Ω → Values V) (p M : Ω → ℝ)
    {C : ℝ} (hC : 0 < C) (hp : ∀ w, 0 ≤ p w)
    (hx : ∀ w, Admissible (S w) (x w) (M w)) (hy : ∀ w, Admissible (S w) (y w) C)
    (fit : ∀ w, Admissible (S w) (x w) C → loss (S w) (y w) ≤ loss (S w) (x w)) :
    ∑ w, p w * |(x w).a (S w).root - (y w).a (S w).root| ≤
      (∑ w, p w * M w) / C + 2 * C * ∑ w, p w * loss (S w) (x w) := by
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  refine (mul_le_mul_of_nonneg_left
    (root_error_with_cap (S w) hC (hx w) (hy w) (fit w)) (hp w)).trans_eq ?_
  ring

/-- Prefix cancellation also covers zero-mass prefixes, where no division
identity is needed. The numerator may be signed. -/
theorem cancel_denominator {p : ℝ} (hp : 0 ≤ p) (a b m : ℝ) :
    p * (|a| * |b| * |m / p|) ≤ |m| * |a| * |b| := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  · rw [abs_div, abs_of_pos h, ← mul_div_assoc, ← mul_div_assoc]
    exact le_of_eq ((div_eq_iff h.ne').mpr (by ring))

/-- The two parity classes can be dependent. This weighted Cauchy–Schwarz
estimate uses only their separate second moments. -/
theorem parity_bound (m a b : Ω → ℝ) {A B Z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∑ w, |m w| * |a w| ^ 2 ≤ Z * A ^ 2)
    (hb : ∑ w, |m w| * |b w| ^ 2 ≤ Z * B ^ 2) :
    ∑ w, |m w| * |a w| * |b w| ≤ Z * A * B := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * A * B by positivity)
  have h : (2 * A * B) * (∑ w, |m w| * |a w| * |b w|) ≤
      B ^ 2 * (∑ w, |m w| * |a w| ^ 2) + A ^ 2 * ∑ w, |m w| * |b w| ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    linarith [mul_nonneg (abs_nonneg (m w)) (sq_nonneg (B * |a w| - A * |b w|))]
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg B))
    (mul_le_mul_of_nonneg_left hb (sq_nonneg A))).trans_eq (by ring))

/-- The generating-function bound on paths controls any tail of the series. -/
theorem path_tail (cost : P → ℕ) {l : ℕ} (long : ∀ j, l ≤ cost j)
    {A t K : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (small : A ≤ t)
    (count : ∑ j, t ^ cost j ≤ K) :
    ∑ j, A ^ cost j ≤ K * (A / t) ^ l := by
  have hr := div_nonneg hA ht.le
  have hs : A / t ≤ 1 := (div_le_one ht).mpr small
  refine le_trans ?_ (mul_le_mul_of_nonneg_right count (pow_nonneg hr l))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    A ^ cost j = t ^ cost j * (A / t) ^ cost j := by
      rw [← mul_pow, mul_div_cancel₀ _ ht.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hs (long j))
      (pow_nonneg ht.le _)

/-- Estimate the mean true loss from omitted paths. `p` is the joint weight
of the circuit and true prefix. `m j` is the corresponding weight with the
path neighborhood deleted, possibly signed. `a j` and `b j` are the products
of the even and odd coefficients. Their costs `e j` and `o j` count sites
with multiplicity. For the manuscript take `Z = ζ ^ (Δ + 1)`.

The omitted-term expansion, the weighted second moments, and the generating
function estimate are hypotheses here. Independence between the two parities
is not required. -/
theorem omitted_path_bound (S : Ω → System V) (x : Ω → Values V) (p : Ω → ℝ)
    (m a b : P → Ω → ℝ) (e o : P → ℕ) {l : ℕ} {η Z t K : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hη : 0 < η) (hZ : 0 ≤ Z) (ht : 0 < t) (small : Z * η ≤ t)
    (long : ∀ j, l ≤ e j + o j)
    (count : ∑ j, t ^ (e j + o j) ≤ K)
    (tail : ∀ w, 0 < p w → loss (S w) (x w) ≤
      ∑ j, |a j w| * |b j w| * |m j w / p w|)
    (ha : ∀ j, ∑ w, |m j w| * |a j w| ^ 2 ≤ Z ^ (e j + o j) * (η ^ e j) ^ 2)
    (hb : ∀ j, ∑ w, |m j w| * |b j w| ^ 2 ≤ Z ^ (e j + o j) * (η ^ o j) ^ 2) :
    ∑ w, p w * loss (S w) (x w) ≤ K * (Z * η / t) ^ l := by
  have step (w : Ω) : p w * loss (S w) (x w) ≤ ∑ j, |m j w| * |a j w| * |b j w| := by
    rcases (hp w).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (tail w h) h.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => cancel_denominator h.le _ _ _
  refine (Finset.sum_le_sum (fun w _ => step w)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (path_tail (fun j => e j + o j) long (mul_nonneg hZ hη.le) ht small count)
  apply Finset.sum_le_sum
  intro j _
  refine (parity_bound (m j) (a j) (b j) (pow_pos hη (e j)) (pow_pos hη (o j))
    (ha j) (hb j)).trans_eq ?_
  rw [mul_assoc, ← pow_add, mul_pow]

/-- The two geometric errors for a single symbol. `D` is the paper's `B'`,
`A` is the weighted activity `ζ ^ (Δ + 1) * η`, and the two prefactors are
explicit uniform bounds. -/
theorem geometric_error (S : Ω → System V) (x y : Ω → Values V) (p M : Ω → ℝ)
    {l : ℕ} {D B A t H K : ℝ} (hD : 0 < D) (hp : ∀ w, 0 ≤ p w)
    (hx : ∀ w, Admissible (S w) (x w) (M w)) (hy : ∀ w, Admissible (S w) (y w) (D ^ l))
    (fit : ∀ w, Admissible (S w) (x w) (D ^ l) → loss (S w) (y w) ≤ loss (S w) (x w))
    (env : ∑ w, p w * M w ≤ H * B ^ l)
    (tail : ∑ w, p w * loss (S w) (x w) ≤ K * (A / t) ^ l) :
    ∑ w, p w * |(x w).a (S w).root - (y w).a (S w).root| ≤
      H * (B / D) ^ l + 2 * K * (D * A / t) ^ l := by
  refine (mean_root_error S x y p M (pow_pos hD l) hp hx hy fit).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right env (pow_nonneg hD.le l))
    (mul_le_mul_of_nonneg_left tail (show 0 ≤ 2 * D ^ l by positivity))).trans_eq ?_
  rw [div_pow, div_pow, div_pow, mul_pow]
  ring

open Sampling

/-- Finite-ensemble version of the conditional TV estimate in Appendix E.
One LP is solved for each candidate output `i`. The fitted roots are normalized
jointly. This theorem uses the actual true-prefix weights in the average.

The assumptions are the feasible true assignment, a minimizer of each bounded
problem, the true-ratio envelope, and omitted path data as in
`omitted_path_bound`. The two bases are less than one for `B < D` and
`D * (Z * η) < t`. -/
theorem conditional_tv {q : ℕ} (hq : 0 < q) (law : Ω → Law (Fin q))
    (S : Fin q → Ω → System V) (x y : Fin q → Ω → Values V)
    (p : Ω → ℝ) (M : Fin q → Ω → ℝ)
    (m a b : Fin q → P → Ω → ℝ) (e o : P → ℕ) {l : ℕ} {D B H η Z t K : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hD : 0 < D) (hη : 0 < η) (hZ : 0 ≤ Z)
    (ht : 0 < t) (small : Z * η ≤ t)
    (truth : ∀ i w, (law w).mass i = (x i w).a (S i w).root)
    (hx : ∀ i w, Admissible (S i w) (x i w) (M i w))
    (hy : ∀ i w, Admissible (S i w) (y i w) (D ^ l))
    (opt : ∀ i w z, Admissible (S i w) z (D ^ l) → loss (S i w) (y i w) ≤ loss (S i w) z)
    (env : ∀ i, ∑ w, p w * M i w ≤ H * B ^ l)
    (long : ∀ j, l ≤ e j + o j)
    (count : ∑ j, t ^ (e j + o j) ≤ K)
    (tail : ∀ i w, 0 < p w → loss (S i w) (x i w) ≤
      ∑ j, |a i j w| * |b i j w| * |m i j w / p w|)
    (ha : ∀ i j, ∑ w, |m i j w| * |a i j w| ^ 2 ≤ Z ^ (e j + o j) * (η ^ e j) ^ 2)
    (hb : ∀ i j, ∑ w, |m i j w| * |b i j w| ^ 2 ≤ Z ^ (e j + o j) * (η ^ o j) ^ 2) :
    ∑ w, p w * tv (law w) (clipped hq fun i => (y i w).a (S i w).root) ≤
      q * (H * (B / D) ^ l + 2 * K * (D * (Z * η) / t) ^ l) := by
  refine (Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
    (normalize_tv hq (law w) fun i => (y i w).a (S i w).root) (hp w))).trans ?_
  simp_rw [truth, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : Fin q) := geometric_error (S i) (x i) (y i) p (M i) hD hp
    (hx i) (hy i) (fun w => opt i w (x i w)) (env i)
    (omitted_path_bound (S i) (x i) p (m i) (a i) (b i) e o hp hη hZ ht small long count
      (tail i) (ha i) (hb i))
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  simp [mul_add]

end Averaging

/-! ## Choice of the cap and the truncation budget -/

/-- The strict sampling criterion allows a *rational* base for the LP cap.
The two rates then lie strictly below one. -/
theorem choose_cap {B A t : ℝ} (hB : 1 ≤ B) (hA : 0 < A) (small : B * A < t) :
    ∃ D : ℚ, B < (D : ℝ) ∧ (D : ℝ) * A < t ∧
      B / (D : ℝ) < 1 ∧ (D : ℝ) * A / t < 1 := by
  obtain ⟨D, hl, hr⟩ := exists_rat_btwn ((lt_div_iff₀ hA).mpr small)
  have hD : 0 < (D : ℝ) := lt_trans (by linarith : 0 < B) hl
  have ht := (mul_pos hD hA).trans ((lt_div_iff₀ hA).mp hr)
  exact ⟨D, hl, (lt_div_iff₀ hA).mp hr, (div_lt_one hD).mpr hl,
    (div_lt_one ht).mpr ((lt_div_iff₀ hA).mp hr)⟩

/-- The factor in the cover estimate for the explicit square-lattice example,
with space-time dimension 3, R = 8 and u = 0.00174. -/
theorem square_cover :
    ((5 : ℝ) ^ 5 / 4 ^ 4) ^ ((3 : ℝ) / 8) * (1 + 0.00174 * (1 + 0.00174)) ^ 300 < 4.31 := by
  have h₁ : ((5 : ℝ) ^ 5 / 4 ^ 4) ^ ((3 : ℝ) / 8) < 2.5556 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.5556) h 8
    rw [← Real.rpow_mul_natCast (by positivity),
      show ((3 : ℝ) / 8) * (↑(8 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast] at hh
    norm_num at hh
  have h₂ : (1 + (0.00174 : ℝ) * (1 + 0.00174)) ^ 300 < 1.6862 := by norm_num
  exact (mul_le_mul h₁.le h₂.le (by positivity) (by norm_num)).trans_lt (by norm_num)

/-- Rational checks for closing the square-lattice criterion. This uses
`D = 4.32` and bounds both rates by 0.998. The separate circuit estimate
establishing η = 0.00165 is outside this calculation. -/
theorem square_criterion :
    (0.00165 : ℝ) * (1 + 0.00174) ^ 25 < 0.00174 ∧
    (25 : ℝ) ^ 25 / 24 ^ 24 * (2 * 0.0073 + 0.0073 ^ 2) < 0.977 ∧
    (4.31 : ℝ) / 4.32 < 0.998 ∧ (4.32 : ℝ) * 0.00165 / 0.0073 < 0.998 := by
  norm_num

section SamplingGuarantee

open Sampling

variable {Ω : Type*} [Fintype Ω] {n q l : ℕ}

/-- A logarithmic cutoff for two geometric errors. A common upper bound
`r ∈ (0,1)` on the rates works. For instance one can use `r = 0.998` in
the square-lattice example. -/
theorem logarithmic_budget {r a b H K ε δ : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hH : 0 < H) (hK : 0 ≤ K) (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a) (har : a ≤ r) (hb : 0 ≤ b) (hbr : b ≤ r)
    (cut : Real.log (n * (q : ℝ) * (H + 2 * K) / (ε * δ)) / (-Real.log r) ≤ l) :
    n * ((q : ℝ) * (H * a ^ l + 2 * K * b ^ l)) ≤ ε * δ := by
  let G : ℝ := n * (q : ℝ) * (H + 2 * K)
  have hG : 0 < G := by unfold G; positivity
  have step : G * r ^ l ≤ ε * δ := by
    apply (Real.log_le_log_iff (mul_pos hG (pow_pos hr l)) (mul_pos hε hδ)).mp
    rw [Real.log_mul hG.ne' (pow_pos hr l).ne', Real.log_pow]
    have hlog : 0 < - Real.log r := neg_pos.mpr (Real.log_neg hr hr')
    have hcut : Real.log (G / (ε * δ)) ≤ l * (- Real.log r) :=
      (div_le_iff₀ hlog).mp cut
    rw [Real.log_div hG.ne' (mul_pos hε hδ).ne'] at hcut
    linarith
  refine le_trans ?_ step
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha har l) hH.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbr l)
    (show 0 ≤ 2 * K by positivity)
  have hs := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ n * (q : ℝ) by positivity)
  unfold G
  simpa only [add_mul, mul_assoc] using hs

/-- Average the sequential TV bound and apply Markov over circuits. The
per-site estimate is exactly in the form of `conditional_tv`, with joint
weights given by the gate mass times the *true* prefix probability.
It also applies when some prefixes are impossible. -/
theorem ensemble_failure (ρ : Law Ω) (J K : Ω → Kernels q) {L ε δ : ℝ}
    (hε : 0 < ε)
    (localBound : ∀ k, k < n →
      ∑ z : Ω × Word q k, ρ.mass z.1 * (run (J z.1) k).mass z.2 *
        tv (J z.1 k z.2) (K z.1 k z.2) ≤ L)
    (budget : (n : ℝ) * L ≤ ε * δ) :
    tail ρ (fun w => tv (run (J w) n) (run (K w) n)) ε ≤ δ := by
  apply le_of_mul_le_mul_left _ hε
  refine (tail_le ρ (g := fun w => tv (run (J w) n) (run (K w) n))
    (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    (fun _ h => h.le)).trans ?_
  refine (avg_mono ρ (fun w => tv_of_kernels (J w) (K w) n)).trans (le_trans ?_ budget)
  unfold avg
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (k : ℕ) (hk : k ∈ Finset.range n) := localBound k (Finset.mem_range.mp hk)
  simp_rw [Fintype.sum_prod_type] at h
  exact (Finset.sum_le_sum h).trans_eq (by simp)

/-- Probability of the circuit and its true prefix of length k. -/
def joint (ρ : Law Ω) (J : Ω → Kernels q) (k : ℕ) (z : Ω × Word q k) : ℝ :=
  ρ.mass z.1 * (run (J z.1) k).mass z.2

/-- Finite sampling criterion from Appendix E. This packages the precise
hypotheses needed at every level, including the LP minimization and the
moment and counting assumptions for omitted paths. `J` is the true process
and `F` the process using normalized fitted roots. The index types of vertices
and paths may change between levels.

The bound concerns accuracy of the exact fitted laws. This theorem does not
estimate running time or show that a particular ensemble supplies the input
hypotheses. -/
theorem sampling_criterion {U P : ℕ → Type*} [∀ k, Fintype (U k)] [∀ k, Fintype (P k)]
    (ρ : Law Ω) (J F : Ω → Kernels q) (hn : 0 < n) (hq : 0 < q)
    {D B H η Z t K ε δ r : ℝ} (hB : 1 ≤ B) (hD : B < D)
    (hη : 0 < η) (hZ : 0 < Z) (ht : D * (Z * η) < t) (hH : 0 < H) (hK : 0 ≤ K)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hr : max (B / D) (D * (Z * η) / t) ≤ r) (hr' : r < 1)
    (cut : Real.log (n * (q : ℝ) * (H + 2 * K) / (ε * δ)) / (-Real.log r) ≤ l)
    (S : ∀ k, Fin q → Ω × Word q k → System (U k))
    (x y : ∀ k, Fin q → Ω × Word q k → Values (U k))
    (M : ∀ k, Fin q → Ω × Word q k → ℝ)
    (m a b : ∀ k, Fin q → P k → Ω × Word q k → ℝ) (e o : ∀ k, P k → ℕ)
    (truth : ∀ k, k < n → ∀ i (z : Ω × Word q k),
      (J z.1 k z.2).mass i = (x k i z).a (S k i z).root)
    (fitted : ∀ k, k < n → ∀ z : Ω × Word q k,
      F z.1 k z.2 = clipped hq fun i => (y k i z).a (S k i z).root)
    (hx : ∀ k, k < n → ∀ i z, Admissible (S k i z) (x k i z) (M k i z))
    (hy : ∀ k, k < n → ∀ i z, Admissible (S k i z) (y k i z) (D ^ l))
    (opt : ∀ k, k < n → ∀ i z v, Admissible (S k i z) v (D ^ l) →
      loss (S k i z) (y k i z) ≤ loss (S k i z) v)
    (env : ∀ k, k < n → ∀ i, ∑ z, joint ρ J k z * M k i z ≤ H * B ^ l)
    (long : ∀ k, k < n → ∀ j, l ≤ e k j + o k j)
    (count : ∀ k, k < n → ∑ j, t ^ (e k j + o k j) ≤ K)
    (omitted : ∀ k, k < n → ∀ i z, 0 < joint ρ J k z → loss (S k i z) (x k i z) ≤
      ∑ j, |a k i j z| * |b k i j z| * |m k i j z / joint ρ J k z|)
    (ha : ∀ k, k < n → ∀ i j,
      ∑ z, |m k i j z| * |a k i j z| ^ 2 ≤ Z ^ (e k j + o k j) * (η ^ e k j) ^ 2)
    (hb : ∀ k, k < n → ∀ i j,
      ∑ z, |m k i j z| * |b k i j z| ^ 2 ≤ Z ^ (e k j + o k j) * (η ^ o k j) ^ 2) :
    tail ρ (fun w => tv (run (J w) n) (run (F w) n)) ε ≤ δ := by
  have hD' : 0 < D := by linarith
  have hA := mul_pos hZ hη
  have ht' := (mul_pos hD' hA).trans ht
  have small := (le_mul_of_one_le_left hA.le (hB.trans hD.le)).trans ht.le
  have hp := div_pos (show 0 < B by linarith) hD'
  have rates := max_le_iff.mp hr
  have hbudget := logarithmic_budget hn hq hH hK hε hδ (hp.trans_le rates.1) hr'
    hp.le rates.1 (div_pos (mul_pos hD' hA) ht').le rates.2 cut
  refine ensemble_failure ρ J F hε ?_ hbudget
  intro k hk
  have hw (z : Ω × Word q k) : 0 ≤ joint ρ J k z :=
    mul_nonneg (ρ.nonneg z.1) ((run (J z.1) k).nonneg z.2)
  have hc := conditional_tv hq (fun z : Ω × Word q k => J z.1 k z.2)
    (S k) (x k) (y k) (joint ρ J k) (M k) (m k) (a k) (b k) (e k) (o k)
    hw hD' hη hZ.le ht' small (truth k hk) (hx k hk) (hy k hk) (opt k hk)
    (env k hk) (long k hk) (count k hk) (omitted k hk) (ha k hk) (hb k hk)
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro z _
  rw [fitted k hk z]
  rfl

end SamplingGuarantee

end
end NoisyRCS.Lattice
