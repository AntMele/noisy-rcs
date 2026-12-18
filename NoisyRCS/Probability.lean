import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite gate records and output laws

A law may have atoms of mass zero. Nested averages over fixed laws implement
independent draws. All expectations in this module are finite sums.
-/

namespace NoisyRCS
open Finset
noncomputable section

/-- A probability mass function with real-valued arithmetic. -/
structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {X : Type*} [Fintype X]

def avg (P : Law X) (f : X → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem avg_mono (P : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem avg_nonneg (P : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg P f :=
  sum_nonneg fun x _ ↦ mul_nonneg (P.nonneg x) (h x)

@[simp] theorem avg_const (P : Law X) (z : ℝ) : avg P (fun _ ↦ z) = z := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem avg_congr (P : Law X) {f g : X → ℝ} (h : ∀ x, f x = g x) :
    avg P f = avg P g := congrArg (avg P) (funext h)

/-- Total variation distance. -/
def tv (P Q : Law X) : ℝ := (∑ x, |P.mass x - Q.mass x|) / 2

theorem avg_le (P : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : avg P f ≤ a :=
  (avg_mono P h).trans_eq (avg_const P a)

theorem avg_add (P : Law X) (f g : X → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_mul (P : Law X) (a : ℝ) (f : X → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp only [avg, mul_sum, mul_left_comm]

theorem avg_sq (P : Law X) (f : X → ℝ) : (avg P f)^2 ≤ avg P (fun x => (f x)^2) := by
  have h := avg_mono P (f := fun x => 2 * avg P f * f x)
    (g := fun x => (f x)^2 + (avg P f)^2) (fun x => by nlinarith [sq_nonneg (f x - avg P f)])
  rw [avg_add, avg_const, avg_mul] at h
  linarith

def tail (P : Law X) (f : X → ℝ) (a : ℝ) : ℝ := avg P (fun x => if a < f x then 1 else 0)

theorem tail_le (P : Law X) {f g : X → ℝ} {a b : ℝ}
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, a < f x → b ≤ g x) : b * tail P f a ≤ avg P g := by
  rw [tail, ← avg_mul]
  apply avg_mono
  intro x
  split
  · simpa using h x ‹_›
  · simpa using hg x

end
end NoisyRCS
