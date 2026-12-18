import NoisyRCS.Reference
import NoisyRCS.Diamond

/-! # Theorem 3 from an estimate on each long window

This interface records the remaining circuit estimate at each admissible
scale. The window is allowed to be shorter than the retained suffix. The
earlier gates and the restart state may depend on the complete record.
-/

namespace NoisyRCS.Uniform
open Reference Real
noncomputable section

variable {n m H N D : ℕ} {ζ p A B : ℝ} {S : Type} [Fintype S]
variable (μ : Law S) (Φ : S → Channel (2^n))

/-- The window estimate needed from the stopped expansion. -/
def Windows (m H N : ℕ) (ζ : ℝ) : Prop :=
  ∀ r : ℕ, ζ * log (4 * (N : ℝ)) ≤ r → (4*r+1)*H ≤ m →
    ∃ (W P : S → Channel (2^n)) (ω : S → State (2^n)),
      (∀ s, Φ s = (W s).comp (P s)) ∧
      avg μ (fun s => hermitianInduced (W s) (replace (ω s))) ≤ N * (1/4 : ℝ)^r

/-- Twice the operational distance, with the restart supremum taken
separately for each gate record. -/
def error (Ψ : S → Channel (2^n)) : ℝ :=
  avg μ fun s => 2 * restart (Ψ s) (Φ s)

theorem all_depths (P : S → Channel (2^n)) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hNn : N ≤ n) (hH : 0 < H) (hz : 2 ≤ ζ) (hw : Windows μ Φ m H N ζ) :
    error μ Φ (fun s => (Φ s).comp (P s)) ≤ error μ Φ Φ ∧
    error μ Φ Φ ≤ 2 * n * exp (-(m : ℝ)/(24*H*ζ)) := by
  constructor
  · exact avg_mono μ fun s => mul_le_mul_of_nonneg_left (restart_prefix _ _) (by norm_num)
  unfold error
  rw [avg_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (Diamond.envelope hn hN hNn hH hz
    (avg_le μ (fun s => restart_le_one (Φ s) (Φ s))) _) (min_le_right _ _)
  intro r hr hm
  obtain ⟨W, F, ω, he, hb⟩ := hw r hr hm
  simp_rw [he]
  exact (window_mean μ W F ω).trans hb

/-- The site-coverage exponent after bounding the two geometric scales. -/
theorem site_exponent (hn : 2 ≤ n) (hN : 1 ≤ N) (hNn : N ≤ n)
    (hH : 0 < H) (hz : 2 ≤ ζ) (hw : Windows μ Φ m H N ζ) (hp : 0 < p)
    (hA : H * p ≤ A) (hB : ζ ≤ B * (H : ℝ)^D) :
    error μ Φ Φ ≤ 2 * n * exp (-(p^(D+1) / (24 * B * A^(D+1))) * m) := by
  apply (all_depths μ Φ Φ hn hN hNn hH hz hw).2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have ht := Diamond.site_rate hp hH (by linarith : 0 < ζ) hA hB
  have hk := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m)
  rw [div_mul_eq_mul_div (1:ℝ), one_mul] at hk
  rw [neg_div, neg_mul, neg_le_neg_iff]
  exact hk

end
end NoisyRCS.Uniform
