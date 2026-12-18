import NoisyRCS.Trace
import NoisyRCS.Sampling

/-! # Theorem 2, distributional error

We combine the entropy reduction with the finite-seed simulation. The input
obligations are local entropy data and estimates of the retained circuit's
prefix probabilities. No running-time claim is made for obtaining these data.
-/

namespace NoisyRCS.Simulation
noncomputable section
open Trace Sampling

variable {n b m : ℕ} {ε δ p : ℝ} {S P : Type} [Fintype S] [Fintype P]
variable {μ : Law S} {ψ : S → Q n → Q n}

/-- Prefix data for the exact target R of a numerical simulation.
The estimates can be signed. A prefix is allowed to have zero probability. -/
structure Table (n : ℕ) (ε : ℝ) (R : Law (Word 2 n)) where
  levels : ∀ k, Law (Word 2 k)
  exactOutput : levels n = R
  consistent : Consistent levels n
  estimate : Estimates 2
  accurate : ∀ k, k < n → ∀ (y : Word 2 k) x,
    |(levels (k+1)).mass (child y x) - estimate k y x| ≤ ε / (4 * (2 : ℝ) ^ (n + 1))

variable {R : Law (Word 2 n)}

def output (T : Table n ε R) : Law (Word 2 n) := dyadicLaw le_rfl T.estimate n ε

theorem numerical (T : Table n ε R) (he : 0 < ε) : tv R (output T) ≤ ε / 2 := by
  have hh := dyadic_error (q := 2) le_rfl T.levels T.estimate T.consistent he
    (by simpa using T.accurate)
  rwa [T.exactOutput] at hh

/-- Keeping the entire circuit when its depth is below the cutoff. -/
theorem short (he : 0 < ε) (μ : Law S) (R : S → Law (Word 2 n))
    (T : ∀ s, Table n ε (R s)) : tail μ (fun s => tv (R s) (output (T s))) ε = 0 := by
  have hn : ∀ s, ¬ ε < tv (R s) (output (T s)) := fun s => by
    linarith [numerical (T s) he]
  simp [tail, hn]

/-- Above the cutoff the trace distance pays for truncation and the second
half of the error budget pays for numerical precision. The restart state is
independent of the suffix. The measurement and estimates use only the suffix.
The probability is over the gates, with the seed already averaged in the
law of the classical simulation. -/
theorem long (ν : Law P) (φ : P → Q n → Q n) (x y : Q n)
    (hn : 2 ≤ n) (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b)
    (he : 0 < ε) (hd : 0 < δ) (hm : Trace.cutoff n b p ε δ ≤ m)
    (A : b ≤ m → Nonempty (Data n (m / b - 1) p μ ψ))
    (M : S → Q n → Law (Word 2 n)) (hM : ∀ s, Measurement (M s))
    (T : ∀ s, Table n ε (M s (ψ s y))) :
    (avg ν fun t => tail μ (fun s =>
      tv (M s (ψ s (φ t x))) (output (T s))) ε) ≤ δ := by
  apply avg_le
  intro t
  apply le_of_mul_le_mul_left _ (half_pos he)
  apply le_trans _ ((fixed_pair hn hp.le hp' hb A (φ t x) y).trans
    (after_cutoff hn hb hp he hd hm))
  apply tail_le μ (fun _ => td_nonneg _ _)
  intro s h
  have ht := tv_triangle (M s (ψ s (φ t x))) (M s (ψ s y)) (output (T s))
  linarith only [h, ht, numerical (T s) he, tv_le_td (hM s) (ψ s (φ t x)) (ψ s y)]

end
end NoisyRCS.Simulation
