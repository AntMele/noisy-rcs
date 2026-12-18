import NoisyRCS.Trace

/-! # Boundary cases of the entropy reduction

An exact replacement channel supplies the full data at any number of steps.
An identity channel cannot do so for a depth at which the upper bound is
less than the distance between two inputs. These tests exercise support,
normalization, coverage, independence and the order of the quantifiers.
-/

namespace NoisyRCS.Checks
open Trace Pinsker Real Matrix Entropy
open scoped ComplexOrder
noncomputable section

variable {p : ℝ} {d n b m : ℕ} {S : Type} [Fintype S]

theorem overlap_self (x : State d) : (change x x).val = 1 :=
  unitary.star_mul_self_of_mem x.positive.1.eigenvectorUnitary.2

theorem support_self (x : State d) : Supported x x := by
  intro i j h he
  rw [overlap_self, Matrix.one_apply] at h
  by_cases hij : i = j
  · exact hij.symm ▸ he
  · simp [hij] at h

theorem relative_self (x : State d) : relative x x (support_self x) = 0 := by
  unfold relative
  rw [overlap_self]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- At each step cover one more site. All information deficits vanish. -/
def resetBlock (n : ℕ) (p : ℝ) : Block n p 0 0 where
  steps := n
  support := fun j => Finset.univ.filter (fun i : Fin n => i.val = j)
  covered := fun i _ => ⟨i.val, i.isLt, by simp⟩
  F := fun _ => 0
  h := fun _ => 0
  H := fun s => s.card * log 2
  empty := by simp
  start := rfl
  finish := rfl
  initial := by simp
  loss := by simp
  localDeficit := by
    intro j _
    let A := fun k => Finset.univ.filter (fun i : Fin n => i.val = k)
    let T := untouched Finset.univ A j
    have hc : ((T \ A j).card : ℝ) + ((T ∩ A j).card : ℝ) = T.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter T (A j)
    change ((T ∩ A j).card : ℝ) * log 2 -
      (T.card * log 2 - (T \ A j).card * log 2) ≤ 0
    linarith only [congrArg (fun x => x * log 2) hc]

def resetData (μ : Law S) (ω : S → Q n) (p : ℝ) (r : ℕ) :
    Data n r p μ (fun s _ => ω s) where
  I := fun _ => 0
  terminal := by have : 0 ≤ log 2 := by linarith [log_two]
                 positivity
  blocks := fun _ _ => resetBlock n p
  center := ω
  supported := fun _ s => support_self (ω s)
  prepare := by intro x; simp [relative_self]

theorem identity_excluded (μ : Law S) (x y : Q n) (hn : 2 ≤ n) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hb : 0 < b) (h : bound n b m p < td x y) :
    ¬ Nonempty (Data n (m / b - 1) p μ (fun _ z => z)) := by
  intro A
  have hh := fixed_pair hn hp hp' hb (m := m) (fun _ => A) x y
  rw [avg_const] at hh
  exact h.not_ge hh

end
end NoisyRCS.Checks
