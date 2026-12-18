import NoisyRCS.Probability
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # States and binary tests

The operational trace distance is the largest probability gap over all
binary tests. We specify effects by their action on density matrices.
-/

namespace NoisyRCS
open scoped ComplexOrder
noncomputable section

/-- A positive, trace-one operator on a d-dimensional system. -/
structure State (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  positive : mat.PosSemidef
  normalized : mat.trace = 1

structure Effect (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  hermitian : mat.IsHermitian
  valid : ∀ ρ : State d, (mat * ρ.mat).trace.re ∈ Set.Icc (0 : ℝ) 1

variable {d : ℕ}

instance : Nonempty (Effect d) :=
  ⟨⟨0, by simp [Matrix.IsHermitian], fun _ => by simp⟩⟩

def prob (e : Effect d) (ρ : State d) : ℝ := (e.mat * ρ.mat).trace.re

def td (ρ σ : State d) : ℝ := ⨆ e : Effect d, |prob e ρ - prob e σ|

theorem gap_le_one (ρ σ : State d) (e : Effect d) : |prob e ρ - prob e σ| ≤ 1 := by
  obtain ⟨a,b⟩ : 0 ≤ prob e ρ ∧ prob e ρ ≤ 1 := e.valid ρ
  obtain ⟨c,f⟩ : 0 ≤ prob e σ ∧ prob e σ ≤ 1 := e.valid σ
  rw [abs_le]
  constructor <;> linarith

theorem gap_le_td (ρ σ : State d) (e : Effect d) : |prob e ρ - prob e σ| ≤ td ρ σ :=
  le_ciSup (f := fun a => |prob a ρ - prob a σ|)
    ⟨1, by rintro _ ⟨x, rfl⟩; exact gap_le_one ρ σ x⟩ e

theorem td_nonneg (ρ σ : State d) : 0 ≤ td ρ σ :=
  le_trans (abs_nonneg _) (gap_le_td ρ σ (Classical.arbitrary _))

theorem td_le_one (ρ σ : State d) : td ρ σ ≤ 1 := ciSup_le (gap_le_one ρ σ)

theorem td_triangle (ρ σ τ : State d) : td ρ σ ≤ td ρ τ + td σ τ := by
  apply ciSup_le
  intro e
  apply (abs_sub_le (prob e ρ) (prob e τ) (prob e σ)).trans
  rw [abs_sub_comm (prob e τ)]
  exact add_le_add (gap_le_td _ _ _) (gap_le_td _ _ _)

/-- Every union of outcomes can be tested by a binary effect. -/
def Measurement {X : Type} [Fintype X] (M : State d → Law X) : Prop :=
  ∀ A : Finset X, ∃ E : Effect d, ∀ ρ, (∑ x ∈ A, (M ρ).mass x) = prob E ρ

theorem tv_le_td {X : Type} [Fintype X] {M : State d → Law X}
    (h : Measurement M) (ρ σ : State d) : tv (M ρ) (M σ) ≤ td ρ σ := by
  classical
  let f := fun x => (M ρ).mass x - (M σ).mass x
  let A := Finset.univ.filter (fun x => 0 ≤ f x)
  obtain ⟨e, he⟩ := h A
  have hz : ∑ x, f x = 0 := by
    simp [f, Finset.sum_sub_distrib, Law.total]
  have hid : (∑ x, |f x|) = 2 * (∑ x ∈ A, f x) - ∑ x, f x := by
    unfold A
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> rename_i ha
    · rw [abs_of_nonneg ha]; ring
    · rw [abs_of_neg (not_le.mp ha)]; ring
  change (∑ x, |f x|) / 2 ≤ _
  rw [hid, hz, sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold f
  rw [Finset.sum_sub_distrib, he, he]
  exact (le_abs_self _).trans (gap_le_td ρ σ e)

end
end NoisyRCS
