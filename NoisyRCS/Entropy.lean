import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Appendix C · Relative entropy estimates

The regularized one-gate estimate in Lemma C.2 is split into three parts.
`mixture` compares primitives on each side of 1/C. `local_contraction`
iterates the one-step entropy comparison. `gate_contraction` derives the
paper's coefficient in an ordered real module, assuming the twirl identity,
domination, properties of the quadratic form, the entropy derivative and
the Jensen and data-processing estimates. In this argument `D t` represents
the relative entropy from ρ to (1 − t)σ + tρ. The proof of
`diagonal_mixture` supplies these calculus inputs for positive finite
probability vectors directly.

For Lemma C.3, `record_loss` treats the change of law for finite records
given a divergence chain rule. `cover` telescopes the resulting local
losses over arbitrary overlapping supports given the partial-trace and
convexity bound. `block_decay` iterates the resulting bound.

No derivation of the matrix logarithm identities, the twirl, quantum data
processing or convergence of the regularized entropies is asserted here.
The cover argument concerns real expected deficits. Instantiating them for
the circuit requires the corresponding quantum identities.
-/

noncomputable section

namespace NoisyRCS.Entropy

open Real Set

/-- An elementary logarithm estimate used for the count of iterations. -/
private theorem two_mul_gap {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    2 * (1 - a) ≤ (-log a) * (1 + a) := by
  have hi : 0 ≤ a⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ ha).mpr ha'.le)
  have h := le_log_one_add_of_nonneg hi
  rw [show 1 + (a⁻¹ - 1) = a⁻¹ by ring, log_inv] at h
  apply (div_le_iff₀ (show 0 < 1 + a by linarith)).mp
  calc
    _ = 2 * (a⁻¹ - 1) / (a⁻¹ - 1 + 2) := by
      rw [div_eq_div_iff (by positivity) (show a⁻¹ - 1 + 2 ≠ 0 by linarith)]
      field_simp
      ring_nf
      simp
    _ ≤ _ := h

/-- The ceiling in Lemma C.2 costs no extra factor in the final rate. -/
theorem powerChoice {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hC : 2 ≤ log C)
    (hpos : 0 < C) :
    ∃ k : ℕ, a ^ k ≤ 1 / C ∧ (k : ℝ) * (1 - a) ≤ log C := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨1, by simpa using (one_div_pos.mpr hpos).le, by simp; linarith⟩
  have hneg : 0 < -log a := neg_pos.mpr (log_neg ha ha')
  have hc : 0 < log C := by linarith
  let k := ⌈log C / -log a⌉₊
  refine ⟨k, ?_, ?_⟩
  · apply (log_le_log_iff (pow_pos ha k) (one_div_pos.mpr hpos)).mp
    rw [log_pow, one_div, log_inv]
    have h := (div_le_iff₀ hneg).mp (Nat.le_ceil (log C / -log a))
    change (k : ℝ) * log a ≤ -log C
    change log C ≤ (k : ℝ) * -log a at h
    linarith
  · have hlt : (k : ℝ) < log C / -log a + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hc.le hneg.le)
    have h1 : (1 - a) / -log a ≤ (1 + a) / 2 := by
      rw [div_le_div_iff₀ hneg (by norm_num : (0 : ℝ) < 2)]
      linarith [two_mul_gap ha ha']
    calc
      _ ≤ (log C / -log a + 1) * (1 - a) :=
        mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.mpr ha'.le)
      _ = log C * ((1 - a) / -log a) + (1 - a) := by ring
      _ ≤ log C * ((1 + a) / 2) + (1 - a) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left h1 hc.le) _
      _ ≤ log C := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr ha'.le)]

/-- Primitive of the comparison weight (1 − t)/(1 + (C − 1)t). -/
private def primitive (C t : ℝ) : ℝ :=
  (C * log (1 + (C - 1) * t) - (C - 1) * t) / (C - 1)^2

private theorem primitive_deriv {C x : ℝ} (hC : 16 ≤ C) (hx : 0 ≤ x) :
    HasDerivAt (primitive C) ((1 - x) / (1 + (C - 1) * x)) x := by
  have hc : 0 < C - 1 := by linarith
  have hy : 0 < 1 + (C - 1) * x := by positivity
  have h := (hasDerivAt_id' x).const_mul (C - 1)
  have hl := ((hasDerivAt_const x (1 : ℝ)).add h).log hy.ne'
  unfold primitive
  convert ((hl.const_mul C).sub h).div_const ((C - 1)^2) using 1
  field_simp
  ring

private theorem log16_bounds : 2 ≤ log 16 ∧ log 16 ≤ 128 / 45 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

/-- At most one third of the comparison weight lies to the left of 1/C. -/
private theorem primitive_bound {C : ℝ} (hC : 16 ≤ C) :
    3 * primitive C (1 / C) ≤ primitive C 1 := by
  have hc : 0 < C := by linarith
  have hb : 0 < C - 1 := by linarith
  have hi : 1 / C ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hC
  have hq : 0 < 2 - 1 / C := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (2 - 1 / C) / 2 by positivity)
  rw [log_div hq.ne' two_ne_zero] at hl
  have hr := log_le_sub_one_of_pos (show 0 < 16 / C by positivity)
  rw [log_div (by norm_num) hc.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at hr
  norm_num at hr
  have hi2 : (1 / C)^2 ≤ (1 / 16 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hi 2
  have h : 0 ≤ log C - 3 * log (2 - 1 / C) - 1 + 4 / C - 3 * (1 / C)^2 := by
    rw [show 16 / C = 16 * (1 / C) by ring] at hr
    rw [show 4 / C = 4 * (1 / C) by ring]
    linarith only [hi, hi2, hl, hr, log_two_gt_d9]
  unfold primitive
  rw [show 1 + (C - 1) * (1 / C) = 2 - 1 / C by field_simp; ring,
    show 1 + (C - 1) * 1 = C by ring, ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hb)).mpr
  apply sub_nonneg.mp
  convert mul_nonneg hc.le h using 1
  field_simp
  ring

/-- Scalar mixture estimate. For regularized quantum relative entropy,
`R t` represents (1 + (C − 1)t) Γ_{σ+t(ρ−σ)}(ρ−σ). We assume its monotonicity
and the derivative formula, and compare primitives on both sides of 1/C. -/
theorem mixture {C α : ℝ} (hC : 16 ≤ C) (hα : 0 ≤ α) (hα' : α ≤ 1 / C)
    (D R : ℝ → ℝ) (hD : D 1 = 0) (hR : MonotoneOn R (Icc 0 1)) (hR0 : 0 ≤ R 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt D (-R t * ((1 - t) / (1 + (C - 1) * t))) t) :
    2 / 3 * D 0 ≤ D α := by
  let c := 1 / C
  have hc : c ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans hα hα', (div_le_iff₀ (by linarith : 0 < C)).mpr (by linarith)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hRc : 0 ≤ R c := hR0.trans (hR h0 hc hc.1)
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (1 - t) / (1 + (C - 1) * t) :=
    div_nonneg (sub_nonneg.mpr ht.2)
      (add_nonneg zero_le_one (mul_nonneg (by linarith) ht.1))
  have hd : AntitoneOn D (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hu := interior_subset ht
    rw [(hderiv t hu).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hR0.trans (hR h0 hu hu.1))) (hw t hu)
  let F (t : ℝ) := D t + R c * primitive C t
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F ((R c - R t) * ((1 - t) / (1 + (C - 1) * t))) t := by
    convert (hderiv t ht).add ((primitive_deriv hC ht.1).const_mul (R c)) using 1
    ring
  have hleft : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hc.2
  have hright : Icc c 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1 le_rfl
  have hL : MonotoneOn F (Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun t ht => (hf t (hleft ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (hleft (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hu := hleft (interior_subset ht)
    rw [(hf t hu).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hR hu hc (interior_subset ht).2)) (hw t hu)
  have hH : AntitoneOn F (Icc c 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c 1)
      (fun t ht => (hf t (hright ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (hright (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hu := hright (interior_subset ht)
    rw [(hf t hu).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hR hc hu (interior_subset ht).1)) (hw t hu)
  have hl := hL (left_mem_Icc.mpr hc.1) (right_mem_Icc.mpr hc.1) hc.1
  have hh := hH (left_mem_Icc.mpr hc.2) (right_mem_Icc.mpr hc.2) hc.2
  have hp : 3 * primitive C c ≤ primitive C 1 := primitive_bound hC
  have hp0 : primitive C 0 = 0 := by simp [primitive]
  unfold F at hl hh
  rw [hp0, mul_zero, add_zero] at hl
  rw [hD, zero_add] at hh
  apply le_trans _ (hd ⟨hα, hα'.trans hc.2⟩ hc hα')
  linarith only [hl, hh, mul_le_mul_of_nonneg_left hp hRc]

/-- Iteration of the one-step entropy comparison from operator Jensen and
data processing. Here `loss` is the entropy lost by the gate. -/
theorem iterate {a loss : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (D : ℝ → ℝ) (hD : D 1 = 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, D (a * t) ≤ loss + D t) (k : ℕ) :
    D (a ^ k) ≤ (k : ℝ) * loss := by
  induction k with
  | zero => simp [hD]
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ]
    exact le_trans (hstep _ ⟨pow_nonneg ha k, pow_le_one₀ ha ha'⟩) (by linarith)

/-- The factor in the one-gate estimate before comparison with Choi purity.
`out` is the output divergence and `hstep` is the one-step comparison.
The direct data-processing bound `hdpi` also covers a = 1. -/
theorem local_contraction {a C out : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 16 ≤ C)
    (D R : ℝ → ℝ) (hD : D 1 = 0) (hR : MonotoneOn R (Icc 0 1)) (hR0 : 0 ≤ R 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt D (-R t * ((1 - t) / (1 + (C - 1) * t))) t)
    (hdpi : out ≤ D 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, D (a * t) ≤ D 0 - out + D t) :
    out ≤ (1 - 2 * (1 - a) / (3 * log C)) * D 0 := by
  rcases ha'.eq_or_lt with rfl | ha'
  · simpa using hdpi
  have hc : 2 ≤ log C := log16_bounds.1.trans (log_le_log (by norm_num) hC)
  obtain ⟨k, hk, hk'⟩ := powerChoice ha ha' hc (by linarith)
  have he := (mixture hC (pow_nonneg ha k) hk D R hD hR hR0 hderiv).trans
    (iterate ha ha'.le D hD hstep k)
  have hb := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ha'.le)
  rw [mul_right_comm (k : ℝ)] at hb
  have hg := hb.trans (mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hdpi))
  rw [sub_mul, one_mul, le_sub_comm, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith : 0 < 3 * log C)]
  linarith only [hg]

/-- Comparison with the paper's coefficient κ_d. The parameter `m` denotes
the square of the gate dimension d. -/
theorem rate_comparison {m θ C : ℝ} (hm : 1 < m) (hm' : m ≤ C) (hC : 16 ≤ C)
    (hθ : θ ≤ 1) :
    2 * C * (1 - θ) / (3 * (C - 1) * log C) ≤
      2 * (1 - (m * θ - 1) / (m - 1)) / (3 * log C) := by
  have hc := log_pos (by linarith : 1 < C)
  have h1 : 0 < C - 1 := by linarith
  have h2 : 0 < m - 1 := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (m - 1) * (3 * log C) = (m - 1) * 3 * log C by ring, ← mul_assoc, ← mul_assoc,
    ← mul_assoc _ (3 * (C - 1)) (log C)]
  apply mul_le_mul_of_nonneg_right _ hc.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hθ)]

/-- The contraction rate belongs to [0,1] for every permitted purity. -/
theorem rate_bounds {C θ : ℝ} (hC : 16 ≤ C) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    2 * C * (1 - θ) / (3 * (C - 1) * log C) ∈ Icc (0 : ℝ) 1 := by
  have hl : 2 ≤ log C := log16_bounds.1.trans (log_le_log (by norm_num) hC)
  have hc : 0 < C := by linarith
  have hd : 0 < 3 * (C - 1) * log C :=
    mul_pos (by linarith) (by linarith)
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hθ.2)) hd.le, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith [mul_nonneg hc.le hθ.1, mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ C - 1 by linarith)]

/-! ### The order argument on the regularized segment -/

section Segment
variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- The domination condition survives regularizing the input towards σ. -/
theorem regularized_order {C u : ℝ} (hC : 1 ≤ C) (hu : u ∈ Icc (0 : ℝ) 1)
    {ρ σ : E} (hs : 0 ≤ σ) (h : ρ ≤ C • σ) :
    (1 - u) • ρ + u • σ ≤ C • σ := by
  have hh : σ ≤ C • σ := by
    simpa using smul_le_smul_of_nonneg_right hC hs
  calc
    _ ≤ (1 - u) • (C • σ) + u • (C • σ) :=
      add_le_add (smul_le_smul_of_nonneg_left h (sub_nonneg.mpr hu.2))
        (smul_le_smul_of_nonneg_left hh hu.1)
    _ = _ := by rw [← add_smul, sub_add_cancel, one_smul]

/-- Comparison of the two rescaled points of the segment. -/
theorem segment_order {C s t : ℝ} {ρ σ : E} (h : ρ ≤ C • σ) (hst : s ≤ t) :
    (1 + (C - 1) * s) • (σ + t • (ρ - σ)) ≤
      (1 + (C - 1) * t) • (σ + s • (ρ - σ)) := by
  apply sub_nonneg.mp
  convert smul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h) using 1
  module

/-- Monotonicity of the weighted quadratic form along a segment.
The cone `P` may be restricted to the positive definite matrices on the
chosen support. Only positive multiples of segment points need belong to it. -/
theorem weighted_mono {C : ℝ} (hC : 16 ≤ C) {ρ σ : E} (h : ρ ≤ C • σ)
    (Γ : E → ℝ) (P : Set E)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, 0 < b → b • (σ + t • (ρ - σ)) ∈ P)
    (hΓ : AntitoneOn Γ P)
    (hhom : ∀ x ∈ P, ∀ b : ℝ, 0 < b → Γ (b • x) = Γ x / b) :
    MonotoneOn (fun t : ℝ => (1 + (C - 1) * t) * Γ (σ + t • (ρ - σ))) (Icc 0 1) := by
  have pos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 + (C - 1) * u :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hu.1)
  have mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : σ + u • (ρ - σ) ∈ P := by
    simpa using hP u hu 1 one_pos
  intro s hs t ht hst
  have hcmp := hΓ (hP t ht _ (pos s hs)) (hP s hs _ (pos t ht)) (segment_order h hst)
  rw [hhom _ (mem s hs) _ (pos t ht), hhom _ (mem t ht) _ (pos s hs),
    div_le_div_iff₀ (pos t ht) (pos s hs)] at hcmp
  simpa only [mul_comm] using hcmp

/-- Lemma C.2 for regularized segments, conditional on the matrix-analytic
inputs. `m = d²`, `θ` is the Choi purity and the condition on `a` is the
second-moment twirl identity. The Jensen and data-processing estimates are
explicit assumptions. All constants, including the case a = 1, are derived. -/
theorem gate_contraction {m θ a C out : ℝ} (hm : 1 < m) (hm' : m ≤ C)
    (hC : 16 ≤ C) (hθ : θ ≤ 1) (hθ' : 1 ≤ m * θ)
    (htwirl : a = (m * θ - 1) / (m - 1)) {ρ σ : E} (h : ρ ≤ C • σ)
    (Γ : E → ℝ) (P : Set E)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, 0 < b → b • (σ + t • (ρ - σ)) ∈ P)
    (hΓ : AntitoneOn Γ P) (hΓ0 : 0 ≤ Γ σ)
    (hhom : ∀ x ∈ P, ∀ b : ℝ, 0 < b → Γ (b • x) = Γ x / b)
    (D : ℝ → ℝ) (hD : D 1 = 0) (hD0 : 0 ≤ D 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt D (-(1 - t) * Γ (σ + t • (ρ - σ))) t)
    (hdpi : out ≤ D 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, D (a * t) ≤ D 0 - out + D t) :
    out ≤ (1 - 2 * C * (1 - θ) / (3 * (C - 1) * log C)) * D 0 := by
  have hm0 := sub_pos.mpr hm
  have ha : 0 ≤ a := by rw [htwirl]; exact div_nonneg (sub_nonneg.mpr hθ') hm0.le
  have ha' : a ≤ 1 := by
    rw [htwirl, div_le_iff₀ hm0]
    nlinarith
  let R (t : ℝ) := (1 + (C - 1) * t) * Γ (σ + t • (ρ - σ))
  have hr : MonotoneOn R (Icc 0 1) := weighted_mono hC h Γ P hP hΓ hhom
  have hr0 : 0 ≤ R 0 := by simpa [R] using hΓ0
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt D (-R t * ((1 - t) / (1 + (C - 1) * t))) t := by
    have hu : 0 < 1 + (C - 1) * t :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) ht.1)
    convert hderiv t ht using 1
    unfold R
    field_simp
    ring
  apply (local_contraction ha ha' hC D R hD hr hr0 hd hdpi hstep).trans
  rw [htwirl]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (rate_comparison hm hm' hC hθ) 1) hD0

end Segment

/-- A common contraction factor passes to the limit along regularizations.
Convergence of the two relative entropies is an explicit analytic input. -/
theorem regularized_limit {κ d e : ℝ} (D E : ℕ → ℝ)
    (hd : Filter.Tendsto D Filter.atTop (nhds d))
    (he : Filter.Tendsto E Filter.atTop (nhds e))
    (h : ∀ i, E i ≤ (1 - κ) * D i) : e ≤ (1 - κ) * d :=
  le_of_tendsto_of_tendsto' he (hd.const_mul (1 - κ)) h

/-! ### A direct instantiation for diagonal states -/

/-- The mixture inequality for faithful diagonal states in a common basis.
The only assumptions are normalization, positivity, domination and the
ranges of α and C. Here the derivative and order estimates are proved
directly from the finite probability vectors. -/
theorem diagonal_mixture {ι : Type*} [Fintype ι] {C α : ℝ} (hC : 16 ≤ C)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / C)
    (ρ σ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hσ : ∀ i, 0 < σ i)
    (hρ1 : ∑ i, ρ i = 1) (hσ1 : ∑ i, σ i = 1) (hdom : ∀ i, ρ i ≤ C * σ i) :
    2 / 3 * (∑ i, ρ i * (log (ρ i) - log (σ i))) ≤
      ∑ i, ρ i * (log (ρ i) - log ((1 - α) * σ i + α * ρ i)) := by
  let D (t : ℝ) := ∑ i, ρ i * (log (ρ i) - log (σ i + t * (ρ i - σ i)))
  let P : Set (ι → ℝ) := {x | ∀ i, 0 < x i}
  let Γ (x : ι → ℝ) := ∑ i, (ρ i - σ i)^2 / x i
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : ι) : 0 < σ i + t * (ρ i - σ i) := by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using hσ i
    rw [show σ i + t * (ρ i - σ i) = (1 - t) * σ i + t * ρ i by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hσ i).le)
      (mul_pos h (hρ i))
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (b : ℝ) (hb : 0 < b) :
      b • (σ + t • (ρ - σ)) ∈ P := fun i => mul_pos hb (pos t ht i)
  have hc : AntitoneOn Γ P := by
    intro x hx y _ hxy
    exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hx i) (hxy i)
  have hom (x : ι → ℝ) (_ : x ∈ P) (b : ℝ) (_ : 0 < b) : Γ (b • x) = Γ x / b := by
    unfold Γ
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  let R (t : ℝ) := (1 + (C - 1) * t) * Γ (σ + t • (ρ - σ))
  have hR : MonotoneOn R (Icc 0 1) :=
    weighted_mono (ρ := ρ) (σ := σ) hC hdom Γ P hP hc hom
  have hR0 : 0 ≤ R 0 := by
    simp only [R, mul_zero, add_zero, zero_smul, one_mul]
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hσ i).le
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt D (-R t * ((1 - t) / (1 + (C - 1) * t))) t := by
    have hg : 0 < 1 + (C - 1) * t :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) ht.1)
    have hsum : ∑ i, (ρ i - σ i) = 0 := by rw [Finset.sum_sub_distrib, hρ1, hσ1, sub_self]
    have he : -R t * ((1 - t) / (1 + (C - 1) * t)) =
        ∑ i, (-(1 - t) * ((ρ i - σ i)^2 / (σ i + t * (ρ i - σ i))) - (ρ i - σ i)) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero, ← Finset.mul_sum]
      change -((1 + (C - 1) * t) * Γ (σ + t • (ρ - σ))) *
        ((1 - t) / (1 + (C - 1) * t)) = -(1 - t) * Γ (σ + t • (ρ - σ))
      field_simp
      ring
    rw [he]
    apply HasDerivAt.fun_sum (A := fun i t => ρ i * (log (ρ i) - log (σ i + t * (ρ i - σ i))))
    intro i _
    have hp := pos t ht i
    have hl := ((hasDerivAt_const t (σ i)).add
      ((hasDerivAt_id' t).mul_const (ρ i - σ i))).log hp.ne'
    convert (((hasDerivAt_const t (log (ρ i))).sub hl).const_mul (ρ i)) using 1
    field_simp
    ring
  have hD1 : D 1 = 0 := by simp [D]
  have hD0 : D 0 = ∑ i, ρ i * (log (ρ i) - log (σ i)) := by simp [D]
  rw [← hD0]
  apply le_trans (mixture hC hα hα' D R hD1 hR hR0 hd)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [show σ i + α * (ρ i - σ i) = (1 - α) * σ i + α * ρ i by ring]

/-! ### Conditioning on the classical record -/

/-- The classical record term is nonnegative, including outcomes of zero
probability. The design has masses μ and the record law has masses μw. -/
theorem record_nonneg {ι : Type*} [Fintype ι] (μ w : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, μ i = 1) (hm : ∑ i, μ i * w i = 1) :
    0 ≤ ∑ i, μ i * w i * log (w i) := by
  calc
    0 = ∑ i, (μ i * w i - μ i) := by rw [Finset.sum_sub_distrib, hn, hm, sub_self]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h : w i - 1 ≤ w i * log (w i) := by
        rcases (hw i).eq_or_lt with hz | hz
        · simp [← hz]
        have hlog := log_le_sub_one_of_pos (inv_pos.mpr hz)
        rw [log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hz.le
        rw [mul_sub, mul_inv_cancel₀ hz.ne'] at hmul
        linarith
      simpa only [mul_assoc, mul_sub, mul_one] using mul_le_mul_of_nonneg_left h (hμ i)

/-- The finite-record one-step inequality from Lemma C.3. Here `inF` is the
whole deficit, `h` its local contribution, `out` the local divergence after
the gate, `next` the conditional whole deficit and `extra` the conditional
reference divergence. The chain rule and the local bound are inputs. -/
theorem record_loss {ι : Type*} [Fintype ι] {inF h out κ : ℝ} (μ w next extra : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, μ i = 1) (hm : ∑ i, μ i * w i = 1)
    (hextra : ∀ i, 0 ≤ extra i)
    (hchain : out + (inF - h) =
      (∑ i, μ i * w i * log (w i)) + ∑ i, μ i * w i * (next i + extra i))
    (hgate : out ≤ (1 - κ) * h) :
    κ * h ≤ inF - ∑ i, μ i * w i * next i := by
  have he : ∑ i, μ i * w i * next i ≤ ∑ i, μ i * w i * (next i + extra i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hextra i)) (mul_nonneg (hμ i) (hw i))
  have hr := record_nonneg μ w hμ hw hn hm
  linarith only [hchain, hgate, hr, he]

/-- Passing conditional one-step losses to expectations under the law of
earlier records. The future gate law can depend on the entire history. -/
theorem average_loss {ι : Type*} [Fintype ι] {κ : ℝ} (p h before after : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hstep : ∀ i, κ * h i ≤ before i - after i) :
    κ * (∑ i, p i * h i) ≤ (∑ i, p i * before i) - ∑ i, p i * after i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hstep i) (hp i)

/-! ### Overlapping gate supports -/

/-- The sites not yet visited after the first j gates. -/
def untouched {ι : Type*} [DecidableEq ι] (V : Finset ι) (A : ℕ → Finset ι) :
    ℕ → Finset ι
  | 0 => V
  | j + 1 => untouched V A j \ A j

theorem untouched_empty {ι : Type*} [DecidableEq ι]
    (V : Finset ι) (A : ℕ → Finset ι) (s : ℕ)
    (hcover : ∀ i ∈ V, ∃ j < s, i ∈ A j) :
    untouched V A s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have inv (k : ℕ) (hk : i ∈ untouched V A k) : i ∈ V ∧ ∀ j < k, i ∉ A j := by
    induction k with
    | zero => exact ⟨hk, by simp⟩
    | succ k ih =>
      rw [untouched, Finset.mem_sdiff] at hk
      refine ⟨(ih hk.1).1, ?_⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
      · exact hk.2
      · exact (ih hk.1).2 j hj'
  obtain ⟨hiV, hiA⟩ := inv s hi
  obtain ⟨j, hj, hj'⟩ := hcover i hiV
  exact hiA j hj hj'

/-- Contraction over one cover. `F j` is the expected deficit after j gates,
`H S` the initial conditional entropy S(S|Y), and `h j` the expected local
deficit before gate j. The two inequalities are the local loss and the
partial-trace / convexity estimate. The proof derives the chain rule on
newly visited sites and telescopes, allowing arbitrary overlap. -/
theorem cover {ι : Type*} [DecidableEq ι] {κ q : ℝ} (hκ : 0 ≤ κ)
    (V : Finset ι) (A : ℕ → Finset ι) (s : ℕ) (hcover : ∀ i ∈ V, ∃ j < s, i ∈ A j)
    (F h : ℕ → ℝ) (H : Finset ι → ℝ) (hH : H ∅ = 0)
    (hinit : F 0 = (V.card : ℝ) * log q - H V)
    (hloss : ∀ j < s, κ * h j ≤ F j - F (j + 1))
    (hconv : ∀ j < s,
      ((untouched V A j ∩ A j).card : ℝ) * log q -
        (H (untouched V A j) - H (untouched V A (j + 1))) ≤ h j) :
    F s ≤ (1 - κ) * F 0 := by
  let G (j : ℕ) := ((untouched V A j).card : ℝ) * log q - H (untouched V A j)
  have step (j : ℕ) (hj : j < s) : G j - G (j + 1) ≤ h j := by
    have hc : ((untouched V A (j + 1)).card : ℝ) + ((untouched V A j ∩ A j).card : ℝ) =
        ((untouched V A j).card : ℝ) := by
      rw [untouched, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
    unfold G
    rw [← hc]
    linarith only [hconv j hj]
  have inv (k : ℕ) (hk : k ≤ s) : F k - κ * G k ≤ (1 - κ) * F 0 := by
    induction k with
    | zero =>
      have h0 : G 0 = F 0 := hinit.symm
      rw [h0]
      exact le_of_eq (by ring)
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      have hd := (mul_le_mul_of_nonneg_left (step k hk) hκ).trans (hloss k hk)
      linarith only [hprev, hd]
  have hs : G s = 0 := by simp [G, untouched_empty V A s hcover, hH]
  simpa only [hs, mul_zero, sub_zero] using inv s le_rfl

/-- Iteration over complete covers, including an empty suffix. -/
theorem block_decay {κ : ℝ} (_hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (F : ℕ → ℝ) (r : ℕ)
    (h : ∀ i < r, F (i + 1) ≤ (1 - κ) * F i) :
    F r ≤ (1 - κ) ^ r * F 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    exact (h r r.lt_succ_self).trans (mul_le_mul_of_nonneg_left
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (sub_nonneg.mpr hκ'))

end NoisyRCS.Entropy
