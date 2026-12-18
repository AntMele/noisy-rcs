import NoisyRCS.Probability

/-!
# Appendix F — amplifying local distinguishability

All laws are finite. A site index represents a chosen output and its cone.
The joint laws of disjoint gate records are products. The visible record may
contain randomness unused by a local output, and a predictor may correlate
all its outputs.

* `pack` and `conflicts_le` select the disjoint sites given cone size bounds.
* `isotropic_coordinates` evaluates the squared signal given an isotropic
  second moment. `coordinate_moment` iterates a scalar recurrence and passes
  to measurement. `distinguish` proves the expected TV bound of Theorem F.1
  given the local moments and product marginal equations.
* `predict_full` proves the probabilistic step of Proposition F.2 including
  averaging over the independent prefix. It takes the hidden-layer variance
  bound and the averaged marginal equations as hypotheses.
* `arbitrary_tends_to_one`, `lattice_tends_to_one` and `idle_tends_to_one`
  give the corresponding strict logarithmic thresholds from scalar deficit
  bounds. `convergence_in_probability` converts any measured-distance bound
  of this kind to a tail bound given monotonicity under measurement.

Deriving the light cones and product laws from a circuit, proving the gate
covariance and basis average, and establishing the channel-specific moment
and variance estimates are outside this module.
-/

namespace NoisyRCS.Lower

open Finset Real Filter
open scoped Topology
noncomputable section

variable {X Y I S V : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype S] [Fintype V]

/-- Classical affinity (Bhattacharyya coefficient). -/
def affinity (P Q : Law X) : ℝ := ∑ x, √(P.mass x) * √(Q.mass x)

theorem tv_le_one (P Q : Law X) : tv P Q ≤ 1 := by
  have h : ∑ x, |P.mass x - Q.mass x| ≤ ∑ x, (P.mass x + Q.mass x) := by
    refine sum_le_sum fun x _ ↦ ?_
    have hp := P.nonneg x
    have hq := Q.nonneg x
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib, P.total, Q.total] at h
  unfold tv
  linarith

theorem affinity_nonneg (P Q : Law X) : 0 ≤ affinity P Q :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

/-- The pointwise minimum is at most the geometric mean. -/
theorem one_sub_tv_le_affinity (P Q : Law X) : 1 - tv P Q ≤ affinity P Q := by
  have h : ∑ x, (P.mass x + Q.mass x - |P.mass x - Q.mass x|) ≤
      ∑ x, 2 * (√(P.mass x) * √(Q.mass x)) := by
    refine sum_le_sum fun x _ ↦ ?_
    rcases le_total (Q.mass x) (P.mass x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [sq_sqrt (Q.nonneg x),
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg (Q.mass x))]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [sq_sqrt (P.nonneg x),
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (P.mass x))]
  rw [sum_sub_distrib, sum_add_distrib, P.total, Q.total, ← mul_sum] at h
  unfold tv affinity
  linarith

/-- Cauchy–Schwarz applied to sums and differences of square roots. -/
theorem tv_sq_add_affinity_sq (P Q : Law X) : tv P Q ^ 2 + affinity P Q ^ 2 ≤ 1 := by
  let f := fun x ↦ √(P.mass x)
  let g := fun x ↦ √(Q.mass x)
  have f2 (x) : f x ^ 2 = P.mass x := sq_sqrt (P.nonneg x)
  have g2 (x) : g x ^ 2 = Q.mass x := sq_sqrt (Q.nonneg x)
  have h₁ (x) : |f x - g x| * (f x + g x) = |P.mass x - Q.mass x| := by
    conv_lhs => rhs; rw [← abs_of_nonneg (show 0 ≤ f x + g x from
      add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    rw [← abs_mul, show (f x - g x) * (f x + g x) = f x ^ 2 - g x ^ 2 by ring, f2, g2]
  have h₂ (x) : |f x - g x| ^ 2 = P.mass x + Q.mass x - 2 * (f x * g x) := by
    rw [sq_abs, sub_sq, f2, g2]; ring
  have h₃ (x) : (f x + g x) ^ 2 = P.mass x + Q.mass x + 2 * (f x * g x) := by
    rw [add_sq, f2, g2]; ring
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x ↦ |f x - g x|) (fun x ↦ f x + g x)
  simp only [h₁, h₂, h₃, sum_sub_distrib, sum_add_distrib, ← mul_sum, P.total, Q.total] at h
  change ((∑ x, |P.mass x - Q.mass x|) / 2) ^ 2 + (∑ x, f x * g x) ^ 2 ≤ 1
  nlinarith

theorem affinity_le (P Q : Law X) : affinity P Q ≤ 1 - tv P Q ^ 2 / 2 := by
  nlinarith [tv_sq_add_affinity_sq P Q, sq_nonneg (1 - affinity P Q)]

variable [DecidableEq I]

/-- Joint law of independent observations. -/
def tensor (P : I → Law X) : Law (I → X) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := prod_nonneg fun i _ ↦ (P i).nonneg (x i)
  total := by rw [← Fintype.prod_sum (fun i ↦ (P i).mass)]; simp [Law.total]

theorem tensor_root (P : I → Law X) (x : I → X) :
    √((tensor P).mass x) = ∏ i, √((P i).mass (x i)) := by
  apply (sqrt_eq_iff_eq_sq ((tensor P).nonneg x) (prod_nonneg fun _ _ ↦ sqrt_nonneg _)).mpr
  rw [← prod_pow]
  exact prod_congr rfl fun i _ ↦ (sq_sqrt ((P i).nonneg (x i))).symm

theorem affinity_tensor (P Q : I → Law X) :
    affinity (tensor P) (tensor Q) = ∏ i, affinity (P i) (Q i) := by
  simp only [affinity, tensor_root, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x ↦ √((P i).mass x) * √((Q i).mass x))).symm

theorem avg_tensor (P : I → Law X) (f : I → X → ℝ) :
    avg (tensor P) (fun x ↦ ∏ i, f i (x i)) = ∏ i, avg (P i) (f i) := by
  unfold avg
  change ∑ x : I → X, (∏ i, (P i).mass (x i)) * ∏ i, f i (x i) = _
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x ↦ (P i).mass x * f i x)).symm

/-- The expected TV deficit on independent cones decreases exponentially with the
number of cones times the local expected squared TV. -/
theorem amplify (μ : I → Law S) (P Q : I → S → Law X) (d : ℝ)
    (h : ∀ i, d ≤ avg (μ i) (fun s ↦ tv (P i s) (Q i s) ^ 2)) :
    avg (tensor μ) (fun s ↦ 1 - tv (tensor fun i ↦ P i (s i)) (tensor fun i ↦ Q i (s i)))
      ≤ exp (-(Fintype.card I : ℝ) * d / 2) := by
  calc
    _ ≤ avg (tensor μ) (fun s ↦ ∏ i, affinity (P i (s i)) (Q i (s i))) := by
      apply avg_mono
      intro s
      rw [← affinity_tensor (fun i ↦ P i (s i)) (fun i ↦ Q i (s i))]
      exact one_sub_tv_le_affinity ..
    _ = ∏ i, avg (μ i) (fun s ↦ affinity (P i s) (Q i s)) :=
      avg_tensor μ (fun i s ↦ affinity (P i s) (Q i s))
    _ ≤ ∏ _i : I, exp (-d / 2) := by
      refine prod_le_prod (fun i _ ↦ avg_nonneg _ (fun s ↦ affinity_nonneg ..)) ?_
      intro i _
      have t := avg_mono (μ i) (fun s ↦ affinity_le (P i s) (Q i s))
      have h' := h i
      unfold avg at h' t ⊢
      simp only [mul_sub, mul_one, div_eq_mul_inv, ← mul_assoc, sum_sub_distrib, Law.total, ← sum_mul] at t
      linarith [add_one_le_exp (-d / 2)]
    _ = _ := by
      rw [prod_const, card_univ, ← exp_nat_mul]
      congr 1
      ring

/-- A deterministic map (for example, keeping only selected sites) cannot
increase TV. The two equations specify the marginal laws directly. -/
theorem tv_marginal [DecidableEq X] (π : Y → X) (P Q : Law Y) (p q : Law X)
    (hp : ∀ x, p.mass x = ∑ y, if π y = x then P.mass y else 0)
    (hq : ∀ x, q.mass x = ∑ y, if π y = x then Q.mass y else 0) :
    tv p q ≤ tv P Q := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    _ ≤ ∑ x, ∑ y, if π y = x then |P.mass y - Q.mass y| else 0 := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [hp, hq, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun y _ ↦ ?_
      by_cases e : π y = x <;> simp [e]
    _ = _ := by rw [sum_comm]; simp

/-- The expected TV deficit in Theorem F.1 once local moments and the
marginals on disjoint cones are given. The overlap parameter χ can depend
on the depth. The bound also allows unused, unobserved randomness outside I
via a separate independent variable. -/
theorem distinguish [DecidableEq X] (μ : I → Law S) (ν : Law V)
    (p q : I → S → Law X) (P Q : (I → S) → V → Law Y)
    (π : Y → I → X) (n m : ℕ) (χ h a : ℝ)
    (hχ : 0 < χ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (count : (n : ℝ) / χ ≤ Fintype.card I)
    (moment : ∀ i, h * a ^ m ≤ avg (μ i) (fun s ↦ tv (p i s) (q i s) ^ 2))
    (hp : ∀ s v x, (tensor fun i ↦ p i (s i)).mass x =
      ∑ y, if π y = x then (P s v).mass y else 0)
    (hq : ∀ s v x, (tensor fun i ↦ q i (s i)).mass x =
      ∑ y, if π y = x then (Q s v).mass y else 0) :
    avg (tensor μ) (fun s ↦ avg ν (fun v ↦ 1 - tv (P s v) (Q s v)))
      ≤ exp (-(n : ℝ) * h * a ^ m / (2 * χ)) := by
  refine le_trans ?_ ((amplify μ p q (h * a ^ m) moment).trans ?_)
  · apply avg_mono
    intro s
    apply le_trans _ (avg_const ν _).le
    exact avg_mono ν fun v ↦ sub_le_sub_left
      (tv_marginal π _ _ _ _ (hp s v) (hq s v)) _
  · apply exp_le_exp.mpr
    have hc := (div_le_iff₀ hχ).mp count
    rw [le_div_iff₀ (by positivity : 0 < 2 * χ)]
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hh (pow_nonneg ha m))]

/-- At logarithmic depth the exponent n / B^m diverges for c < 1 / log B.
The arbitrary-connectivity applications use B = 4/a or B = 20/(1-γ)². -/
theorem power_growth {B c : ℝ} (hB : 1 < B) (hc : c < 1 / log B)
    (m : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / B ^ m n) atTop atTop := by
  have hlog := log_pos hB
  have hpos : 0 < 1 - c * log B := sub_pos.mpr ((lt_div_iff₀ hlog).mp hc)
  have hl : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ exp ((1 - c * log B) * log (n : ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (hl.const_mul_atTop hpos)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hm, eventually_gt_atTop 0] with n hn hn'
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  calc
    _ ≤ exp (log (n : ℝ) - (m n : ℝ) * log B) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hn hlog.le]
    _ = _ := by rw [exp_sub, exp_nat_mul, exp_log hnpos, exp_log (by linarith : 0 < B)]

/-- The probability of errors at most 1 − ε is bounded by the mean deficit divided by ε. -/
theorem deficit_tail (μ : Law S) (err : S → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h1 : ∀ s, err s ≤ 1) :
    avg μ (fun s ↦ if err s ≤ 1 - ε then 1 else 0) ≤ avg μ (fun s ↦ 1 - err s) / ε := by
  rw [le_div_iff₀ hε, avg, sum_mul]
  unfold avg
  apply sum_le_sum
  intro s _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg s)
  split <;> linarith [h1 s]

theorem deficit_tends_to_zero {B c C : ℝ} (hB : 1 < B) (hc : c < 1 / log B)
    (hC : 0 < C) (m : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n)
    (u : ℕ → ℝ) (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ exp (-(C * (n / B ^ m n)))) :
    Tendsto u atTop (𝓝 0) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    ((power_growth hB hc m hm).const_mul_atTop hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hu.mono fun _ h ↦ h.1) (hu.mono fun _ h ↦ h.2)

section Moments

/-! ## Local probability vectors -/

theorem abs_le_tv (P Q : Law X) (x : X) : |P.mass x - Q.mass x| ≤ tv P Q := by
  classical
  have htotal : (∑ y, (P.mass y - Q.mass y)) = 0 := by
    rw [sum_sub_distrib, P.total, Q.total, sub_self]
  rw [← add_sum_erase univ _ (mem_univ x)] at htotal
  have hsum : ∑ y ∈ univ.erase x, (P.mass y - Q.mass y) = -(P.mass x - Q.mass x) :=
    eq_neg_of_add_eq_zero_right htotal
  have h := abs_sum_le_sum_abs (fun y ↦ P.mass y - Q.mass y) (univ.erase x)
  rw [hsum, abs_neg] at h
  rw [tv, ← add_sum_erase univ _ (mem_univ x)]
  linarith

theorem sq_mass_bound (P Q : Law X) :
    (∑ x, (P.mass x - Q.mass x)^2) ≤ 2 * tv P Q ^ 2 := by
  calc
    _ ≤ ∑ x, tv P Q * |P.mass x - Q.mass x| := by
      refine sum_le_sum fun x _ ↦ ?_
      simpa only [← sq, sq_abs] using
        mul_le_mul_of_nonneg_right (abs_le_tv P Q x) (abs_nonneg (P.mass x - Q.mass x))
    _ = _ := by rw [← mul_sum, tv]; ring

private theorem avg_mul_const (P : Law X) (f : X → ℝ) (a : ℝ) :
    avg P (fun x ↦ f x * a) = avg P f * a := by
  simp only [avg, ← mul_assoc, sum_mul]

private theorem avg_const_mul (P : Law X) (a : ℝ) (f : X → ℝ) :
    avg P (fun x ↦ a * f x) = a * avg P f := by
  simp only [avg, mul_sum, mul_left_comm a]

private theorem avg_sum (P : Law X) (g : X → Y → ℝ) :
    avg P (fun x ↦ ∑ y, g x y) = ∑ y, avg P (fun x ↦ g x y) := by
  simp only [avg, mul_sum]
  exact sum_comm

private theorem avg_sub (P : Law X) (f g : X → ℝ) :
    avg P (fun x ↦ f x - g x) = avg P f - avg P g := by
  simp only [avg, mul_sub, sum_sub_distrib]

end Moments

section Local

/-! ## Local second moments -/

/-- The isotropic covariance calculation for one gate. The labels can refer
to a subsystem of the gate. B can include a measurement projection in the
final layer. The entries of z are differences, so the affine shift cancels. -/
theorem isotropic_coordinates [DecidableEq X] (μ : Law S)
    (z : S → X → ℝ) (B : Y → X → ℝ) (v : ℝ)
    (cov : ∀ j k, avg μ (fun s ↦ z s j * z s k) = if j = k then v else 0) :
    avg μ (fun s ↦ ∑ i, (∑ j, B i j * z s j)^2) = (∑ i, ∑ j, B i j ^ 2) * v := by
  have pair (i j k) : avg μ (fun s ↦ B i j * z s j * (B i k * z s k)) =
      B i j * B i k * (if j = k then v else 0) := by
    rw [← cov j k, ← avg_const_mul]
    exact avg_congr _ fun _ ↦ by ring
  simp only [sq, sum_mul, mul_sum, avg_sum, pair]
  simp [mul_ite]

/-- From the average squared projection ratio to a single common basis. -/
theorem common_basis (μ : Law S) (ratio : S → ℝ) (q : ℝ)
    (h : 1 / (q + 1) ≤ avg μ ratio) : ∃ s, 1 / (q + 1) ≤ ratio s := by
  have hn : (univ : Finset S).Nonempty := by
    by_contra ht
    have := μ.total
    rw [not_nonempty_iff_eq_empty.mp ht, sum_empty] at this
    norm_num at this
  obtain ⟨s, _, hmax⟩ := exists_max_image univ ratio hn
  exact ⟨s, h.trans (avg_le μ (fun x ↦ hmax x (mem_univ x)))⟩

/-- Iterate a lower bound for expected squared coordinate length E. The
last inequality encodes the diagonal measurement in the chosen basis. -/
theorem coordinate_moment (μ : Law S) (P Q : S → Law X) (m : ℕ)
    (E : ℕ → ℝ) (a h q : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hq : 0 < q)
    (init : E 0 = 2 * q)
    (step : ∀ k < m, a * E k ≤ E (k + 1))
    (meas : h * E m ≤ q * avg μ (fun s ↦ ∑ x, ((P s).mass x - (Q s).mass x)^2)) :
    h * a ^ m ≤ avg μ (fun s ↦ tv (P s) (Q s) ^ 2) := by
  have recur (k : ℕ) (hk : k ≤ m) : a^k * (2 * q) ≤ E k := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) ha).trans (step k hk)
  have hsum := avg_mono μ (fun s ↦ sq_mass_bound (P s) (Q s))
  rw [avg_const_mul] at hsum
  have hl := (mul_le_mul_of_nonneg_left (recur m le_rfl) hh).trans
    (meas.trans (mul_le_mul_of_nonneg_left hsum hq.le))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * q)
  linarith only [hl]

end Local

section Prediction

/-! ## Hidden gates and an arbitrary correlated predictor -/

private theorem avg_center (P : Law X) (f : X → ℝ) (a : ℝ) :
    avg P (fun x ↦ (a - f x)^2) = a^2 - 2 * a * avg P f + avg P (fun x ↦ f x ^ 2) := by
  simp only [sub_sq, avg_add, avg_sub, avg_const_mul, avg_const]

theorem resample_identity (P : Law X) (f : X → ℝ) :
    avg P (fun x ↦ avg P (fun y ↦ (f x - f y)^2)) =
      2 * avg P (fun y ↦ (avg P f - f y)^2) := by
  simp only [avg_center, avg_add, avg_sub, avg_mul_const P (fun x ↦ 2 * f x),
    avg_const_mul, avg_const]
  ring

/-- Sum of variances of the coordinates of a random probability vector. -/
def variance (ν : Law V) (P : V → Law X) : ℝ :=
  ∑ x, avg ν fun v ↦ (avg ν (fun w ↦ (P w).mass x) - (P v).mass x)^2

theorem resampled_affinity (ν : Law V) (P : V → Law X) :
    avg ν (fun v ↦ avg ν fun w ↦ affinity (P v) (P w)) ≤ 1 - variance ν P / 2 := by
  let f := fun (v w : V) x ↦ ((P v).mass x - (P w).mass x) ^ 2
  have h : avg ν (fun v ↦ avg ν (fun w ↦ ∑ x, f v w x)) = 2 * variance ν P := by
    simp only [avg_sum]
    rw [variance, mul_sum]
    exact sum_congr rfl fun x _ ↦ resample_identity ν (fun v ↦ (P v).mass x)
  calc
    _ ≤ avg ν (fun v ↦ avg ν (fun w ↦ 1 - (1/4) * ∑ x, f v w x)) := by
      refine avg_mono _ fun v ↦ avg_mono _ fun w ↦ ?_
      unfold f
      linarith only [affinity_le (P v) (P w), sq_mass_bound (P v) (P w)]
    _ = _ := by
      simp only [avg_sub, avg_const, avg_const_mul]
      rw [h]; ring

/-- A predictor that cannot see the hidden draw has expected overlap at most
the square root of the mean affinity of two independent hidden draws. Q is
an unrestricted joint distribution, even when X is a product alphabet. -/
theorem hidden_overlap (ν : Law V) (P : V → Law X) (Q : Law X) :
    (avg ν fun v ↦ 1 - tv (P v) Q)^2 ≤ avg ν (fun v ↦ avg ν fun w ↦ affinity (P v) (P w)) := by
  let f := fun x ↦ avg ν fun v ↦ √((P v).mass x)
  have h₀ : 0 ≤ avg ν (fun v ↦ 1 - tv (P v) Q) :=
    avg_nonneg _ fun v ↦ sub_nonneg.mpr (tv_le_one _ _)
  have h₁ : avg ν (fun v ↦ 1 - tv (P v) Q) ≤ ∑ x, f x * √(Q.mass x) := by
    refine le_trans (avg_mono ν (fun v ↦ one_sub_tv_le_affinity (P v) Q)) ?_
    simp only [affinity, avg_sum, avg_mul_const, f, le_refl]
  have h₂ : avg ν (fun v ↦ avg ν fun w ↦ affinity (P v) (P w)) = ∑ x, f x ^ 2 := by
    simp only [affinity, avg_sum, avg_const_mul, avg_mul_const, f, sq]
  rw [h₂]
  have cs := sum_mul_sq_le_sq_mul_sq univ f (fun x ↦ √(Q.mass x))
  simp only [sq_sqrt (Q.nonneg _), Q.total, mul_one] at cs
  exact (pow_le_pow_left₀ h₀ h₁ 2).trans cs

/-- Proposition F.2's probabilistic step. The visible record s and the hidden
record v each factor across disjoint cones. The local laws p may depend on both.
The predictor Q can use the entire visible record and correlate all its outputs.
The moment bound concerns variance in the hidden layer, averaged over the suffix. -/
theorem predict (μ : I → Law S) (ν : I → Law V) (p : I → S → V → Law X)
    (Q : (I → S) → Law (I → X)) (d : ℝ)
    (h : ∀ i, d ≤ avg (μ i) (fun s ↦ variance (ν i) (p i s))) :
    avg (tensor μ) (fun s ↦ avg (tensor ν) (fun v ↦
      1 - tv (tensor fun i ↦ p i (s i) (v i)) (Q s))) ≤
        exp (-(Fintype.card I : ℝ) * d / 4) := by
  let A (i : I) (s : S) (v w : V) := affinity (p i s v) (p i s w)
  let B (i : I) (s : S) := avg (ν i) (fun v ↦ avg (ν i) (A i s v))
  let deficit (s : I → S) := avg (tensor ν) (fun v ↦
      1 - tv (tensor fun i ↦ p i (s i) (v i)) (Q s))
  have hs (s : I → S) : deficit s ^ 2 ≤ ∏ i, B i (s i) := by
    refine le_trans (hidden_overlap (tensor ν)
      (fun v ↦ tensor fun i ↦ p i (s i) (v i)) (Q s)) ?_
    apply le_of_eq
    simp only [affinity_tensor]
    calc
      _ = avg (tensor ν) (fun v ↦ ∏ i, avg (ν i) (A i (s i) (v i))) :=
        avg_congr _ fun v ↦ avg_tensor ν (fun i ↦ A i (s i) (v i))
      _ = _ := avg_tensor ν (fun i v ↦ avg (ν i) (A i (s i) v))
  have hB (i : I) : avg (μ i) (B i) ≤ exp (-d / 2) := by
    calc
      _ ≤ avg (μ i) (fun s ↦ 1 - (1/2) * variance (ν i) (p i s)) := by
        apply avg_mono
        intro s
        convert resampled_affinity (ν i) (p i s) using 1
        ring
      _ ≤ _ := by
        rw [avg_sub, avg_const, avg_const_mul]
        linarith only [h i, add_one_le_exp (-d / 2)]
  have hsquare : (avg (tensor μ) deficit)^2 ≤ exp (-(Fintype.card I : ℝ) * d / 4) ^ 2 := by
    calc
      _ ≤ avg (tensor μ) (fun s ↦ deficit s ^ 2) := avg_sq _ _
      _ ≤ avg (tensor μ) (fun s ↦ ∏ i, B i (s i)) := avg_mono _ hs
      _ = ∏ i, avg (μ i) (B i) := avg_tensor μ B
      _ ≤ ∏ _i : I, exp (-d / 2) := by
        exact prod_le_prod (fun i _ ↦ avg_nonneg _ fun _ ↦ avg_nonneg _ fun _ ↦
          avg_nonneg _ fun _ ↦ affinity_nonneg _ _) (fun i _ ↦ hB i)
      _ = _ := by
        rw [prod_const, card_univ, ← exp_nat_mul, ← exp_nat_mul]
        congr 1
        push_cast
        ring
  change avg (tensor μ) deficit ≤ _
  exact le_of_sq_le_sq hsquare (exp_pos _).le

/-- Averaging over a prefix of gates. -/
def mixture (ρ : Law S) (P : S → Law Y) : Law Y where
  mass y := avg ρ fun t ↦ (P t).mass y
  nonneg y := avg_nonneg _ fun t ↦ (P t).nonneg y
  total := by rw [← avg_sum ρ (fun t ↦ (P t).mass)]; simp [Law.total]

theorem tv_mixture (ρ : Law S) (P : S → Law Y) (Q : Law Y) :
    tv (mixture ρ P) Q ≤ avg ρ (fun t ↦ tv (P t) Q) := by
  have h (y : Y) : |(mixture ρ P).mass y - Q.mass y| ≤
      avg ρ (fun t ↦ |(P t).mass y - Q.mass y|) := by
    change |avg ρ (fun t ↦ (P t).mass y) - Q.mass y| ≤ _
    rw [← avg_const ρ (Q.mass y), ← avg_sub, avg_const]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun t _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (ρ.nonneg t)]
  simp only [tv, div_eq_mul_inv, avg_mul_const, avg_sum]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun y _ ↦ h y) (by norm_num)

/-- Prediction on the full output distribution, with an independent prefix of
gates t. Only the marginal averaged over t must factor. The supplied Q can be
the marginal of any suffix-dependent prediction R. This is the finite-law form
of the prediction estimate, with d the mean local variance lower bound. -/
theorem predict_full {T : Type*} [Fintype T] [DecidableEq X]
    (μ : I → Law S) (ν : I → Law V) (ρ : Law T)
    (p : I → S → V → Law X) (P : (I → S) → (I → V) → T → Law Y)
    (Q : (I → S) → Law (I → X)) (R : (I → S) → Law Y) (π : Y → I → X)
    (d χ : ℝ) (n : ℕ) (hχ : 0 < χ) (hd : 0 ≤ d)
    (count : (n : ℝ) / χ ≤ Fintype.card I)
    (h : ∀ i, d ≤ avg (μ i) (fun s ↦ variance (ν i) (p i s)))
    (hp : ∀ s v x, (tensor fun i ↦ p i (s i) (v i)).mass x =
      ∑ y, if π y = x then (mixture ρ (P s v)).mass y else 0)
    (hq : ∀ s x, (Q s).mass x = ∑ y, if π y = x then (R s).mass y else 0) :
    avg (tensor μ) (fun s ↦ avg (tensor ν) (fun v ↦
      avg ρ (fun t ↦ 1 - tv (P s v t) (R s)))) ≤ exp (-(n : ℝ) * d / (4 * χ)) := by
  refine le_trans ?_ ((predict μ ν p Q d h).trans ?_)
  · refine avg_mono _ fun s ↦ avg_mono _ fun v ↦ ?_
    rw [avg_sub, avg_const]
    exact sub_le_sub_left ((tv_marginal π _ _ _ _ (hp s v) (hq s)).trans
      (tv_mixture ρ (P s v) (R s))) _
  · apply exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity : 0 < 4 * χ)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hχ).mp count) hd]

end Prediction

section Packing
omit [Fintype X] [Fintype I]

variable [DecidableEq X]

/-- Candidates sharing an input wire with site i. -/
def conflicts (A : Finset I) (cone : I → Finset X) (i : I) : Finset I :=
  (cone i).biUnion fun x ↦ A.filter fun j ↦ x ∈ cone j

/-- A gate layer can double each cone in both directions. Given these two
size estimates, the number of conflicting candidates is at most 4^m. -/
theorem conflicts_le (A : Finset I) (cone : I → Finset X) (m : ℕ)
    (back : ∀ i ∈ A, (cone i).card ≤ 2 ^ m)
    (forward : ∀ x, (A.filter fun j ↦ x ∈ cone j).card ≤ 2 ^ m)
    (i : I) (hi : i ∈ A) : (conflicts A cone i).card ≤ 4 ^ m := by
  calc
    _ ≤ (cone i).card * 2 ^ m :=
      card_biUnion_le_card_mul _ _ _ (fun x _ ↦ forward x)
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (back i hi)
    _ = _ := by rw [← mul_pow]; norm_num

/-- A maximal disjoint family covers all candidates by its conflict sets.
The candidate set can be restricted to outputs touched in a particular layer. -/
theorem pack (A : Finset I) (cone : I → Finset X) (χ : ℕ)
    (hne : ∀ i ∈ A, (cone i).Nonempty)
    (hχ : ∀ i ∈ A, (conflicts A cone i).card ≤ χ) :
    ∃ U ⊆ A, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (cone i) (cone j)) ∧
      A.card ≤ U.card * χ := by
  classical
  let ok (U : Finset I) := ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (cone i) (cone j)
  let family := A.powerset.filter ok
  have h0 : ∅ ∈ family := by simp [family, ok]
  obtain ⟨U, hU, hmax⟩ := exists_max_image family card ⟨∅, h0⟩
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp hsub
  refine ⟨U, sub, hdis, ?_⟩
  have cover : A ⊆ U.biUnion (conflicts A cone) := by
    intro i hi
    by_contra hn
    have sep (j : I) (hj : j ∈ U) : Disjoint (cone j) (cone i) := by
      refine disjoint_left.mpr fun x hx hxi ↦ hn ?_
      exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hi, hxi⟩⟩⟩
    have hout : i ∉ U := by
      intro hin
      obtain ⟨x, hx⟩ := hne i hi
      exact disjoint_left.mp (sep i hin) hx hx
    have hadd : insert i U ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hi, sub⟩), ?_⟩
      intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
      · exact (hjk rfl).elim
      · exact (sep k hk').symm
      · exact sep j hj'
      · exact hdis j hj' k hk' hjk
    have hcard := hmax _ hadd
    rw [card_insert_of_notMem hout] at hcard
    exact Nat.not_succ_le_self U.card hcard
  exact (card_le_card cover).trans
    (card_biUnion_le_card_mul _ _ _ (fun i hi ↦ hχ i (sub hi)))

end Packing

section Limits

/-- With overlap at most 4^(m+b), the deficit is negligible when the
coefficient of log n is strictly smaller than 1 / log (4/a). A fixed
number b of extra layers costs only a constant factor. -/
theorem arbitrary_tends_to_one {a h c : ℝ} (ha : 0 < a) (ha' : a < 4)
    (hh : 0 < h) (hc : c < 1 / log (4/a))
    (b : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n)
    (err : ℕ → ℝ) (hu : ∀ᶠ n in atTop, err n ≤ 1 ∧
      1 - err n ≤ exp (-(n : ℝ) * h * a ^ (m n + b) / 4 ^ (m n + b))) :
    Tendsto err atTop (𝓝 1) := by
  have hB : 1 < 4 / a := (one_lt_div ha).mpr ha'
  have ht : Tendsto (fun n ↦ 1 - err n) atTop (𝓝 0) := by
    refine deficit_tends_to_zero hB hc (by positivity : 0 < h * (a / 4) ^ b) m hm _ ?_
    filter_upwards [hu] with n hn
    refine ⟨sub_nonneg.mpr hn.1, hn.2.trans_eq ?_⟩
    congr 1
    rw [div_pow, div_pow, div_div_eq_mul_div, pow_add, pow_add]
    ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

/-- Apply the exact idle-layer exponent for amplitude damping (0 < γ < 1).
Here err n is the expected prediction error, not the error for one draw. -/
theorem idle_tends_to_one {γ c : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hc : c < 1 / log (20 / (1 - γ)^2))
    (b : ℕ) (hb : 0 < b) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n)
    (err : ℕ → ℝ) (hu : ∀ᶠ n in atTop, err n ≤ 1 ∧
      1 - err n ≤ exp (-(n : ℝ) * γ^2 * ((1 - γ)^2 / 5) ^ (m n + b) /
        (24 * b * 4 ^ (m n + b)))) :
    Tendsto err atTop (𝓝 1) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ'
  have ha : 0 < (1 - γ)^2 / 5 := by positivity
  have ha' : (1 - γ)^2 / 5 < 4 := by nlinarith
  have hc' : c < 1 / log (4 / ((1 - γ)^2 / 5)) := by
    rw [div_div_eq_mul_div]
    norm_num
    simpa only [one_div] using hc
  refine arbitrary_tends_to_one ha ha' (by positivity : 0 < γ^2 / (24 * b)) hc' b m hm err ?_
  filter_upwards [hu] with n hn
  refine ⟨hn.1, hn.2.trans_eq ?_⟩
  congr 1
  ring

/-- A measurement lower bound d ≤ D converts convergence of the expected
measured distance to a tail estimate for D, with varying finite gate spaces. -/
theorem convergence_in_probability {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (μ : ∀ n, Law (Ω n)) (d D : ∀ n, Ω n → ℝ)
    (h : ∀ n x, d n x ≤ D n x) (h1 : ∀ n x, D n x ≤ 1)
    (ht : Tendsto (fun n ↦ avg (μ n) (d n)) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ avg (μ n) (fun x ↦ if D n x ≤ 1 - ε then 1 else 0)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n ↦ (1 - avg (μ n) (d n)) / ε) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
  · intro n
    exact avg_nonneg _ (fun x ↦ by split <;> norm_num)
  · intro n
    apply (deficit_tail (μ n) (D n) ε hε (h1 n)).trans
    rw [avg_sub, avg_const]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (avg_mono _ (h n)) _) hε.le

/-- For nearest-neighbour circuits the additional factor (4m+1)^D does
not change the strict logarithmic threshold, at fixed dimension D. -/
theorem lattice_growth {B c : ℝ} (hB : 1 < B) (hc₀ : 0 < c) (hc : c < 1 / log B)
    (D : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (B ^ m n * (4 * (m n : ℝ) + 1)^D)) atTop atTop := by
  have hg : 0 < 1 - c * log B := sub_pos.mpr ((lt_div_iff₀ (log_pos hB)).mp hc)
  let δ := (1 - c * log B) / (4 * (D : ℝ) * c + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (4 * D * c + 1) = 1 - c * log B :=
    div_mul_cancel₀ _ (by positivity)
  have hpos : 0 < 1 - c * log B - 4 * D * δ * c := by linarith only [hδ, he]
  have hl : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ exp (D * (log δ + 1 - δ)) *
      exp ((1 - c * log B - 4 * D * δ * c) * log (n : ℝ))) atTop atTop :=
    (tendsto_exp_atTop.comp (hl.const_mul_atTop hpos)).const_mul_atTop (exp_pos _)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hm, eventually_gt_atTop 0] with n hn hn'
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hsize : 0 < 4 * (m n : ℝ) + 1 := by positivity
  have hpoly := log_le_sub_one_of_pos (mul_pos hδ hsize)
  rw [log_mul hδ.ne' hsize.ne'] at hpoly
  rw [← exp_add]
  calc
    _ ≤ exp (log (n : ℝ) - ((m n : ℝ) * log B + D * log (4 * (m n : ℝ) + 1))) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg (α := ℝ) D),
        mul_le_mul_of_nonneg_right hn (log_pos hB).le,
        mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 4 * D * δ)]
    _ = _ := by
      rw [exp_sub, exp_add, exp_nat_mul, exp_nat_mul, exp_log hnpos, exp_log (by linarith : 0 < B),
        exp_log hsize]

/-- The expected measured distance tends to one on a lattice given the
Appendix F overlap estimate, using the lattice-specific threshold. -/
theorem lattice_tends_to_one {a h c : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hh : 0 < h) (hc₀ : 0 < c) (hc : c < 1 / log (1/a))
    (D : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c * log n)
    (err : ℕ → ℝ) (hu : ∀ᶠ n in atTop, err n ≤ 1 ∧
      1 - err n ≤ exp (-(n : ℝ) * h * a ^ m n / (4 * (m n : ℝ) + 1)^D)) :
    Tendsto err atTop (𝓝 1) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    ((lattice_growth ((one_lt_div ha).mpr ha') hc₀ hc D m hm).const_mul_atTop hh)
  have hlim : Tendsto (fun n ↦ 1 - err n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact hu.mono fun _ h ↦ sub_nonneg.mpr h.1
    filter_upwards [hu] with n hn
    refine hn.2.trans_eq ?_
    change exp _ = exp (-(h * ((n : ℝ) / ((1/a)^m n * (4 * (m n : ℝ) + 1)^D))))
    congr 1
    rw [one_div, inv_pow, ← div_div, div_inv_eq_mul]
    ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

end Limits

end
end NoisyRCS.Lower
