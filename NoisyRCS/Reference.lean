import NoisyRCS.States

/-!
# Appendix D · Replacement channels and arbitrary reference systems

All systems have finite dimension. Channels are complex-linear matrix maps
that preserve trace and are positive on every amplification. The operational
distance is the supremum of the binary-test trace distance over joint states,
with arbitrary finite reference dimension. `induced_eq` proves that this is
half the Hermitian induced quantity on the signed convex hull of states.
The identification with the paper's complex induced trace norm, including
the reference dimension cutoff, is external. No cutoff is needed below.

`replacement_dist` proves the exact distance between replacements.
`window_mean` reduces the suffix estimate to a fixed replacement on the
chosen window. `uniform_tail` converts any bound on the mean restart error
to a single good event for every reference and every preceding channel.
Only the final section uses finite probability laws.

The two uses of a fixed replacement estimate are distinct. One controls the
output for a potentially entangled input. The other controls the product of
the restart output with the same reference marginal. Both are evaluations of
the same channel pair, so the input and restart state can depend on the gates.
-/

namespace NoisyRCS.Reference
open scoped ComplexOrder
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d r : ℕ}

/-- Store the system index first and the reference index second. -/
def join (i : Fin d) (j : Fin r) : Fin (d*r) := finProdFinEquiv (i, j)

/-- System matrix for fixed reference row and column. -/
def block (Z : Mat (d*r)) (i j : Fin r) : Mat d :=
  Z.submatrix (fun a => join a i) (fun b => join b j)

theorem block_ext {X Y : Mat (d*r)} (h : ∀ i j : Fin r, block X i j = block Y i j) :
    X = Y := by
  apply Matrix.ext
  intro i j
  obtain ⟨⟨a,u⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := r)).surjective i
  obtain ⟨⟨b,v⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := r)).surjective j
  exact congrArg (fun M => M a b) (h u v)

/-- Partial trace over the system. -/
def ptr (Z : Mat (d*r)) : Mat r :=
  Matrix.of fun i j => (block Z i j).trace

theorem ptr_trace (Z : Mat (d*r)) : (ptr (d := d) Z).trace = Z.trace := by
  change (∑ i : Fin r, ∑ a : Fin d, Z (join a i) (join a i)) =
    ∑ k : Fin (d*r), Z k k
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun a : Fin d × Fin r =>
    Z (finProdFinEquiv a) (finProdFinEquiv a))).symm.trans
    (Equiv.sum_comp finProdFinEquiv (fun k => Z k k))

theorem ptr_psd {Z : Mat (d*r)} (h : Z.PosSemidef) : (ptr (d := d) Z).PosSemidef := by
  let f := fun a : Fin d => Z.submatrix (join (r := r) a) (join a)
  have he : ptr (d := d) Z = ∑ a, f a := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  suffices ∀ s : Finset (Fin d), (∑ a ∈ s, f a).PosSemidef from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.submatrix _).add ih

def marginal (ρ : State (d*r)) : State r :=
  ⟨ptr ρ.mat, ptr_psd ρ.positive, (ptr_trace ρ.mat).trans ρ.normalized⟩

private theorem state_ext {ρ σ : State d} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; congr

/-- Tensor product as a matrix with flattened indices. -/
def tensor (A : Mat d) (B : Mat r) : Mat (d*r) :=
  (Matrix.kronecker A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem tensor_block (A : Mat d) (B : Mat r) (i j : Fin r) :
    block (tensor A B) i j = B i j • A := by
  ext a b
  simp [block, tensor, join, Matrix.kronecker, mul_comm]

theorem tensor_ptr (A : Mat d) (B : Mat r) :
    ptr (d := d) (tensor A B) = A.trace • B := by
  ext i j
  simp [ptr, tensor_block, Matrix.trace_smul, mul_comm]

theorem tensor_psd {A : Mat d} {B : Mat r} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (tensor A B).PosSemidef := by
  obtain ⟨X,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ha
  obtain ⟨Y,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hb
  apply Matrix.PosSemidef.submatrix
  apply Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr
  refine ⟨Matrix.kronecker X Y, ?_⟩
  unfold Matrix.kronecker
  rw [Matrix.mul_kronecker_mul]
  congr 1
  ext ⟨a,b⟩ ⟨i,j⟩
  simp

def product (σ : State d) (τ : State r) : State (d*r) where
  mat := tensor σ.mat τ.mat
  positive := tensor_psd σ.positive τ.positive
  normalized := by
    rw [← ptr_trace, tensor_ptr, σ.normalized, one_smul, τ.normalized]

theorem marginal_product (σ : State d) (τ : State r) :
    marginal (d := d) (product σ τ) = τ := by
  apply state_ext
  change ptr (d := d) (tensor σ.mat τ.mat) = τ.mat
  rw [tensor_ptr, σ.normalized, one_smul]

/-- Amplification by the identity on the reference. -/
def amplify (Φ : Mat d →ₗ[ℂ] Mat d) (r : ℕ) (Z : Mat (d*r)) : Mat (d*r) :=
  Matrix.of fun i j =>
    let a : Fin d × Fin r := finProdFinEquiv.symm i
    let b : Fin d × Fin r := finProdFinEquiv.symm j
    Φ (block Z a.2 b.2) a.1 b.1

theorem amplify_block (Φ : Mat d →ₗ[ℂ] Mat d) (Z : Mat (d*r)) (i j : Fin r) :
    block (amplify Φ r Z) i j = Φ (block Z i j) := by
  ext a b
  simp only [block, amplify, join, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]

theorem amplify_tensor (Φ : Mat d →ₗ[ℂ] Mat d) (A : Mat d) (B : Mat r) :
    amplify Φ r (tensor A B) = tensor (Φ A) B := by
  apply block_ext
  intro i j
  rw [amplify_block, tensor_block, tensor_block, map_smul]

theorem amplify_comp (Φ Ψ : Mat d →ₗ[ℂ] Mat d) (Z : Mat (d*r)) :
    amplify (Φ.comp Ψ) r Z = amplify Φ r (amplify Ψ r Z) := by
  apply block_ext
  intro i j
  rw [amplify_block, amplify_block, amplify_block]
  rfl

/-- A channel acts on the system alone. Its action on each reference is
determined entry by entry by one complex-linear map. -/
structure Channel (d : ℕ) where
  map : Mat d →ₗ[ℂ] Mat d
  tp : ∀ Z, (map Z).trace = Z.trace
  cp : ∀ (r : ℕ) (Z : Mat (d*r)), Z.PosSemidef → (amplify map r Z).PosSemidef

theorem Channel.positive (Φ : Channel d) {A : Mat d} (ha : A.PosSemidef) :
    (Φ.map A).PosSemidef := by
  have hh := Φ.cp 1 _ (tensor_psd ha (Matrix.PosSemidef.one (n := Fin 1)))
  have hb : (block (amplify Φ.map 1 (tensor A 1)) (0 : Fin 1) 0).PosSemidef :=
    hh.submatrix _
  rwa [amplify_block, tensor_block, Matrix.one_apply_eq, one_smul] at hb

theorem Channel.unchanged (Φ : Channel d) (Z : Mat (d*r)) :
    ptr (d := d) (amplify Φ.map r Z) = ptr (d := d) Z := by
  ext i j
  simp [ptr, amplify_block, Φ.tp]

def Channel.run (Φ : Channel d) (σ : State d) : State d :=
  ⟨Φ.map σ.mat, Φ.positive σ.positive, (Φ.tp _).trans σ.normalized⟩

def Channel.applyRef (Φ : Channel d) (ρ : State (d*r)) : State (d*r) where
  mat := amplify Φ.map r ρ.mat
  positive := Φ.cp r _ ρ.positive
  normalized := by
    rw [← ptr_trace, Φ.unchanged, ptr_trace, ρ.normalized]

theorem marginal_applyRef (Φ : Channel d) (ρ : State (d*r)) :
    marginal (d := d) (Φ.applyRef ρ) = marginal (d := d) ρ :=
  state_ext (Φ.unchanged ρ.mat)

theorem applyRef_product (Φ : Channel d) (σ : State d) (τ : State r) :
    Φ.applyRef (product σ τ) = product (Φ.run σ) τ :=
  state_ext (amplify_tensor Φ.map σ.mat τ.mat)

def Channel.comp (Φ Ψ : Channel d) : Channel d where
  map := Φ.map.comp Ψ.map
  tp Z := (Φ.tp _).trans (Ψ.tp Z)
  cp r Z h := by rw [amplify_comp]; exact Φ.cp r _ (Ψ.cp r _ h)

theorem applyRef_comp (Φ Ψ : Channel d) (ρ : State (d*r)) :
    (Φ.comp Ψ).applyRef ρ = Φ.applyRef (Ψ.applyRef ρ) :=
  state_ext (amplify_comp Φ.map Ψ.map ρ.mat)

def prepare (ω : State d) : Mat d →ₗ[ℂ] Mat d where
  toFun Z := Z.trace • ω.mat
  map_add' X Y := by rw [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, mul_smul]

theorem amplify_prepare (ω : State d) (Z : Mat (d*r)) :
    amplify (prepare ω) r Z = tensor ω.mat (ptr (d := d) Z) := by
  apply block_ext
  intro i j
  rw [amplify_block, tensor_block]
  rfl

/-- The linear map X ↦ tr(X)ω is completely positive and trace preserving. -/
def replace (ω : State d) : Channel d where
  map := prepare ω
  tp Z := by change (Z.trace • ω.mat).trace = _; simp [Matrix.trace_smul, ω.normalized]
  cp r Z h := by rw [amplify_prepare]; exact tensor_psd ω.positive (ptr_psd h)

theorem replace_ref (ω : State d) (ρ : State (d*r)) :
    (replace ω).applyRef ρ = product ω (marginal (d := d) ρ) :=
  state_ext (amplify_prepare ω ρ.mat)

theorem replace_precomp (ω : State d) (Ψ : Channel d) (ρ : State (d*r)) :
    ((replace ω).comp Ψ).applyRef ρ = (replace ω).applyRef ρ := by
  rw [applyRef_comp, replace_ref, marginal_applyRef, replace_ref]

/-- Operational channel distance. Include zero for the empty system. -/
def observations (Φ Ψ : Channel d) : Set ℝ :=
  {0} ∪ {x | ∃ (r : ℕ) (ρ : State (d*r)), td (Φ.applyRef ρ) (Ψ.applyRef ρ) = x}

def dist (Φ Ψ : Channel d) : ℝ := sSup (observations Φ Ψ)

theorem obs_one (Φ Ψ : Channel d) : ∀ x ∈ observations Φ Ψ, x ≤ 1 := by
  rintro x (h | ⟨r,ρ,rfl⟩)
  · change x = 0 at h
    exact h.le.trans zero_le_one
  · exact td_le_one _ _

theorem dist_nonneg (Φ Ψ : Channel d) : 0 ≤ dist Φ Ψ :=
  le_csSup (s := observations Φ Ψ) ⟨1, obs_one Φ Ψ⟩ (Or.inl rfl)

theorem dist_le_one (Φ Ψ : Channel d) : dist Φ Ψ ≤ 1 :=
  csSup_le ⟨0, Or.inl rfl⟩ (obs_one Φ Ψ)

theorem evaluate (Φ Ψ : Channel d) (ρ : State (d*r)) :
    td (Φ.applyRef ρ) (Ψ.applyRef ρ) ≤ dist Φ Ψ :=
  le_csSup (s := observations Φ Ψ) ⟨1, obs_one Φ Ψ⟩ (Or.inr ⟨r, ρ, rfl⟩)

theorem dist_le {Φ Ψ : Channel d} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ (r : ℕ) (ρ : State (d*r)), td (Φ.applyRef ρ) (Ψ.applyRef ρ) ≤ z) :
    dist Φ Ψ ≤ z := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨r,ρ,rfl⟩)
  · exact (show x = 0 from hx).le.trans hz
  · exact h r ρ

/-- Prepending earlier layers cannot increase distinguishability. -/
theorem precompose (Φ Ψ P : Channel d) :
    dist (Φ.comp P) (Ψ.comp P) ≤ dist Φ Ψ := by
  apply dist_le (dist_nonneg _ _)
  intro r ρ
  rw [applyRef_comp, applyRef_comp]
  exact evaluate _ _ _

theorem precompose_replace (Φ P : Channel d) (ω : State d) :
    dist (Φ.comp P) (replace ω) ≤ dist Φ (replace ω) := by
  apply dist_le (dist_nonneg _ _)
  intro r ρ
  rw [← replace_precomp ω P ρ]
  exact (evaluate _ _ ρ).trans (precompose _ _ _)

theorem reference_bound (Φ : Channel d) (ω : State d) (ρ : State (d*r)) :
    td (Φ.applyRef ρ) (product ω (marginal (d := d) ρ)) ≤ dist Φ (replace ω) := by
  rw [← replace_ref]
  exact evaluate _ _ _

/-- Evaluate the same comparison on a product input with the chosen reference
marginal. This avoids invoking trace-norm multiplicativity. -/
theorem product_bound (Φ : Channel d) (ω σ : State d) (τ : State r) :
    td (product (Φ.run σ) τ) (product ω τ) ≤ dist Φ (replace ω) := by
  have h := reference_bound Φ ω (product σ τ)
  rwa [applyRef_product, marginal_product] at h

/-- The factor two changes the center from an arbitrary state ω to Φ(σ).
The error on the right is a distance, i.e. half the operational norm. -/
theorem change_center (Φ : Channel d) (ω σ : State d) :
    dist Φ (replace (Φ.run σ)) ≤ 2 * dist Φ (replace ω) := by
  apply dist_le (mul_nonneg (by norm_num) (dist_nonneg _ _))
  intro r ρ
  rw [replace_ref, two_mul]
  exact (td_triangle _ _ (product ω (marginal (d := d) ρ))).trans
    (add_le_add (reference_bound Φ ω ρ) (product_bound Φ ω σ _))

/-- The supremum over restart states is inside the gate expectation. -/
def restartTests (Φ Ψ : Channel d) : Set ℝ :=
  {0} ∪ {x | ∃ σ : State d, dist Φ (replace (Ψ.run σ)) = x}

def restart (Φ Ψ : Channel d) : ℝ := sSup (restartTests Φ Ψ)

theorem restart_one (Φ Ψ : Channel d) : ∀ x ∈ restartTests Φ Ψ, x ≤ 1 := by
  rintro x (hx | ⟨σ,rfl⟩)
  · exact (show x = 0 from hx).le.trans zero_le_one
  · exact dist_le_one _ _

theorem restart_nonneg (Φ Ψ : Channel d) : 0 ≤ restart Φ Ψ :=
  le_csSup (s := restartTests Φ Ψ) ⟨1, restart_one Φ Ψ⟩ (Or.inl rfl)

theorem restart_le_one (Φ Ψ : Channel d) : restart Φ Ψ ≤ 1 :=
  csSup_le ⟨0, Or.inl rfl⟩ (restart_one Φ Ψ)

theorem pick_restart (Φ Ψ : Channel d) (σ : State d) :
    dist Φ (replace (Ψ.run σ)) ≤ restart Φ Ψ :=
  le_csSup (s := restartTests Φ Ψ) ⟨1, restart_one Φ Ψ⟩ (Or.inr ⟨σ, rfl⟩)

theorem restart_le {Φ Ψ : Channel d} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ σ, dist Φ (replace (Ψ.run σ)) ≤ z) : restart Φ Ψ ≤ z := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨σ,rfl⟩)
  · exact (show x = 0 from hx).le.trans hz
  · exact h σ

theorem restart_prefix (Φ P : Channel d) :
    restart (Φ.comp P) Φ ≤ restart Φ Φ := by
  apply restart_le (restart_nonneg _ _)
  intro σ
  exact (precompose_replace Φ P _).trans (pick_restart Φ Φ σ)

/-- Appendix D replacement inequality, allowing unused preceding layers. -/
theorem replacement (Φ P : Channel d) (ω : State d) :
    restart (Φ.comp P) (Φ.comp P) ≤ 2 * dist Φ (replace ω) := by
  apply restart_le (mul_nonneg (by norm_num) (dist_nonneg _ _))
  intro σ
  exact (change_center (Φ.comp P) ω σ).trans
    (mul_le_mul_of_nonneg_left (precompose_replace Φ P ω) (by norm_num))

/-- The same error controls all finite reference dimensions and all inputs. -/
theorem uniform (Φ P : Channel d) (σ : State d) (ρ : State (d*r)) :
    td ((Φ.comp P).applyRef ρ) (product (Φ.run σ) (marginal (d := d) ρ)) ≤
      restart Φ Φ :=
  (reference_bound _ _ _).trans ((pick_restart _ _ _).trans (restart_prefix _ _))

section HermitianInputs

/-- Hermitian trace-norm unit ball in base-norm form, i.e. the convex hull of
states and their negatives. Zero-mass summands may have any state. -/
def signedBall (Z : Mat d) : Prop :=
  ∃ (ρ σ : State d) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
    Z = (a : ℂ) • ρ.mat - (b : ℂ) • σ.mat

theorem state_mem (ρ : State d) : signedBall ρ.mat :=
  ⟨ρ, ρ, 1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩

theorem amplify_sub (Φ : Mat d →ₗ[ℂ] Mat d) (X Y : Mat (d*r)) (a b : ℂ) :
    amplify Φ r (a • X - b • Y) = a • amplify Φ r X - b • amplify Φ r Y := by
  apply block_ext
  intro i j
  have hb (Z T : Mat (d*r)) :
      block (a • Z - b • T) i j = a • block Z i j - b • block T i j := by
    ext x y
    rfl
  rw [amplify_block, hb, map_sub, map_smul, map_smul, hb, amplify_block, amplify_block]

/-- Difference of two channel outputs paired with one effect. -/
def signedGap (Φ Ψ : Channel d) (Z : Mat (d*r)) (E : Effect (d*r)) : ℝ :=
  (E.mat * amplify Φ.map r Z).trace.re - (E.mat * amplify Ψ.map r Z).trace.re

theorem gap_split (Φ Ψ : Channel d) (ρ σ : State (d*r)) (E : Effect (d*r)) (a b : ℝ) :
    signedGap Φ Ψ ((a : ℂ) • ρ.mat - (b : ℂ) • σ.mat) E =
    a * signedGap Φ Ψ ρ.mat E - b * signedGap Φ Ψ σ.mat E := by
  simp only [signedGap, amplify_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem signed_gap_le (Φ Ψ : Channel d) {Z : Mat (d*r)} (h : signedBall Z)
    (E : Effect (d*r)) : |signedGap Φ Ψ Z E| ≤ dist Φ Ψ := by
  obtain ⟨ρ, σ, a, b, ha, hb, he, rfl⟩ := h
  have hu (τ : State (d*r)) : |signedGap Φ Ψ τ.mat E| ≤ dist Φ Ψ :=
    (gap_le_td (Φ.applyRef τ) (Ψ.applyRef τ) E).trans (evaluate _ _ _)
  rw [gap_split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu ρ) ha)
    (mul_le_mul_of_nonneg_left (hu σ) hb)).trans ?_
  rw [← add_mul, he, one_mul]

/-- Stabilized induced distinguishability for Hermitian inputs in base-norm
form. The output is traceless, so the binary test is scaled by two. -/
def signedTests (Φ Ψ : Channel d) : Set ℝ :=
  {0} ∪ {x | ∃ (r : ℕ) (Z : Mat (d*r)) (_ : signedBall Z) (E : Effect (d*r)),
    2 * |signedGap Φ Ψ Z E| = x}

def hermitianInduced (Φ Ψ : Channel d) : ℝ := sSup (signedTests Φ Ψ)

/-- States already attain the supremum in the sense of equality of suprema.
No compactness, finite-reference cutoff or optimizer is used. -/
theorem induced_eq (Φ Ψ : Channel d) : hermitianInduced Φ Ψ = 2 * dist Φ Ψ := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (dist_nonneg Φ Ψ)
  have hu : ∀ x ∈ signedTests Φ Ψ, x ≤ 2 * dist Φ Ψ := by
    rintro x (hx | ⟨r,Z,hZ,E,rfl⟩)
    · exact (show x = 0 from hx).le.trans h0
    · exact mul_le_mul_of_nonneg_left (signed_gap_le Φ Ψ hZ E) (by norm_num)
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ hu) ?_
  have hb : BddAbove (signedTests Φ Ψ) := ⟨_,hu⟩
  have hne : 0 ≤ hermitianInduced Φ Ψ := le_csSup hb (Or.inl rfl)
  rw [mul_comm, ← le_div_iff₀ (by norm_num)]
  apply dist_le (by positivity)
  intro r ρ
  apply ciSup_le
  intro E
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact le_csSup hb (Or.inr ⟨r,ρ.mat,state_mem ρ,E,rfl⟩)

end HermitianInputs

section Discard

/-- Partial trace over the reference. -/
def discardMat (Z : Mat (d*r)) : Mat d := ∑ i : Fin r, block Z i i

theorem discard_psd {Z : Mat (d*r)} (h : Z.PosSemidef) :
    (discardMat (r := r) Z).PosSemidef := by
  suffices ∀ s : Finset (Fin r), (∑ i ∈ s, block Z i i).PosSemidef from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.submatrix _).add ih

theorem discard_trace (Z : Mat (d*r)) : (discardMat (r := r) Z).trace = Z.trace := by
  rw [discardMat, Matrix.trace_sum]
  exact ptr_trace Z

def discard (ρ : State (d*r)) : State d :=
  ⟨discardMat ρ.mat, discard_psd ρ.positive, (discard_trace ρ.mat).trans ρ.normalized⟩

theorem discard_product (σ : State d) (τ : State r) : discard (r := r) (product σ τ) = σ := by
  apply state_ext
  change (∑ i : Fin r, block (tensor σ.mat τ.mat) i i) = σ.mat
  simp_rw [tensor_block]
  rw [← Finset.sum_smul]
  change τ.mat.trace • σ.mat = σ.mat
  rw [τ.normalized, one_smul]

theorem trace_blocks (A B : Mat (d*r)) :
    (A * B).trace = ∑ i : Fin r, ∑ j : Fin r, (block A i j * block B j i).trace := by
  rw [← ptr_trace]
  change (∑ i : Fin r, (block (A * B) i i).trace) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.trace_sum]
  congr 1
  ext a b
  change (A * B) (join a i) (join b i) = _
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m := d) (n := r)),
      Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
  rfl

theorem system_test (E : Mat d) (Z : Mat (d*r)) :
    (tensor E (1 : Mat r) * Z).trace = (E * discardMat (r := r) Z).trace := by
  rw [trace_blocks, discardMat, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [tensor_block, Matrix.one_apply_eq, one_smul]
  · intro j _ hj
    rw [tensor_block, Matrix.one_apply_ne hj.symm, zero_smul, Matrix.zero_mul, Matrix.trace_zero]
  · simp

/-- A binary test that ignores the reference. -/
def lift (E : Effect d) (r : ℕ) : Effect (d*r) where
  mat := tensor E.mat (1 : Mat r)
  hermitian := by
    apply Matrix.IsHermitian.ext
    intro x y
    obtain ⟨⟨a,u⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := r)).surjective x
    obtain ⟨⟨b,v⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := r)).surjective y
    change star (block (tensor E.mat (1 : Mat r)) v u b a) =
      block (tensor E.mat (1 : Mat r)) u v a b
    rw [tensor_block, tensor_block]
    by_cases h : u = v
    · subst v
      simpa using E.hermitian.apply a b
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  valid ρ := by
    rw [system_test]
    exact E.valid (discard (r := r) ρ)

theorem lift_prob (E : Effect d) (ρ : State (d*r)) :
    prob (lift E r) ρ = prob E (discard (r := r) ρ) :=
  congrArg Complex.re (system_test E.mat ρ.mat)

theorem td_discard (ρ σ : State (d*r)) :
    td (discard (r := r) ρ) (discard (r := r) σ) ≤ td ρ σ := by
  apply ciSup_le
  intro E
  rw [← lift_prob, ← lift_prob]
  exact gap_le_td _ _ _

/-- The uniform channel estimate also controls the output distance of any
pair of input states chosen after seeing the circuit. -/
theorem pair_bound (Φ : Channel d) (ρ σ : State d) :
    td (Φ.run ρ) (Φ.run σ) ≤ restart Φ Φ := by
  have h := reference_bound Φ (Φ.run σ) (product ρ σ)
  rw [applyRef_product, marginal_product] at h
  have hu := (td_discard (r := d) _ _).trans (h.trans (pick_restart Φ Φ σ))
  rwa [discard_product, discard_product] at hu

end Discard

section FixedReference

def contractMat (E : Mat (d*r)) (τ : State r) : Mat d :=
  ∑ i : Fin r, ∑ j : Fin r, τ.mat j i • block E i j

theorem contract_trace (E : Mat (d*r)) (τ : State r) (Z : Mat d) :
    (contractMat E τ * Z).trace = (E * tensor Z τ.mat).trace := by
  rw [contractMat, trace_blocks]
  simp only [Finset.sum_mul, Matrix.trace_sum, tensor_block,
    Matrix.smul_mul, Matrix.mul_smul]

theorem contract_hermitian (E : Effect (d*r)) (τ : State r) :
    (contractMat E.mat τ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [contractMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
      star_mul, block, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [E.hermitian.apply, τ.positive.isHermitian.apply, mul_comm]

/-- Pull a joint test back to the system when the reference is fixed. -/
def contract (E : Effect (d*r)) (τ : State r) : Effect d where
  mat := contractMat E.mat τ
  hermitian := contract_hermitian E τ
  valid ρ := by
    rw [contract_trace]
    exact E.valid (product ρ τ)

theorem contract_prob (E : Effect (d*r)) (ρ : State d) (τ : State r) :
    prob (contract E τ) ρ = prob E (product ρ τ) :=
  congrArg Complex.re (contract_trace E.mat τ ρ.mat)

/-- An uncorrelated reference does not change trace distance. -/
theorem td_product (ρ σ : State d) (τ : State r) :
    td (product ρ τ) (product σ τ) = td ρ σ := by
  refine le_antisymm ?_ ?_
  · apply ciSup_le
    intro E
    rw [← contract_prob, ← contract_prob]
    exact gap_le_td _ _ _
  · have h := td_discard (r := r) (product ρ τ) (product σ τ)
    rwa [discard_product, discard_product] at h

/-- Exact evaluation of the operational distance between replacements,
including inputs entangled with the reference. -/
theorem replacement_dist (ω ω' : State d) :
    dist (replace ω) (replace ω') = td ω ω' := by
  refine le_antisymm (dist_le (td_nonneg _ _) ?_) ?_
  · intro r ρ
    rw [replace_ref, replace_ref, td_product]
  · have h := evaluate (replace ω) (replace ω') (product ω ω')
    rwa [replace_ref, replace_ref, td_product] at h

end FixedReference

section GateLaws

variable {Ω : Type*} [Fintype Ω]

/-- The gate records may be correlated. The uniform estimate is pointwise,
then averaged. -/
theorem prefix_mean (μ : Law Ω) (Φ P : Ω → Channel d) :
    avg μ (fun s => restart ((Φ s).comp (P s)) (Φ s)) ≤
      avg μ (fun s => restart (Φ s) (Φ s)) :=
  avg_mono μ fun _ => restart_prefix _ _

/-- One high-probability event controls every input, reference dimension,
restart state and preceding channel. All quantifiers are inside the event. -/
def Good (Φ : Channel d) (ε : ℝ) : Prop :=
  ∀ (P : Channel d) (r : ℕ) (σ : State d) (ρ : State (d*r)),
    td ((Φ.comp P).applyRef ρ) (product (Φ.run σ) (marginal (d := d) ρ)) ≤ ε

open scoped Classical in
theorem uniform_tail (μ : Law Ω) (Φ : Ω → Channel d) {ε δ : ℝ} (hε : 0 < ε)
    (hmean : avg μ (fun s => restart (Φ s) (Φ s)) ≤ ε * δ) :
    avg μ (fun s => if Good (Φ s) ε then 0 else 1) ≤ δ := by
  let f := fun s => restart (Φ s) (Φ s)
  have ht := tail_le μ (g := f) (f := f) (a := ε) (b := ε)
    (fun _ => restart_nonneg _ _) (fun _ h => le_of_lt h)
  have h : tail μ f ε ≤ δ := le_of_mul_le_mul_left (ht.trans hmean) hε
  refine le_trans ?_ h
  apply avg_mono
  intro s
  change (if Good (Φ s) ε then (0 : ℝ) else 1) ≤ if ε < f s then 1 else 0
  by_cases hs : ε < f s
  · rw [if_pos hs]
    split <;> norm_num
  · have hg : Good (Φ s) ε := fun P _ σ ρ =>
      (uniform (Φ s) P σ ρ).trans (le_of_not_gt hs)
    rw [if_neg hs, if_pos hg]

/-- The window channel W can be preceded by unused suffix gates P. The
replacement state may depend on the complete record. An upper bound for
the mean induced error of W controls the restart error of the suffix. -/
theorem window_mean (μ : Law Ω) (W P : Ω → Channel d) (ω : Ω → State d) :
    avg μ (fun s => restart ((W s).comp (P s)) ((W s).comp (P s))) ≤
      avg μ (fun s => hermitianInduced (W s) (replace (ω s))) := by
  apply avg_mono
  intro s
  rw [induced_eq]
  exact replacement _ _ _

end GateLaws

end
end NoisyRCS.Reference
