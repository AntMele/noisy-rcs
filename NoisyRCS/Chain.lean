import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C.4 — contracting a chain or a ring

The input to the contraction is a list of site tensors indexed by a measured
symbol and two bond labels. A bond label records two density-matrix indices
per crossing gate. The width proof counts these labels for nearest-neighbour
edges. The sweep proof sums over all unobserved suffix symbols. For a ring,
one bond label is fixed throughout the sweep and summed at the end.
The last section proves a state rank bound from a separate representation
of each layer as two half-networks joined by at most one gate tensor.

We count scalar arithmetic on already assembled dense site tensors. Deriving
the site tensors from the channel, padding variable bonds, proving their Born
rule interpretation and controlling rounding errors are separate steps.
-/

namespace NoisyRCS.Chain

open Finset
noncomputable section

section Width

variable {n m q : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

/-- Edges oriented from smaller to larger site, crossing the cut after k
sites. The last-to-first edge is handled separately on periodic chains. -/
def crossing (E : Finset (Edge n)) (k : ℕ) : Finset (Edge n) :=
  E.filter fun e ↦ e.1.val < k ∧ k ≤ e.2.val

def adjacent (e : Edge n) : Prop := e.1.val + 1 = e.2.val

def around (e : Edge n) : Prop := e.1.val = 0 ∧ e.2.val + 1 = n

theorem chain_crossings (E : Finset (Edge n)) (k : ℕ)
    (h : ∀ e ∈ E, adjacent e) : (crossing E k).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨hea, ha⟩ := mem_filter.mp ha
  obtain ⟨heb, hb⟩ := mem_filter.mp hb
  have ea := h a hea
  have eb := h b heb
  unfold adjacent at ea eb
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem ring_crossings (E : Finset (Edge n)) (k : ℕ)
    (h : ∀ e ∈ E, adjacent e ∨ around e) : (crossing E k).card ≤ 2 := by
  classical
  let A := E.filter adjacent
  let B := E.filter around
  have hB : B.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    unfold around at ea eb
    apply Prod.ext <;> apply Fin.ext <;> omega
  have sub : crossing E k ⊆ crossing A k ∪ B := by
    intro e he
    obtain ⟨he, hc⟩ := mem_filter.mp he
    rcases h e he with ha | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he, ha⟩, hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hb⟩)
  have hA := chain_crossings A k (fun _ he ↦ (mem_filter.mp he).2)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hA hB))

/-- Each cut gate leaves two open legs, each with a ket and a bra index. -/
abbrev Bond (q : ℕ) (E : Fin m → Finset (Edge n)) (k : ℕ) :=
  Fin (2 * ∑ t, (crossing (E t) k).card) → Fin q × Fin q

theorem width (hq : 0 < q) (E : Fin m → Finset (Edge n)) (k w : ℕ)
    (h : ∀ t, (crossing (E t) k).card ≤ w) :
    Fintype.card (Bond q E k) ≤ q ^ (4 * m * w) := by
  have ht : ∑ t, (crossing (E t) k).card ≤ m * w := by
    simpa using sum_le_card_nsmul univ (fun t ↦ (crossing (E t) k).card)
      w (fun t _ ↦ h t)
  simp only [Bond, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]
  apply Nat.pow_le_pow_right hq
  rw [mul_assoc 4]
  omega

theorem chain_width (hq : 0 < q) (E : Fin m → Finset (Edge n)) (k : ℕ)
    (h : ∀ t, ∀ e ∈ E t, adjacent e) :
    Fintype.card (Bond q E k) ≤ q ^ (4 * m) := by
  simpa using width hq E k 1 (fun t ↦ chain_crossings _ _ (h t))

theorem ring_width (hq : 0 < q) (E : Fin m → Finset (Edge n)) (k : ℕ)
    (h : ∀ t, ∀ e ∈ E t, adjacent e ∨ around e) :
    Fintype.card (Bond q E k) ≤ q ^ (8 * m) := by
  simpa only [show 4 * m * 2 = 8 * m by ring] using
    width hq E k 2 (fun t ↦ ring_crossings _ _ (h t))

end Width

section Contraction

variable {R I X : Type*} [CommSemiring R] [Fintype I] [Fintype X]

abbrev Matrix (I R : Type*) := I → I → R
abbrev Site (X I R : Type*) := X → Matrix I R

def dot (l r : I → R) : R := ∑ i, l i * r i

def left (l : I → R) (A : Matrix I R) (j : I) : R := ∑ i, l i * A i j

def right (A : Matrix I R) (r : I → R) (i : I) : R := ∑ j, A i j * r j

def traceSite (A : Site X I R) (i j : I) : R := ∑ x, A x i j

/-- The measured prefix can be contracted from either end. -/
theorem move_cut (l r : I → R) (A : Matrix I R) :
    dot (left l A) r = dot l (right A r) := by
  simp only [dot, left, right, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem move_prefix (l r : I → R) (L : List (Matrix I R)) :
    dot (L.foldl left l) r = dot l (L.foldr right r) := by
  induction L generalizing l with
  | nil => rfl
  | cons A L ih => rw [List.foldl_cons, List.foldr_cons, ih, move_cut]

/-- Insert one specified symbol in each column. -/
def measured : (T : List (Site X I R)) → (Fin T.length → X) → List (Matrix I R)
  | [], _ => []
  | A :: T, y => A (y (0 : Fin (T.length + 1))) :: measured T (Fin.tail y)

/-- Stored right environment at a cut. -/
def suffix (T : List (Site X I R)) (r : I → R) : I → R :=
  (T.map traceSite).foldr right r

private theorem sum_head {n : ℕ} (f : (Fin (n+1) → X) → R) :
    ∑ y, f y = ∑ x : X, ∑ z : Fin n → X, f (Fin.cons x z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ X)).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- The sum over all suffix assignments equals one backward sweep. -/
theorem suffix_exact (T : List (Site X I R)) (r : I → R) (i : I) :
    suffix T r i = ∑ y, (measured T y).foldr right r i := by
  induction T generalizing i with
  | nil => simp [suffix, measured]
  | cons A T ih =>
    change right (traceSite A) (suffix T r) i =
      ∑ y : Fin (T.length + 1) → X, (measured (A :: T) y).foldr right r i
    rw [sum_head]
    simp only [measured, Fin.cons_zero, Fin.tail_cons, List.foldr_cons, right, traceSite,
      ih, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]

/-- A single pass from the right returns the environment to the left of the
list and one stored right environment per site, in order. -/
def cache (r : I → R) :
    List (Site X I R) → (I → R) × List (I → R)
  | [] => (r, [])
  | A :: T =>
    let t := cache r T
    (right (traceSite A) t.1, t.1 :: t.2)

theorem cache_first (r : I → R) (T : List (Site X I R)) :
    (cache r T).1 = suffix T r := by
  induction T with
  | nil => rfl
  | cons A T ih =>
    rw [cache]
    change right (traceSite A) (cache r T).1 = right (traceSite A) (suffix T r)
    rw [ih]

theorem cache_lookup (r : I → R) (U T : List (Site X I R)) (A : Site X I R) :
    (cache r (U ++ A :: T)).2.drop U.length = suffix T r :: (cache r T).2 := by
  induction U with
  | nil => simp [cache, cache_first]
  | cons B U ih => simpa [cache] using ih

/-- Child mass from the updated left vector and a stored right vector. -/
def child (l r : I → R) (A : Site X I R) (x : X) : R := dot (left l (A x)) r

/-- For any previously selected outcomes, the mass computed at the cut is
the direct sum over full assignments of all unmeasured outcomes. -/
theorem child_exact (l r : I → R) (L : List (Matrix I R)) (A : Site X I R)
    (x : X) (T : List (Site X I R)) :
    child (L.foldl left l) (suffix T r) A x =
      ∑ y, dot l ((L ++ A x :: measured T y).foldr right r) := by
  have h (y : Fin T.length → X) :
      dot l ((L ++ A x :: measured T y).foldr right r) =
        dot (left (L.foldl left l) (A x)) ((measured T y).foldr right r) := by
    rw [List.foldr_append, List.foldr_cons, ← move_prefix, move_cut]
  simp only [h]
  simp only [child, dot, suffix_exact, mul_sum]
  exact sum_comm

/-- Choose one endpoint of the bond closing a ring. -/
def unitVector [DecidableEq I] (i j : I) : R := if i = j then 1 else 0

def ringValue [DecidableEq I] (M : List (Matrix I R)) : R :=
  ∑ i, (M.foldr right (unitVector i)) i

/-- Summing over the same fixed label on both ends enforces periodic closure.
No independence between the two ends of the ring is assumed. -/
theorem ring_exact [DecidableEq I] (L : List (Matrix I R)) (A : Site X I R)
    (x : X) (T : List (Site X I R)) :
    (∑ i, child (L.foldl left (unitVector i)) (suffix T (unitVector i)) A x) =
      ∑ y, ringValue (L ++ A x :: measured T y) := by
  simp only [child_exact, ringValue]
  rw [sum_comm]
  simp [dot, unitVector]

end Contraction

section Cost

/-! ## Scalar operation counts

The second component is the cost. A sum starts at zero and pays one
addition for each entry. A tabulated array pays for each entry exactly
once. Array reads, copying indices and selecting the sampled symbol are
not scalar arithmetic operations.
-/

variable {R I X : Type*} [CommSemiring R] [Fintype I] [Fintype X]

def accumulate (f : I → R × ℕ) : R × ℕ :=
  (∑ i, (f i).1, ∑ i, ((f i).2 + 1))

def tabulate {V : Type*} (f : I → V × ℕ) : (I → V) × ℕ :=
  (fun i ↦ (f i).1, ∑ i, (f i).2)

/-- Trace a column and apply it to the right environment. -/
def backward (A : Site X I R) (r : I → R) : (I → R) × ℕ :=
  tabulate fun i ↦ accumulate fun j ↦
    let a := accumulate fun x ↦ (A x i j, 0)
    (a.1 * r j, a.2 + 1)

/-- Compute a left vector for each choice, then take its dot product
with the cached right environment. Retain the selected vector for reuse. -/
def forward (A : Site X I R) (l r : I → R) : (X → (I → R) × R) × ℕ :=
  tabulate fun x ↦
    let v := tabulate fun j ↦ accumulate fun i ↦ (l i * A x i j, 1)
    let w := accumulate fun j ↦ (v.1 j * r j, 1)
    ((v.1, w.1), v.2 + w.2)

theorem backward_value (A : Site X I R) (r : I → R) :
    (backward A r).1 = right (traceSite A) r := rfl

theorem forward_value (A : Site X I R) (l r : I → R) (x : X) :
    (forward A l r).1 x = (left l (A x), child l r A x) := rfl

def siteWork (q D : ℕ) : ℕ := D * (D * (q + 2)) + q * (D * (D * 2) + D * 2)

/-- Both passes together at a single site, for arbitrary environments. -/
theorem counted_site (A : Site X I R) (l r : I → R) :
    (backward A r).2 + (forward A l r).2 = siteWork (Fintype.card X) (Fintype.card I) := by
  simp [backward, forward, accumulate, tabulate, siteWork, add_assoc]

/-- At each site, sum the output weights over fixed wrap labels. Keep
one copy of each partial contraction for the subsequent site. -/
def periodic (A : Site X I R) (l r : I → I → R) :
    ((I → X → I → R) × (X → R)) × ℕ :=
  let v := tabulate fun i ↦ forward A (l i) (r i)
  let w := tabulate fun x ↦ accumulate fun i ↦ ((v.1 i x).2, 0)
  (((fun i x ↦ (v.1 i x).1), w.1), v.2 + w.2)

theorem periodic_left (A : Site X I R) (l r : I → I → R) (i : I) (x : X) :
    (periodic A l r).1.1 i x = left (l i) (A x) := rfl

theorem periodic_value (A : Site X I R) (l r : I → I → R) (x : X) :
    (periodic A l r).1.2 x = ∑ i, child (l i) (r i) A x := rfl

theorem periodic_cost (A : Site X I R) (l r : I → I → R) :
    (∑ i, (backward A (r i)).2) + (periodic A l r).2 =
      Fintype.card I * (siteWork (Fintype.card X) (Fintype.card I) + Fintype.card X) := by
  simp [periodic, backward, forward, accumulate, tabulate, siteWork]
  ring

/-- Per-site bound with a common padded bond dimension D. -/
theorem site_bound {q D : ℕ} (hq : 1 ≤ q) (hD : 1 ≤ D) :
    siteWork q D + q ≤ 8 * q * D ^ 2 := by
  have hd : D ≤ D ^ 2 := by nlinarith
  have h₁ := Nat.mul_le_mul_left q hd
  have h₂ := Nat.mul_le_mul_right (D^2) hq
  have h₃ := Nat.mul_le_mul_left q hD
  unfold siteWork
  nlinarith only [h₁, h₂, h₃]

/-- Absorb the numerical factor 8 in three powers of the alphabet size. -/
theorem padded_bound {q D m k : ℕ} (hq : 2 ≤ q) (hw : D ≤ q ^ (4*m)) :
    8 * q * D ^ k ≤ q ^ (4*m*k + 4) := by
  have h8 : 8 ≤ q^3 := Nat.pow_le_pow_left hq 3
  calc
    _ ≤ q^3 * q * (q^(4*m))^k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h8) (Nat.pow_le_pow_left hw _)
    _ = _ := by rw [← pow_mul, mul_comm, pow_add, pow_succ q 3]

/-- Total arithmetic in both sweeps along any chosen string. The stored
environments can depend on that string without affecting the cost. -/
theorem chain_cost {q D m n : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hw : D ≤ q^(4*m))
    (A : Fin n → Site (Fin q) (Fin D) R) (l r : Fin n → Fin D → R) :
    (∑ i, ((backward (A i) (r i)).2 + (forward (A i) (l i) (r i)).2)) ≤
      n * q ^ (8*m + 4) := by
  simp only [counted_site, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
  apply Nat.mul_le_mul_left
  have h := padded_bound (k := 2) hq hw
  rw [show 4*m*2 = 8*m by ring] at h
  exact (Nat.le_add_right _ _).trans ((site_bound (by omega : 1 ≤ q) hD).trans h)

/-- For a ring, do one sweep for each fixed wrap label, then add over
these labels. D is the size of one bond, not the combined two-cut size. -/
theorem ring_cost {q D m n : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hw : D ≤ q^(4*m))
    (A : Fin n → Site (Fin q) (Fin D) R) (l r : Fin n → Fin D → Fin D → R) :
    (∑ i, ((∑ j, (backward (A i) (r i j)).2) + (periodic (A i) (l i) (r i)).2)) ≤
      n * q ^ (12*m + 4) := by
  simp only [periodic_cost, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
  apply Nat.mul_le_mul_left
  have h := padded_bound (k := 3) hq hw
  rw [show 4*m*3 = 12*m by ring] at h
  calc
    _ ≤ D * (8 * q * D ^ 2) := Nat.mul_le_mul_left _ (site_bound (by omega) hD)
    _ = 8 * q * D ^ 3 := by ring
    _ ≤ _ := h

end Cost

section Split

/-! ## Exact rank bound across one bipartition

The labels in L and H encode matrix entries on the two halves. Multiplication
of a layer into a state is performed on the vectorized density matrix.
-/

variable {R L H : Type*} [CommSemiring R] [Fintype L] [Fintype H]

abbrev Layer (L H R : Type*) := L → L → H → H → R

/-- A sum of at most d product operators on a fixed cut. -/
def splitLayer (d : ℕ) (M : Layer L H R) : Prop :=
  ∃ A : Fin d → L → L → R, ∃ B : Fin d → H → H → R,
    ∀ i k j l, M i k j l = ∑ t, A t i k * B t j l

/-- A sum of at most d product state tensors on that cut. -/
def splitState (d : ℕ) (v : L → H → R) : Prop :=
  ∃ f : Fin d → L → R, ∃ g : Fin d → H → R, ∀ i j, v i j = ∑ t, f t i * g t j

def act (M : Layer L H R) (v : L → H → R) (i : L) (j : H) : R :=
  ∑ k, ∑ l, M i k j l * v k l

abbrev Leg (q : ℕ) := Fin q × Fin q

/-- The gate tensor G has two density indices on each side. The two
remaining tensors A and B may absorb all operations internal to a half. -/
def crossingLayer {q : ℕ} (G : Leg q → Leg q → Leg q → Leg q → R)
    (A : Leg q → Leg q → L → L → R) (B : Leg q → Leg q → H → H → R) :
    Layer L H R :=
  fun i k j l ↦ ∑ x, ∑ y, ∑ z, ∑ w, A x y i k * (G x y z w * B z w j l)

omit [Fintype L] [Fintype H] in
theorem crossing_split {q : ℕ} (G : Leg q → Leg q → Leg q → Leg q → R)
    (A : Leg q → Leg q → L → L → R) (B : Leg q → Leg q → H → H → R) :
    splitLayer (q^4) (crossingLayer G A B) := by
  let e : Leg q × Leg q ≃ Fin (q^4) :=
    Fintype.equivFinOfCardEq (by simp [Leg]; ring)
  refine ⟨fun t ↦ A (e.symm t).1 (e.symm t).2,
    fun t j l ↦ ∑ z, ∑ w, G (e.symm t).1 (e.symm t).2 z w * B z w j l, ?_⟩
  intro i k j l
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [crossingLayer, mul_sum]

omit [Fintype L] [Fintype H] in
/-- Without a crossing gate, one term suffices. Pad with zeros if desired. -/
theorem product_split {d : ℕ} (hd : 0 < d) (A : L → L → R) (B : H → H → R) :
    splitLayer d (fun i k j l ↦ A i k * B j l) := by
  refine ⟨fun t i k ↦ if t = (⟨0, hd⟩ : Fin d) then A i k else 0, fun _ ↦ B, ?_⟩
  intro i k j l
  simp

/-- Applying the layer increases the number of terms by at most a factor d.
The proof exchanges finite sums over the bond labels and input indices. -/
theorem split_step {d r : ℕ} {M : Layer L H R} {v : L → H → R}
    (hM : splitLayer d M) (hv : splitState r v) :
    splitState (d*r) (act M v) := by
  obtain ⟨A, B, hM⟩ := hM
  obtain ⟨f, g, hv⟩ := hv
  let e : Fin d × Fin r ≃ Fin (d*r) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t i ↦ ∑ k, A (e.symm t).1 i k * f (e.symm t).2 k,
    fun t j ↦ ∑ l, B (e.symm t).1 j l * g (e.symm t).2 l, ?_⟩
  intro i j
  rw [← e.sum_comp]
  let term (k : L) (l : H) (t : Fin d × Fin r) :=
    A t.1 i k * B t.1 j l * (f t.2 k * g t.2 l)
  calc
    _ = ∑ k, ∑ l, ∑ t, term k l t := by
      simp only [act, hM, hv, Fintype.sum_prod_type, term, sum_mul]
      simp only [mul_sum]
    _ = ∑ t, ∑ k, ∑ l, term k l t := by
      rw [sum_comm (f := fun t k ↦ ∑ l, term k l t)]
      apply sum_congr rfl
      intro k _
      exact sum_comm
    _ = _ := by
      simp only [Equiv.symm_apply_apply, sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      unfold term
      ring

/-- Starting with a product input, a depth-m chain has cut rank ≤ q^(4m)
whenever each layer has a single crossing or factors across the cut. -/
theorem chain_rank {q : ℕ} (T : List (Layer L H R)) (f : L → R) (g : H → R)
    (h : ∀ M ∈ T, splitLayer (q^4) M) :
    splitState (q ^ (4 * T.length)) (T.foldr act (fun i j ↦ f i * g j)) := by
  induction T with
  | nil =>
    simp only [List.length_nil, mul_zero, pow_zero, List.foldr_nil]
    exact ⟨fun _ ↦ f, fun _ ↦ g, by simp⟩
  | cons M T ih =>
    rw [List.foldr_cons, List.length_cons, Nat.mul_succ, pow_add, mul_comm]
    exact split_step (h M (by simp)) (ih (fun N hN ↦ h N (by simp [hN])))

/-- A layer either factors across the cut or has one explicit two-site
tensor joining the two halves. -/
def oneBridge (q : ℕ) (M : Layer L H R) : Prop :=
  (∃ (A : L → L → R) (B : H → H → R), M = fun i k j l ↦ A i k * B j l) ∨
    (∃ (G : Leg q → Leg q → Leg q → Leg q → R) (A : Leg q → Leg q → L → L → R)
      (B : Leg q → Leg q → H → H → R), M = crossingLayer G A B)

/-- A cut rank bound for explicit bridge tensors, without any rank
hypotheses on the input layers. -/
theorem one_bridge_rank {q : ℕ} (hq : 0 < q)
    (T : List (Layer L H R)) (f : L → R) (g : H → R)
    (h : ∀ M ∈ T, oneBridge q M) :
    splitState (q ^ (4 * T.length)) (T.foldr act (fun i j ↦ f i * g j)) := by
  refine chain_rank T f g ?_
  intro M hM
  rcases h M hM with ⟨A, B, rfl⟩ | ⟨G, A, B, rfl⟩
  · exact product_split (pow_pos hq _) A B
  · exact crossing_split G A B

end Split

/-- Convert the sweep bounds to a polynomial in a size parameter N.
Use k = 8 for a chain and k = 12 for a ring. For logarithmic retained
depth, any fixed integer e ≥ k c log q suffices. -/
theorem polynomial {n N q m k e : ℕ} {c : ℝ} (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hm : (m : ℝ) ≤ c * Real.log N)
    (he : (k : ℝ) * c * Real.log q ≤ e) :
    n * q ^ (k*m + 4) ≤ n * q ^ 4 * N ^ e := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux : q ^ (k*m) ≤ N ^ e := by
    have hh : (q : ℝ) ^ (k*m) ≤ (N : ℝ) ^ e := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_mul]
      have h₁ := mul_le_mul_of_nonneg_right he (Real.log_nonneg hNr)
      have h₂ := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hqr))
      linarith only [h₁, h₂]
    exact_mod_cast hh
  rw [pow_add, mul_comm (q ^ (k*m)), ← mul_assoc]
  exact Nat.mul_le_mul_left _ aux

end
end NoisyRCS.Chain
