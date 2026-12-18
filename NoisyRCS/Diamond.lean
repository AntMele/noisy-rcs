import NoisyRCS.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Appendix D · The two cuts

The radius of a box is the absolute value of its slab index. Only the counting
argument requires symmetric edges. No distribution on active sets is needed.

* `forward_path`, `signed_stopping_window` and `first_stop_iff` deduce the
  stopping rule and the free active-set choices from local continuation of a
  nonidentity label, the radius increment bound and the box count.
* `occupied_count`, `row_decay`, `row_to_cost` and `site_price` handle the
  incidence, finite averaging and scalar estimates under site coverage.
* `connected_count` encodes connected sets by walks. `site_window` uses that
  count to sum the prices. `envelope` and `depth` give exponential decay and a
  finite-law tail bound from the window estimates.

The circuit-to-graph construction, lattice incidence hypotheses, tensor
expansion, second moments, Choi estimate and the identification of the error
with a diamond-norm expression are external. The sharper edge-coverage proof
is outside this module.
-/

namespace NoisyRCS.Diamond

open Set
open Real (exp log)

section Components

variable {V : Type*} {adj : V → V → Prop} {A B : Set V} {v x : V}

/-- Reachability from a fixed root through active boxes only. -/
inductive Reach (adj : V → V → Prop) (A : Set V) (v : V) : V → Prop
  | root : v ∈ A → Reach adj A v v
  | step {x y : V} : Reach adj A v x → adj x y → y ∈ A → Reach adj A v y

theorem Reach.active (h : Reach adj A v x) : x ∈ A := by
  cases h with
  | root h => exact h
  | step _ _ h => exact h

theorem Reach.mono (h : Reach adj A v x) (hAB : A ⊆ B) : Reach adj B v x := by
  induction h with
  | root h => exact .root (hAB h)
  | step _ edge mem ih => exact .step ih edge (hAB mem)

/-- The root component in a set. -/
def component (adj : V → V → Prop) (A : Set V) (v : V) : Set V :=
  {y | Reach adj A v y}

/-- All initial paths remain inside the root component. -/
theorem Reach.restrict (h : Reach adj A v x) : Reach adj (component adj A v) v x := by
  induction h with
  | root h => exact .root (Reach.root h)
  | step path edge mem ih => exact .step ih edge (path.step edge mem)

/-- If we know the component at a large radius, there is no need to inspect
the rest of the active set to determine components at smaller radii. -/
theorem restrict_component (h : A ⊆ B) (adj : V → V → Prop) (v : V) :
    component adj (component adj B v ∩ A) v = component adj A v := by
  ext x
  constructor
  · intro hx
    exact Reach.mono hx inter_subset_right
  · intro hx
    apply (Reach.restrict hx).mono
    intro y hy
    exact ⟨Reach.mono hy h, Reach.active hy⟩

/-- All vertices outside C that could attach via an edge inside the window. -/
def frontier (adj : V → V → Prop) (window C : Set V) : Set V :=
  {y | y ∈ window ∧ y ∉ C ∧ ∃ x ∈ C, adj x y}

/-- Characterization of a fixed component by active and inactive boxes.
Choosing B off these two sets is entirely free. -/
theorem component_iff {window C : Set V} (hv : v ∈ C)
    (hC : component adj (A ∩ window) v = C) :
    component adj (B ∩ window) v = C ↔ C ⊆ B ∧ Disjoint B (frontier adj window C) := by
  constructor
  · intro h
    constructor
    · intro x hx
      rw [← h] at hx
      exact (Reach.active hx).1
    · apply Set.disjoint_left.mpr
      rintro y hy ⟨hyw, hny, x, hxc, hxy⟩
      apply hny
      rw [← h] at hxc ⊢
      exact Reach.step hxc hxy ⟨hy, hyw⟩
  · rintro ⟨hCB, hd⟩
    apply Set.Subset.antisymm
    · intro y hy
      change Reach adj (B ∩ window) v y at hy
      induction hy with
      | root _ => exact hv
      | @step x y _ edge mem ih =>
        by_contra hn
        exact Set.disjoint_left.mp hd mem.1 ⟨mem.2, hn, x, ih, edge⟩
    · intro y hy
      have hy' : y ∈ component adj (A ∩ window) v := by rwa [hC]
      apply hy'.restrict.mono
      intro z hz
      exact ⟨hCB (hC ▸ hz), (Reach.active hz).2⟩

/-- The window and the component retained up to radius j. -/
def window (t : V → ℕ) (j : ℕ) : Set V := {y | t y ≤ j}

def cluster (adj : V → V → Prop) (t : V → ℕ) (v : V) (A : Set V) (j : ℕ) : Set V :=
  component adj (A ∩ window t j) v

variable {t : V → ℕ} {i j : ℕ}

theorem cluster_mono (hij : i ≤ j) :
    cluster adj t v A i ⊆ cluster adj t v A j := by
  intro y hy
  exact Reach.mono hy (fun _ hz => ⟨hz.1, le_trans hz.2 hij⟩)

theorem cluster_restrict (hij : i ≤ j) :
    cluster adj t v (cluster adj t v A j) i = cluster adj t v A i := by
  have hw : A ∩ window t i ⊆ A ∩ window t j :=
    fun _ hz => ⟨hz.1, le_trans hz.2 hij⟩
  unfold cluster
  rw [← restrict_component hw adj v]
  have hsub : component adj (A ∩ window t j) v ⊆ A :=
    fun _ h => (Reach.active h).1
  rw [← inter_assoc, inter_eq_left.mpr hsub]

/-- Every path to a distant slab passes through all intermediate radii. -/
theorem hits_radius (hv : t v = 0)
    (hedge : ∀ a b, adj a b → t b ≤ t a + 1) (h : Reach adj A v x)
    (hj : j ≤ t x) : ∃ y ∈ cluster adj t v A j, t y = j := by
  have aux : ∀ z, Reach adj A v z →
      (Reach adj (A ∩ window t j) v z ∧ t z < j) ∨ ∃ y ∈ cluster adj t v A j, t y = j := by
    intro z hz
    induction hz with
    | root h =>
      have hr : Reach adj (A ∩ window t j) v v := .root ⟨h, hv.le.trans (Nat.zero_le _)⟩
      rcases lt_or_eq_of_le (hv.le.trans (Nat.zero_le j)) with hlt | heq
      · exact .inl ⟨hr, hlt⟩
      · exact .inr ⟨v, hr, heq⟩
    | @step a b _ e hb ih =>
      rcases ih with ⟨ha, hlt⟩ | hit
      · have hb' : t b ≤ j := (hedge a b e).trans hlt
        have hpath := ha.step e ⟨hb, hb'⟩
        rcases lt_or_eq_of_le hb' with hs | heq
        · exact .inl ⟨hpath, hs⟩
        · exact .inr ⟨b, hpath, heq⟩
      · exact .inr hit
  exact (aux x h).resolve_left (fun h => (not_lt.mpr hj) h.2)

/-- Boundary boxes are new on the step where they first enter the window. -/
def rim (t : V → ℕ) (j : ℕ) (C : Set V) : Set V := {y | y ∈ C ∧ t y = j}

variable [Finite V]

theorem growth_step (adj : V → V → Prop) (t : V → ℕ) (v : V) (A : Set V) (i : ℕ) :
    (cluster adj t v A i).ncard + (rim t (i+1) (cluster adj t v A (i+1))).ncard ≤
    (cluster adj t v A (i+1)).ncard := by
  have hd : Disjoint (cluster adj t v A i) (rim t (i+1) (cluster adj t v A (i+1))) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    have hu : t y ≤ i := (Reach.active hy).2
    have heq : t y = i + 1 := hz.2
    omega
  rw [← Set.ncard_union_eq hd]
  exact Set.ncard_mono (union_subset (cluster_mono (Nat.le_succ i)) (fun _ h => h.1))

theorem cluster_lower_bound (hv : t v = 0)
    (hedge : ∀ a b, adj a b → t b ≤ t a + 1) (h : Reach adj A v x)
    (hj : j ≤ t x) : j + 1 ≤ (cluster adj t v A j).ncard := by
  have existsAt (k : Fin (j+1)) : ∃ y ∈ cluster adj t v A j, t y = k.val := by
    have hk : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
    obtain ⟨y, hy, heq⟩ := hits_radius hv hedge h (hk.trans hj)
    exact ⟨y, cluster_mono hk hy, heq⟩
  choose f hf heq using existsAt
  have bound := Set.ncard_le_ncard_of_injOn (s := (univ : Set (Fin (j+1))))
    (t := cluster adj t v A j) f (fun k _ => hf k) (fun a _ b _ hab =>
      Fin.ext ((heq a).symm.trans ((congrArg t hab).trans (heq b))))
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using bound

end Components

section Stopping

/-- Scalar growth argument in the proof of the time-window lemma.
The scale ζ need only be positive. -/
theorem small_rim (M k : ℕ → ℕ) {r N : ℕ} {ζ : ℝ}
    (hN : 0 < N) (hz : 0 < ζ)
    (hr : ζ * log (4 * (N : ℝ)) ≤ r)
    (hstart : r + 1 ≤ M r)
    (hstep : ∀ j, M j + k (j+1) ≤ M (j+1))
    (hcap : M (2*r) ≤ N * (4*r+1)) :
    ∃ j, r ≤ j ∧ j ≤ 2*r ∧ (k j : ℝ) * ζ ≤ M j := by
  by_contra hn
  have grow (i : ℕ) (hi : i < r) :
      (M (r+i) : ℝ) ≤ M (r+i+1) * exp (-1/ζ) := by
    have big : (M (r+i+1) : ℝ) < k (r+i+1) * ζ :=
      lt_of_not_ge (fun h => hn ⟨r+i+1, by omega, by omega, h⟩)
    have hmass : (M (r+i) : ℝ) + k (r+i+1) ≤ M (r+i+1) := by
      exact_mod_cast hstep (r+i)
    calc
      _ ≤ (M (r+i+1) : ℝ) * (-1/ζ + 1) := by
        rw [mul_add, ← mul_div_assoc, mul_neg_one, mul_one, neg_div]
        linarith [(div_lt_iff₀ hz).mpr big]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)
  have iter (i : ℕ) (hi : i ≤ r) :
      (M r : ℝ) ≤ M (r+i) * exp (-(i : ℝ)/ζ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      calc
        _ ≤ ((M (r+i+1) : ℝ) * exp (-1/ζ)) * exp (-(i : ℝ)/ζ) :=
          mul_le_mul_of_nonneg_right (grow i hi) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
          congr 2
          ring
  have htop := iter r le_rfl
  rw [← two_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at htop
  have hcoeff : 4 * (N : ℝ) ≤ exp (r / ζ) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
        le_div_iff₀ hz, mul_comm]
    exact hr
  have hlow : (r : ℝ) + 1 ≤ M r := by exact_mod_cast hstart
  have hhigh : (M (2*r) : ℝ) ≤ (N : ℝ) * (4*r+1) := by exact_mod_cast hcap
  have hc := (mul_le_mul hlow hcoeff (by positivity) (by positivity)).trans (htop.trans hhigh)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  nlinarith

variable {V : Type*} [Finite V] {adj : V → V → Prop} {A B : Set V} {v x : V}
  {t : V → ℕ} {r N j : ℕ} {ζ : ℝ}

def small (adj : V → V → Prop) (t : V → ℕ) (v : V) (A : Set V) (ζ : ℝ) (i : ℕ) : Prop :=
  ((rim t i (cluster adj t v A i)).ncard : ℝ) * ζ ≤ (cluster adj t v A i).ncard

/-- Stop at the first qualifying radius, including the endpoints. -/
def StopsAt (adj : V → V → Prop) (t : V → ℕ) (v : V) (A : Set V)
    (r : ℕ) (ζ : ℝ) (j : ℕ) : Prop :=
  r ≤ j ∧ j ≤ 2*r ∧ small adj t v A ζ j ∧
  ∀ i, r ≤ i → i < j → ¬ small adj t v A ζ i

/-- Existence of the stopping window together with its boundary and size bounds.
Taking t to be absolute slab index, N is the number of tiles in one slab. -/
theorem stopping_window (hv : t v = 0)
    (hedge : ∀ a b, adj a b → t b ≤ t a + 1)
    (h : Reach adj A v x) (hfar : 2*r ≤ t x)
    (hN : 0 < N) (hcap : Nat.card V ≤ N*(4*r+1)) (hz : 0 < ζ)
    (hr : ζ * log (4 * (N : ℝ)) ≤ r) :
    ∃ j, StopsAt adj t v A r ζ j ∧ r+1 ≤ (cluster adj t v A j).ncard ∧
      ∃ y ∈ cluster adj t v A j, t y = j := by
  classical
  have hex : ∃ i, r ≤ i ∧ i ≤ 2*r ∧ small adj t v A ζ i := by
    apply small_rim (fun i => (cluster adj t v A i).ncard)
      (fun i => (rim t i (cluster adj t v A i)).ncard) hN hz hr
      (cluster_lower_bound hv hedge h (by omega)) (growth_step adj t v A)
    exact (Set.ncard_mono (subset_univ _)).trans (by simpa using hcap)
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨h1, h2, h3, ?_⟩, ?_, hits_radius hv hedge h (h2.trans hfar)⟩
  · intro i hir hij hs
    exact Nat.find_min hex hij ⟨hir, hij.le.trans h2, hs⟩
  · exact (Nat.succ_le_succ h1).trans (cluster_lower_bound hv hedge h (h2.trans hfar))

omit [Finite V] in
/-- The selected component determines all earlier stopping tests.
Consequently the unconstrained boxes can be summed out without conditioning
on any gate values. -/
theorem first_stop_iff {C : Set V} (hv : v ∈ C)
    (hC : cluster adj t v A j = C) (stop : StopsAt adj t v A r ζ j) :
    (StopsAt adj t v B r ζ j ∧ cluster adj t v B j = C) ↔
      C ⊆ B ∧ Disjoint B (frontier adj (window t j) C) := by
  have hm := component_iff (B := B) hv hC
  refine ⟨fun h => hm.mp h.2, fun hb => ?_⟩
  have heq : cluster adj t v B j = C := hm.mpr hb
  have eq (i : ℕ) (hi : i ≤ j) :
      cluster adj t v B i = cluster adj t v A i := by
    calc
      _ = cluster adj t v (cluster adj t v B j) i := (cluster_restrict hi).symm
      _ = cluster adj t v (cluster adj t v A j) i := by rw [heq, hC]
      _ = _ := cluster_restrict hi
  refine ⟨⟨stop.1, stop.2.1, ?_, ?_⟩, heq⟩
  · unfold small
    rw [eq j le_rfl]
    exact stop.2.2.1
  · intro i hir hij
    unfold small
    rw [eq i hij.le]
    exact stop.2.2.2 i hir hij

/-- For signed slab indices use the actual forward path from slab zero. The
stopping tests still inspect the entire two-sided component. -/
theorem signed_stopping_window {slab : V → ℤ} (hv : slab v = 0)
    (hedge : ∀ a b, adj a b → (slab b).natAbs ≤ (slab a).natAbs + 1)
    (path : Reach adj (A ∩ {y | 0 ≤ slab y}) v x) (hfar : 2*r ≤ (slab x).natAbs)
    (hN : 0 < N) (hcap : Nat.card V ≤ N*(4*r+1)) (hz : 0 < ζ)
    (hr : ζ * log (4 * (N : ℝ)) ≤ r) :
    ∃ j, StopsAt adj (fun y => (slab y).natAbs) v A r ζ j ∧
      r+1 ≤ (cluster adj (fun y => (slab y).natAbs) v A j).ncard ∧
      ∃ y ∈ cluster adj (fun y => (slab y).natAbs) v A j, slab y = j := by
  let rad := fun y => (slab y).natAbs
  have hr0 : rad v = 0 := by simp [rad, hv]
  obtain ⟨i, hs, hc, _⟩ :=
    stopping_window hr0 hedge (path.mono inter_subset_left) hfar hN hcap hz hr
  obtain ⟨y, hy, heq⟩ := hits_radius hr0 hedge path (hs.2.1.trans hfar)
  have hy' : 0 ≤ slab y := (Reach.active hy).1.2
  refine ⟨i, hs, hc, y, Reach.mono hy (fun _ h => ⟨h.1.1, h.2⟩), ?_⟩
  change (slab y).natAbs = i at heq
  omega

omit [Finite V] in
/-- Follow a nonidentity output until the last slab. A continuation may move
between gates in the same box. Gate times strictly increase, so a sequence
inside one box cannot obstruct termination. The local continuation property
must come from trace preservation and coverage of the wires. -/
theorem forward_path {G : Type*} (box : G → V) (time : G → ℕ) {slab : V → ℤ}
    (live : G → Prop) {start : G} {lastTime : ℕ}
    (hstart : live start) (hroot : box start = v) (hv : slab v = 0)
    (hactive : ∀ g, live g → box g ∈ A)
    (htime : ∀ g, live g → time g ≤ lastTime)
    (hcontinue : ∀ g, live g → slab (box g) < (2*r : ℕ) →
      ∃ g', live g' ∧ time g < time g' ∧ slab (box g) ≤ slab (box g') ∧
        (box g = box g' ∨ adj (box g) (box g'))) :
    ∃ y, Reach adj (A ∩ {z | 0 ≤ slab z}) v y ∧ 2*r ≤ (slab y).natAbs := by
  let S := A ∩ {z | 0 ≤ slab z}
  have walk (k : ℕ) (g : G) (hg : live g) (ht : lastTime ≤ time g + k)
      (hp : Reach adj S v (box g)) :
      ∃ y, Reach adj S v y ∧ 2*r ≤ (slab y).natAbs := by
    induction k generalizing g with
    | zero =>
      by_cases h : slab (box g) < (2*r : ℕ)
      · obtain ⟨g', hg', hlt, _⟩ := hcontinue _ hg h
        have := htime g' hg'
        omega
      · exact ⟨box g, hp, by omega⟩
    | succ k ih =>
      by_cases h : slab (box g) < (2*r : ℕ)
      · obtain ⟨g', hg', hlt, hslab, edge⟩ := hcontinue _ hg h
        refine ih g' hg' (by omega) ?_
        rcases edge with heq | hadj
        · rwa [← heq]
        · exact hp.step hadj ⟨hactive _ hg', le_trans hp.active.2 hslab⟩
      · exact ⟨box g, hp, by omega⟩
  apply walk lastTime start hstart (by omega)
  rw [hroot]
  exact .root ⟨hroot ▸ hactive start hstart, hv.ge⟩

omit [Finite V] in
/-- A component meeting the outer slab determines its stopping radius uniquely.
Consequently the count of connected sets needs no factor for the time index. -/
theorem unique_radius {i : ℕ}
    (h : cluster adj t v A i = cluster adj t v B j)
    (hi : ∃ a ∈ cluster adj t v A i, t a = i)
    (hj : ∃ b ∈ cluster adj t v B j, t b = j) : i = j := by
  obtain ⟨a, ha, hai⟩ := hi
  obtain ⟨b, hb, hbj⟩ := hj
  rw [h] at ha
  rw [← h] at hb
  exact le_antisymm (hai ▸ (Reach.active ha).2) (hbj ▸ (Reach.active hb).2)

end Stopping

section SiteCoverage

/-- The second inequality in the boundary-cost lemma, for a finite gate law.
The pointwise Choi estimate is an explicit hypothesis. Row and column labels
are arbitrary finite types, with q^(2Y) labels on the output cut. -/
theorem row_to_cost {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (P : Law Ω) (R : Ω → β → α → ℝ) (cost : Ω → ℝ)
    {q X Y : ℕ} {bound : ℝ} (hdim : Fintype.card β = (q^Y)^2)
    (hchoi : ∀ ω, cost ω ≤ (q : ℝ)^X * Real.sqrt (∑ j, ∑ i, (R ω j i)^2))
    (hrow : ∀ j, ∑ i, avg P (fun ω => (R ω j i)^2) ≤ bound) :
    avg P cost ≤ (q : ℝ)^(X+Y) * Real.sqrt bound := by
  let f := fun ω => Real.sqrt (∑ j, ∑ i, (R ω j i)^2)
  have hsq : (avg P f)^2 ≤ ((q : ℝ)^Y * Real.sqrt bound)^2 := by
    refine (avg_sq P f).trans ?_
    have hf (ω : Ω) : (f ω)^2 = ∑ j, ∑ i, (R ω j i)^2 :=
      Real.sq_sqrt (by positivity)
    rw [avg_congr P hf, mul_pow]
    calc
      _ = ∑ j, ∑ i, avg P (fun ω => (R ω j i)^2) := by
        simp only [avg, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ _j : β, bound := Finset.sum_le_sum (fun j _ => hrow j)
      _ = ((q : ℝ)^Y)^2 * bound := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hdim]
        push_cast
        rfl
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rcases le_total 0 bound with hb | hb
        · exact (Real.sq_sqrt hb).ge
        · exact hb.trans (sq_nonneg _)
  have hmean : avg P f ≤ (q : ℝ)^Y * Real.sqrt bound :=
    le_of_sq_le_sq hsq (by positivity)
  refine (avg_mono P hchoi).trans ?_
  rw [avg_mul, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmean (by positivity)

/-- Under site coverage this choice of H makes the exponent per traversed box
large enough to absorb both the boundary cost and the number of components. -/
theorem site_width {b D Δ H : ℕ} {ν : ℝ} (hb : 0 < b) (hν : 0 < ν)
    (hH : ⌈8 * (b : ℝ) * 9^D / ν * (1 + log (4 * (Δ : ℝ)^2))⌉₊ ≤ H) :
    4 * (1 + log (4 * (Δ : ℝ)^2)) ≤ ν * H / (2 * b * 9^D) := by
  have hc : 8 * (b : ℝ) * 9^D / ν * (1 + log (4 * (Δ : ℝ)^2)) ≤ H :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hH)
  rw [div_mul_eq_mul_div, div_le_iff₀ hν] at hc
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Double-count the occupied connections traversed by source boxes outside
the final slab. Each source makes at least one visit per full b-layer block
and each connection is visited by at most 9^D distinct sources. -/
theorem occupied_count {α β : Type*} {sources : Finset α} {links : Finset β}
    (uses : α → β → Prop) [∀ i j, Decidable (uses i j)]
    {H b D : ℕ} (hb : 0 < b) (hH : b ≤ H)
    (hs : ∀ i ∈ sources, H / b ≤ (links.filter (uses i)).card)
    (hl : ∀ j ∈ links, (sources.filter (fun i => uses i j)).card ≤ 9^D) :
    (H : ℝ) * sources.card ≤ links.card * (2 * (b : ℝ) * 9^D) := by
  have count : sources.card * (H / b) ≤ links.card * 9^D := by
    calc
      _ = ∑ _i ∈ sources, H / b := by simp
      _ ≤ ∑ i ∈ sources, (links.filter (uses i)).card := Finset.sum_le_sum hs
      _ = ∑ j ∈ links, (sources.filter (fun i => uses i j)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _j ∈ links, 9^D := Finset.sum_le_sum hl
      _ = _ := by simp
  have hdiv : 1 ≤ H / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
  have hrem : H ≤ 2 * b * (H / b) := by
    have := Nat.mod_add_div H b
    have := Nat.mod_lt H hb
    nlinarith
  have hnat : H * sources.card ≤ links.card * (2 * b * 9^D) := by
    nlinarith [Nat.mul_le_mul_right sources.card hrem, Nat.mul_le_mul_left (2*b) count]
  exact_mod_cast hnat

/-- A finite family of backward trajectories with subprobability weights.
The occupied-link count and per-trajectory estimate are hypotheses here.
Neither normalization nor the activity restriction may increase the total mass. -/
theorem row_decay {ι : Type*} {paths : Finset ι} {prob wt : ι → ℝ} {ν : ℝ}
    {M K H b D : ℕ} {occ : ι → ℕ} (hν : 0 ≤ ν) (hb : 0 < b)
    (hp : ∀ i ∈ paths, 0 ≤ prob i) (hs : ∑ i ∈ paths, prob i ≤ 1)
    (hw : ∀ i ∈ paths, wt i ≤ prob i * exp (-ν * occ i))
    (hocc : ∀ i ∈ paths, (H : ℝ) * (M - (K : ℝ)) ≤ occ i * (2 * (b : ℝ) * 9^D)) :
    ∑ i ∈ paths, wt i ≤ exp (-(ν * H / (2 * (b : ℝ) * 9^D)) * (M - (K : ℝ))) := by
  let c := exp (-(ν * H / (2 * (b : ℝ) * 9^D)) * (M - (K : ℝ)))
  calc
    _ ≤ ∑ i ∈ paths, prob i * c := by
      apply Finset.sum_le_sum
      intro i hi
      refine (hw i hi).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp i hi))
      rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hocc i hi) hν]
    _ = (∑ i ∈ paths, prob i) * c := (Finset.sum_mul ..).symm
    _ ≤ c := mul_le_of_le_one_left (Real.exp_pos _).le hs

/-- The boundary factor and the square root of the row decay imply the
component price. B is the total number of open sites on the two cuts,
K counts the latest-slab boxes and k counts both boundary slabs. -/
theorem site_price {M K k B W q Δ : ℕ} {a row cost : ℝ}
    (hq : 1 ≤ q) (hΔ : 1 ≤ Δ) (hK : K ≤ k) (hB : B ≤ W*k)
    (hstop : (k : ℝ) * (2 + 2 * W * log q) ≤ M)
    (ha : 4 * (1 + log (4 * (Δ : ℝ)^2)) ≤ a)
    (hrow : row ≤ exp (-a * (M - (K : ℝ))))
    (hcost : cost ≤ (q : ℝ)^B * Real.sqrt row) :
    cost ≤ (1 / (4 * (Δ : ℝ)^2))^M := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hlog := Real.log_nonneg hq'
  have hK' : (K : ℝ) ≤ k := by exact_mod_cast hK
  have hB' : (B : ℝ) ≤ W * (k : ℝ) := by exact_mod_cast hB
  have hdim : (B : ℝ) * log q ≤ M := by
    linarith [mul_le_mul_of_nonneg_right hB' hlog, Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) M]
  have hhalf : 2 * (K : ℝ) ≤ M := by
    linarith [show (0 : ℝ) ≤ k * (W : ℝ) * log q by positivity]
  have ha0 : 0 ≤ a := by
    linarith [Real.log_nonneg (show 1 ≤ 4 * (Δ : ℝ)^2 by nlinarith)]
  have hsqrt : Real.sqrt row ≤ exp (-a * (M - (K : ℝ))/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, add_halves]
    exact hrow
  refine hcost.trans ((mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans ?_)
  rw [show (q : ℝ)^B = exp (B * log q) by rw [Real.exp_nat_mul, Real.exp_log (by positivity)],
      ← Real.exp_add, one_div, inv_pow, ← Real.exp_log (show 0 < 4 * (Δ : ℝ)^2 by positivity),
      ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hhalf ha0,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg M)]

end SiteCoverage

section Counting

variable {V : Type*} {adj : V → V → Prop} {C D : Set V} {v x : V}
  {Δ : ℕ} {next : V → Fin Δ → V}

/-- The visited set of a walk specified by a port sequence. -/
def visit (next : V → Fin Δ → V) : V → List (Fin Δ) → Set V
  | a, [] => {a}
  | a, i :: tail => insert a (visit next (next a i) tail)

theorem visit_root (next : V → Fin Δ → V) (v : V) (w : List (Fin Δ)) :
    v ∈ visit next v w := by cases w <;> simp [visit]

/-- Insert an outward and a return step at a visited vertex. -/
theorem insert_excursion {w : List (Fin Δ)} {y : V} {i j : Fin Δ}
    (hx : x ∈ visit next v w) (hi : next x i = y) (hj : next y j = x) :
    ∃ w', w'.length = w.length + 2 ∧ visit next v w' = insert y (visit next v w) := by
  induction w generalizing v with
  | nil =>
    have hv : x = v := hx
    subst v
    refine ⟨[i,j], rfl, ?_⟩
    simp [visit, hi, hj]
  | cons k w ih =>
    rcases Set.mem_insert_iff.mp hx with heq | hm
    · subst v
      refine ⟨i :: j :: k :: w, rfl, ?_⟩
      simp [visit, hi, hj, Set.insert_comm]
    · obtain ⟨w', hl, he⟩ := ih hm
      exact ⟨k :: w', by simp [hl], by rw [visit, he, visit, Set.insert_comm]⟩

theorem Reach.exists_exit (h : Reach adj C v x) (hv : v ∈ D) (hx : x ∉ D) :
    ∃ a ∈ D, ∃ b ∈ C, b ∉ D ∧ adj a b := by
  induction h with
  | root _ => contradiction
  | @step a b _ edge hb ih =>
    by_cases ha : a ∈ D
    · exact ⟨a, ha, b, hb, hx, edge⟩
    · exact ih ha

variable [Finite V]

/-- Traverse a tree spanning k+1 vertices with two steps per edge. -/
theorem traverse (hsym : ∀ a b, adj a b → adj b a)
    (hport : ∀ a b, adj a b → ∃ i, next a i = b)
    (hv : v ∈ C) (hconn : ∀ a ∈ C, Reach adj C v a)
    (k : ℕ) (hk : k+1 ≤ C.ncard) :
    ∃ w, w.length = 2*k ∧ visit next v w ⊆ C ∧ (visit next v w).ncard = k+1 := by
  induction k with
  | zero => exact ⟨[], rfl, Set.singleton_subset_iff.mpr hv, by simp [visit]⟩
  | succ k ih =>
    obtain ⟨w, hw, hsub, hc⟩ := ih (by omega)
    have hmiss : ¬ C ⊆ visit next v w := fun hn => by
      have := Set.ncard_mono hn
      omega
    obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hmiss
    obtain ⟨a, ha, b, hb, hnew, he⟩ :=
      (hconn x hx).exists_exit (visit_root next v w) hout
    obtain ⟨i, hi⟩ := hport _ _ he
    obtain ⟨j, hj⟩ := hport _ _ (hsym _ _ he)
    obtain ⟨w', hl, hvisit⟩ := insert_excursion ha hi hj
    refine ⟨w', by omega, ?_, ?_⟩
    · rw [hvisit]
      exact Set.insert_subset hb hsub
    · rw [hvisit, Set.ncard_insert_of_notMem hnew, hc]

private theorem encode_word {w : List (Fin Δ)} {m : ℕ} (h : w.length = m) :
    ∃ f : Fin m → Fin Δ, List.ofFn f = w := by
  subst m
  exact ⟨w.get, w.ofFn_get⟩

/-- At most Δ^(2*k) connected sets of size k+1 contain a fixed vertex.
A port assignment lists each neighbor using one of Δ available labels.
It may repeat entries, so the degrees need not be equal. -/
theorem connected_count (hsym : ∀ a b, adj a b → adj b a)
    (hport : ∀ a b, adj a b → ∃ i, next a i = b)
    {k : ℕ} {S : Finset (Set V)}
    (hS : ∀ U ∈ S, v ∈ U ∧ (∀ a ∈ U, Reach adj U v a) ∧ U.ncard = k+1) :
    S.card ≤ Δ ^ (2*k) := by
  have hex (U : ↥S) : ∃ f : Fin (2*k) → Fin Δ, visit next v (List.ofFn f) = U.val := by
    obtain ⟨hv, hconn, hn⟩ := hS U.val U.property
    obtain ⟨w, hw, hsub, hc⟩ := traverse hsym hport hv hconn k hn.ge
    obtain ⟨f, hf⟩ := encode_word hw
    exact ⟨f, by rw [hf]; exact Set.eq_of_subset_of_ncard_le hsub (hn.trans hc.symm).le⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro U U' heq
    apply Subtype.ext
    rw [← hf U, ← hf U', heq]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

/-- Sum the component estimate of Appendix D for one size and one root. -/
theorem price_per_size (hsym : ∀ a b, adj a b → adj b a)
    (hport : ∀ a b, adj a b → ∃ i, next a i = b) (hΔ : 1 ≤ Δ)
    {k : ℕ} {S : Finset (Set V)} {cost : Set V → ℝ}
    (hS : ∀ U ∈ S, v ∈ U ∧ (∀ a ∈ U, Reach adj U v a) ∧ U.ncard = k+1)
    (hcost : ∀ U ∈ S, cost U ≤ (1 / (4 * (Δ : ℝ)^2)) ^ (k+1)) :
    ∑ U ∈ S, cost U ≤ (1/4 : ℝ) ^ (k+1) := by
  have hcount : (S.card : ℝ) ≤ (Δ : ℝ) ^ (2*(k+1)) := by
    exact_mod_cast (connected_count hsym hport hS).trans
      (Nat.pow_le_pow_right hΔ (show 2*k ≤ 2*(k+1) by omega))
  have hd : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  calc
    _ ≤ ∑ _U ∈ S, (1 / (4 * (Δ : ℝ)^2)) ^ (k+1) := Finset.sum_le_sum hcost
    _ = S.card * (1 / (4 * (Δ : ℝ)^2)) ^ (k+1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ : ℝ) ^ (2*(k+1)) * (1 / (4 * (Δ : ℝ)^2)) ^ (k+1) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [pow_mul, ← mul_pow]
      congr 1
      field_simp
      exact mul_comm _ _

/-- The factor 4^-r dominates the finite geometric tail, uniformly in its length. -/
theorem tail (r L : ℕ) :
    ∑ i ∈ Finset.range L, (1/4 : ℝ) ^ (r+i+1) ≤ (1/4 : ℝ)^r := by
  suffices ∑ i ∈ Finset.range L, (1/4 : ℝ) ^ (r+i+1) + (1/4 : ℝ)^(r+L) ≤
      (1/4 : ℝ)^r from (le_add_of_nonneg_right (by positivity)).trans this
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, pow_succ]
    linarith [show (0 : ℝ) ≤ (1/4 : ℝ)^(r+L) by positivity]

/-- Component estimate to circuit estimate. Regroup by root and size. The
window is finite, so the length L of the sum can be any valid size cutoff. -/
theorem sum_components (hsym : ∀ a b, adj a b → adj b a)
    (hport : ∀ a b, adj a b → ∃ i, next a i = b) (hΔ : 1 ≤ Δ)
    {r L : ℕ} {roots : Finset V} {families : V → ℕ → Finset (Set V)}
    {cost : V → Set V → ℝ}
    (hS : ∀ u ∈ roots, ∀ i ∈ Finset.range L, ∀ U ∈ families u i,
      u ∈ U ∧ (∀ a ∈ U, Reach adj U u a) ∧ U.ncard = r+i+1)
    (hcost : ∀ u ∈ roots, ∀ i ∈ Finset.range L, ∀ U ∈ families u i,
      cost u U ≤ (1 / (4 * (Δ : ℝ)^2)) ^ (r+i+1)) :
    ∑ u ∈ roots, ∑ i ∈ Finset.range L, ∑ U ∈ families u i, cost u U ≤
      roots.card * (1/4 : ℝ)^r := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u hu
  refine le_trans ?_ (tail r L)
  exact Finset.sum_le_sum fun i hi =>
    price_per_size hsym hport hΔ (hS u hu i hi) (hcost u hu i hi)

/-- The port encoding follows from the usual vertex-degree bound. -/
theorem ports_of_degree (hdeg : ∀ a, {b | adj a b}.ncard ≤ Δ) :
    ∃ next : V → Fin Δ → V, ∀ a b, adj a b → ∃ i, next a i = b := by
  classical
  have hex (a : V) : ∃ f : Fin Δ → V, ∀ b, adj a b → ∃ i, f i = b := by
    let N := {b | adj a b}
    have hcard : Nat.card N ≤ Δ := (Nat.card_coe_set_eq N).le.trans (hdeg a)
    let e := Fin.castLE hcard ∘ (Finite.equivFin N)
    have hinj : Function.Injective e :=
      (Fin.castLE_injective hcard).comp (Finite.equivFin N).injective
    refine ⟨Function.extend e Subtype.val (fun _ => a), ?_⟩
    intro b hb
    exact ⟨e ⟨b, hb⟩, hinj.extend_apply _ _ _⟩
  choose f hf using hex
  exact ⟨f, hf⟩

/-- Assemble the site-coverage bound for a single window. The first hypothesis
on families specifies the actual stopped components grouped by size. The
second encodes the open-site and latest-slab counts, the row estimate and
the Choi-to-row bound. These analytic hypotheses and the expansion bounding E
are the points at which this theorem needs the quantum argument. -/
theorem site_window {r L H b D W q : ℕ} {ν E : ℝ}
    {t : V → ℕ} {roots : Finset V} {families : V → ℕ → Finset (Set V)}
    {cost : V → Set V → ℝ}
    (hsym : ∀ a b, adj a b → adj b a)
    (hdeg : ∀ a, {b | adj a b}.ncard ≤ Δ)
    (hq : 1 ≤ q) (hΔ : 1 ≤ Δ) (hb : 0 < b) (hν : 0 < ν)
    (hH : ⌈8 * (b : ℝ) * 9^D / ν * (1 + log (4 * (Δ : ℝ)^2))⌉₊ ≤ H)
    (hS : ∀ u ∈ roots, ∀ i ∈ Finset.range L, ∀ U ∈ families u i,
      u ∈ U ∧ U.ncard = r+i+1 ∧ ∃ A j,
        cluster adj t u A j = U ∧ StopsAt adj t u A r (2 + 2 * W * log q) j)
    (hrow : ∀ u ∈ roots, ∀ i ∈ Finset.range L, ∀ U ∈ families u i, ∀ A j,
      cluster adj t u A j = U → StopsAt adj t u A r (2 + 2 * W * log q) j →
      ∃ (B K : ℕ) (row : ℝ), K ≤ (rim t j U).ncard ∧ B ≤ W * (rim t j U).ncard ∧
        row ≤ exp (-(ν * H / (2 * (b : ℝ) * 9^D)) * (U.ncard - (K : ℝ))) ∧
        cost u U ≤ (q : ℝ)^B * Real.sqrt row)
    (hexp : E ≤ ∑ u ∈ roots, ∑ i ∈ Finset.range L, ∑ U ∈ families u i, cost u U) :
    E ≤ roots.card * (1/4 : ℝ)^r := by
  obtain ⟨ports, hp⟩ := ports_of_degree hdeg
  refine hexp.trans (sum_components hsym hp hΔ ?_ ?_)
  · intro u hu i hi U hU
    obtain ⟨hroot, hm, A, j, heq, _⟩ := hS u hu i hi U hU
    refine ⟨hroot, ?_, hm⟩
    rw [← heq]
    exact fun _ h => Reach.restrict h
  · intro u hu i hi U hU
    obtain ⟨_, hm, A, j, heq, hs⟩ := hS u hu i hi U hU
    obtain ⟨B, K, row, hK, hB, hR, hc⟩ := hrow u hu i hi U hU A j heq hs
    have hk := hs.2.2.1
    unfold small at hk
    rw [heq] at hk
    rw [← hm]
    exact site_price hq hΔ hK hB hk (site_width hb hν hH) hR hc

end Counting

section Decay

variable {N n H m : ℕ} {ζ E : ℝ}

private theorem log_four : (3/4 : ℝ) ≤ log 4 := by
  convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 by norm_num) using 1
  norm_num

/-- Above the threshold the rounded window fits and yields the sharper rate.
E stands for the expected replacement error of the full circuit. -/
theorem late (hN : 1 ≤ N) (hH : 0 < H) (hz : 2 ≤ ζ)
    (hbound : ∀ r : ℕ, ζ * log (4 * (N : ℝ)) ≤ r →
      (4*r+1)*H ≤ m → E ≤ N * (1/4 : ℝ)^r)
    (hm : 8 * (H : ℝ) * ζ * log (4 * (N : ℝ)) ≤ m) :
    E ≤ N * exp (-((m : ℝ)/(8*H)) * log 4) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hz' : 0 < ζ := by linarith
  have hl : (3/4 : ℝ) ≤ log (4 * (N : ℝ)) :=
    log_four.trans (Real.log_le_log (by norm_num) (by linarith))
  have hm' : 10 * (H : ℝ) ≤ m := by
    refine le_trans ?_ hm
    rw [mul_assoc (8 * (H : ℝ))]
    have h := mul_le_mul hz hl (by norm_num) hz'.le
    nlinarith [mul_le_mul_of_nonneg_left h hh.le]
  let r := ⌈(m : ℝ)/(8*H)⌉₊
  have hr : (m : ℝ)/(8*H) ≤ r := Nat.le_ceil _
  have hr' : (r : ℝ) < (m : ℝ)/(8*H) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : ζ * log (4 * (N : ℝ)) ≤ r := by
    apply le_trans _ hr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hhi : (4*r+1)*H ≤ m := by
    have hu := (lt_div_iff₀ (show 0 < 8 * (H : ℝ) by positivity)).mp
      (show (r : ℝ) - 1 < (m : ℝ)/(8*H) by linarith)
    have h : (4 * (r : ℝ) + 1)*H ≤ m := by linarith
    exact_mod_cast h
  refine (hbound r hlo hhi).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    (1/4 : ℝ)^r = exp (-(r : ℝ) * log 4) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr)
      (by linarith [log_four]))

/-- Exponential envelope, including short circuits. The only analytic inputs are
the unit cap and the component sum bound for all windows that fit. -/
theorem envelope (hn : 2 ≤ n) (hN : 1 ≤ N) (hNn : N ≤ n) (hH : 0 < H) (hz : 2 ≤ ζ)
    (hcap : E ≤ 1) (hbound : ∀ r : ℕ, ζ * log (4 * (N : ℝ)) ≤ r →
      (4*r+1)*H ≤ m → E ≤ N * (1/4 : ℝ)^r) :
    E ≤ min 1 (n * exp (-(m : ℝ)/(24*H*ζ))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hz' : 0 < ζ := by linarith
  refine le_min hcap ?_
  by_cases hm : 8 * (H : ℝ) * ζ * log (4 * (N : ℝ)) ≤ m
  · refine (late hN hH hz hbound hm).trans
      (mul_le_mul hNn' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [neg_mul, neg_div, neg_le_neg_iff, ← mul_div_right_comm, div_le_div_iff₀
      (by positivity) (by positivity)]
    have hl := mul_le_mul hz log_four (by norm_num) hz'.le
    nlinarith [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (m : ℝ)*H by positivity), show (0 : ℝ) ≤ (m : ℝ)*H by positivity]
  · have hl : log (4 * (N : ℝ)) ≤ 3 * log n := by
      have hpow : 4 * (N : ℝ) ≤ (n : ℝ)^3 := by
        have hsq : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n)]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow
    apply hcap.trans
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul,
        ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
        div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8 * (H : ℝ) * ζ by positivity)]

/-- The site-coverage rate from two scale estimates. A bounds p times the
slab length, and B bounds ζ divided by H^D. The prefactor is explicit. -/
theorem site_rate {p A B : ℝ} {D : ℕ} (hp : 0 < p) (hH : 0 < H) (hz : 0 < ζ)
    (hA : H * p ≤ A) (hB : ζ ≤ B * (H : ℝ)^D) :
    p^(D+1) / (24 * B * A^(D+1)) ≤ 1 / (24 * (H : ℝ) * ζ) := by
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hb : 0 < B := pos_of_mul_pos_left (hz.trans_le hB) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ p^(D+1) * (24 * (H : ℝ) * (B * (H : ℝ)^D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)
    _ = 24 * B * ((H : ℝ)*p)^(D+1) := by rw [mul_pow, pow_succ (H : ℝ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA _) (by positivity)

/-- Finite gate laws. If the estimated error is bounded on every circuit by
one and satisfies the component bounds in expectation, the probability of
exceeding ε is at most δ past the stated depth. -/
theorem depth {Ω : Type*} [Fintype Ω] (P : Law Ω) (err : Ω → ℝ)
    (hn : 2 ≤ n) (hN : 1 ≤ N) (hNn : N ≤ n) (hH : 0 < H) (hz : 2 ≤ ζ)
    (herr : ∀ ω, err ω ∈ Set.Icc (0 : ℝ) 1)
    (hbound : ∀ r : ℕ, ζ * log (4 * (N : ℝ)) ≤ r →
      (4*r+1)*H ≤ m → avg P err ≤ N * (1/4 : ℝ)^r)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 24 * (H : ℝ) * ζ * log (n / (ε*δ)) ≤ m) :
    NoisyRCS.tail P err ε ≤ δ := by
  have hn' : 0 < n := by omega
  have hz' : 0 < ζ := by linarith
  have he := envelope hn hN hNn hH hz (avg_le P (fun ω => (herr ω).2)) hbound
  have ht := tail_le P (g := err) (f := err) (a := ε) (b := ε)
    (fun ω => (herr ω).1) (fun _ h => le_of_lt h)
  apply le_of_mul_le_mul_left _ hε
  refine ht.trans ((he.trans (min_le_right _ _)).trans ?_)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    mul_comm (ε*δ), ← div_le_iff₀ (by positivity),
    ← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    le_div_iff₀ (by positivity), mul_comm]
  exact hm

end Decay

end NoisyRCS.Diamond
