/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.ProductMeasure

/-!
# Adaptive sequences of independent trials

Let $(S, \nu)$ be a probability space and let $\omega = (\omega_k)_{k \in \mathbb{N}}$ have the
product law $\mu = \nu^{\otimes \mathbb{N}}$ on $S^{\mathbb{N}}$. An adaptive procedure uses the
seed $\omega_k$ at step $k$ in a way that may depend on $\omega_0, \dots, \omega_{k-1}$. Step $k$
fails on an event $B_k \subseteq S^{\mathbb{N}}$ that depends only on $\omega_0, \dots, \omega_k$.
If for every fixed past the set of seeds $\omega_k$ that make step $k$ fail has $\nu$-outer measure
at most $\delta$, then no step $k < K$ fails with probability at least $(1 - \delta)^K$:
$$(1 - \delta)^K \le \mu\Big(\bigcap_{k < K} B_k^{c}\Big).$$
This is the argument for the false certificates of the randomized minimum eigenvalue oracle in the
proof of Theorem 4 of [royer2020newton].

No measurability of the events $B_k$ is assumed. The right-hand side is then the outer measure of
the good event, and for measurable $B_k$ it is the usual probability.

## Main definitions

* `ProbabilityTheory.seqCons`: the sequence $(x, \omega_0, \omega_1, \dots)$ obtained by
  prepending $x$ to $\omega$.

## Main results

* `ProbabilityTheory.measurePreserving_seqCons`: prepending a coordinate maps
  $\nu \otimes \mu$ to $\mu$.
* `ProbabilityTheory.measure_add_pow_le_one_of_subset_biUnion`: every measurable subset $Z$ of the
  bad event $\bigcup_{k < K} B_k$ has $\mu(Z) + (1 - \delta)^K \le 1$.
* `ProbabilityTheory.measure_iInter_compl_ge_pow`: the good event has outer measure at least
  $(1 - \delta)^K$.
* `ProbabilityTheory.measure_le_one_sub_pow_of_subset_biUnion`,
  `ProbabilityTheory.measure_biUnion_le_one_sub_pow`: a measurable subset of the bad event, and the
  bad event itself when the $B_k$ are measurable, has probability at most $1 - (1 - \delta)^K$.
* `ProbabilityTheory.measureReal_iInter_compl_ge_pow`: the same bound for a real
  $\delta \in [0, 1]$ and real-valued measures.

## Proof outline

It suffices to show $\mu(Z) \le 1 - (1 - \delta)^K$ for every measurable
$Z \subseteq \bigcup_{k < K} B_k$, and to apply this to the complement of a measurable hull of the
good event. The proof is by induction on $K$ and peels off the *first* coordinate. Since $\mu$ is
the image of $\nu \otimes \mu$ under prepending a coordinate, $\mu(Z) = \int \mu(Z_s)\,d\nu(s)$
with measurable sections $Z_s = \{\omega' \mid (s, \omega'_0, \omega'_1, \dots) \in Z\}$. The set
$C_0$ of first seeds on which step $0$ fails has outer measure at most $\delta$. For $s$ outside a
measurable hull of $C_0$, the section $Z_s$ lies in the union of the shifted events
$\{\omega' \mid (s, \omega'_0, \omega'_1, \dots) \in B_{k+1}\}$, $k < K - 1$, which satisfy the
same hypotheses, so the induction hypothesis gives $\mu(Z_s) \le 1 - (1 - \delta)^{K-1}$.
Integrating over $s$ gives the bound for $K$. Peeling off the *last* coordinate instead would need
an upper bound on the outer measure of the bad event of the first steps, which is not available
without measurability.

## Implementation notes

* The product measure is `MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ ν)`. The measure of a set
  that may be non-measurable is its outer measure, as for every `MeasureTheory.Measure`.
* The tolerance $\delta$ is an extended nonnegative real and $1 - \delta$ is truncated
  subtraction, so no hypothesis $\delta \le 1$ is needed.
* The sequence $\omega$ with its $k$-th term replaced by $s$ is `Function.update ω k s`.
* An upper bound on the outer measure of the bad event $\bigcup_{k < K} B_k$ cannot be proved in
  this generality: under the continuum hypothesis a Sierpiński set in $S^2$ has null sections and
  full outer measure.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {S : Type*}

/-! ### Prepending a term to a sequence -/

/-- The sequence $(x, \omega_0, \omega_1, \dots)$ obtained by prepending $x$ to the sequence
$\omega$. -/
def seqCons (x : S) (ω : ℕ → S) : ℕ → S
  | 0 => x
  | n + 1 => ω n

/-- The first term of the prepended sequence is the prepended term. -/
@[simp]
theorem seqCons_zero (x : S) (ω : ℕ → S) : seqCons x ω 0 = x := rfl

/-- The term $n + 1$ of the prepended sequence is the term $n$ of the original sequence. -/
@[simp]
theorem seqCons_succ (x : S) (ω : ℕ → S) (n : ℕ) : seqCons x ω (n + 1) = ω n := rfl

/-- Updating a term of $\omega$ and then prepending $x$ is updating the next term of the
prepended sequence. -/
theorem seqCons_update (x : S) (ω : ℕ → S) (k : ℕ) (s : S) :
    seqCons x (Function.update ω k s) = Function.update (seqCons x ω) (k + 1) s := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [Function.update_apply]

/-- Updating the first term of a prepended sequence replaces the prepended term. -/
@[simp]
theorem update_seqCons_zero (x : S) (ω : ℕ → S) (s : S) :
    Function.update (seqCons x ω) 0 s = seqCons s ω := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

variable [MeasurableSpace S]

/-- Prepending a term, as a map $S \times S^{\mathbb{N}} \to S^{\mathbb{N}}$, is measurable. -/
@[fun_prop]
theorem measurable_seqCons : Measurable (fun p : S × (ℕ → S) ↦ seqCons p.1 p.2) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- Let $\nu$ be a probability measure on $S$ and $\mu = \nu^{\otimes \mathbb{N}}$ the product
measure on $S^{\mathbb{N}}$. Prepending a term, $(x, \omega) \mapsto (x, \omega_0, \omega_1,
\dots)$, maps $\nu \otimes \mu$ to $\mu$. -/
theorem measurePreserving_seqCons (ν : Measure S) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : S × (ℕ → S) ↦ seqCons p.1 p.2)
      (ν.prod (Measure.infinitePi fun _ ↦ ν)) (Measure.infinitePi fun _ ↦ ν) where
  measurable := measurable_seqCons
  map_eq := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    classical
    obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, i < N + 1 :=
      ⟨s.sup id, fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    set t' : ℕ → Set S := fun i ↦ if i ∈ s then t i else univ with ht'_def
    have ht' : ∀ i, MeasurableSet (t' i) := fun i ↦ by
      by_cases h : i ∈ s <;> simp [t', h, ht i]
    have hpi : Set.pi (↑s) t = Set.pi ↑(Finset.range (N + 1)) t' := by
      ext ω
      simp only [mem_pi, Finset.mem_coe, Finset.mem_range, t']
      constructor
      · intro h i _
        split_ifs with hi
        exacts [h i hi, trivial]
      · intro h i hi
        simpa [hi] using h i (hN i hi)
    have hprod : ∏ i ∈ s, ν (t i) = ∏ i ∈ Finset.range (N + 1), ν (t' i) := by
      simp only [t', apply_ite ν, measure_univ, Finset.prod_ite_mem]
      congr 1
      ext i
      simpa using fun hi ↦ hN i hi
    have hpre : (fun p : S × (ℕ → S) ↦ seqCons p.1 p.2) ⁻¹' Set.pi ↑(Finset.range (N + 1)) t' =
        t' 0 ×ˢ Set.pi ↑(Finset.range N) (fun i ↦ t' (i + 1)) := by
      ext ⟨x, ω⟩
      simp only [mem_preimage, mem_pi, mem_prod, Finset.coe_range, mem_Iio,
        Nat.forall_lt_succ_left, seqCons_zero, seqCons_succ]
    rw [hpi, hprod, Measure.map_apply measurable_seqCons
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ht' i), hpre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ ↦ ht' (i + 1)), Finset.prod_range_succ', mul_comm]

/-! ### Adaptive trials -/

variable {ν : Measure S} [IsProbabilityMeasure ν] {δ : ℝ≥0∞} {B : ℕ → Set (ℕ → S)} {K : ℕ}

/-- Let $\nu$ be a probability measure on $S$, $\mu = \nu^{\otimes \mathbb{N}}$, $\delta \in
[0, \infty]$ and $K \in \mathbb{N}$. Let $B_k \subseteq S^{\mathbb{N}}$ for $k < K$ depend only on
the coordinates $\le k$, and let every section $\{s \mid \omega[k \mapsto s] \in B_k\}$ have
$\nu$-outer measure at most $\delta$. Then every measurable $Z \subseteq \bigcup_{k < K} B_k$ has
$\mu(Z) + (1 - \delta)^K \le 1$ (with truncated subtraction). -/
theorem measure_add_pow_le_one_of_subset_biUnion
    (hB : ∀ k < K, ∀ ω ω' : ℕ → S, (∀ i ≤ k, ω i = ω' i) → ω ∈ B k → ω' ∈ B k)
    (hδ : ∀ k < K, ∀ ω : ℕ → S, ν {s | Function.update ω k s ∈ B k} ≤ δ)
    {Z : Set (ℕ → S)} (hZ : MeasurableSet Z) (hZB : Z ⊆ ⋃ k < K, B k) :
    Measure.infinitePi (fun _ ↦ ν) Z + (1 - δ) ^ K ≤ 1 := by
  induction K generalizing B Z with
  | zero =>
    have : Z = ∅ := by simpa using hZB
    simp [this]
  | succ K ih =>
    set μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
    -- The first seeds on which step `0` fails.
    set C : Set S := {x | ∃ ω, seqCons x ω ∈ B 0}
    have hC : ν C ≤ δ := by
      rcases C.eq_empty_or_nonempty with h | ⟨x₀, ω₀, -⟩
      · simp [h]
      · refine (measure_mono fun x hx ↦ ?_).trans (hδ 0 K.succ_pos (seqCons x₀ ω₀))
        obtain ⟨ω, hω⟩ := hx
        change Function.update (seqCons x₀ ω₀) 0 x ∈ B 0
        rw [update_seqCons_zero]
        refine hB 0 K.succ_pos _ _ (fun i hi ↦ ?_) hω
        obtain rfl := Nat.le_zero.1 hi
        rfl
    set T := toMeasurable ν C
    have hT : MeasurableSet T := measurableSet_toMeasurable ν C
    have hνT : ν T ≤ δ := by rwa [measure_toMeasurable]
    set a := (1 - δ) ^ K
    have ha : a ≤ 1 := pow_le_one₀ (zero_le) tsub_le_self
    -- Outside `T`, the sections of `Z` satisfy the hypotheses for the shifted events.
    have hsec : ∀ x ∉ T,
        μ (Prod.mk x ⁻¹' ((fun p : S × (ℕ → S) ↦ seqCons p.1 p.2) ⁻¹' Z)) ≤ 1 - a := by
      intro x hx
      have hxC : x ∉ C := fun h ↦ hx (subset_toMeasurable ν C h)
      refine ENNReal.le_sub_of_add_le_right (by finiteness)
        (ih (B := fun k ↦ {ω | seqCons x ω ∈ B (k + 1)}) ?_ ?_
          ((hZ.preimage measurable_seqCons).preimage measurable_prodMk_left) ?_)
      · intro k hk ω ω' h hω
        refine hB (k + 1) (by omega) _ _ (fun i hi ↦ ?_) hω
        cases i with
        | zero => rfl
        | succ i => exact h i (by omega)
      · intro k hk ω
        simp only [mem_ofPred_eq, seqCons_update]
        exact hδ (k + 1) (by omega) (seqCons x ω)
      · intro ω hω
        obtain ⟨k, hk, hkB⟩ := mem_iUnion₂.1 (hZB hω)
        cases k with
        | zero => exact absurd ⟨ω, hkB⟩ hxC
        | succ k => exact mem_iUnion₂.2 ⟨k, by omega, hkB⟩
    have hcompl : 1 - δ ≤ ν Tᶜ := by
      rw [prob_compl_eq_one_sub hT]
      exact tsub_le_tsub_left hνT 1
    calc μ Z + (1 - δ) ^ (K + 1)
        = ∫⁻ x in T, μ (Prod.mk x ⁻¹' ((fun p : S × (ℕ → S) ↦ seqCons p.1 p.2) ⁻¹' Z)) ∂ν +
            ∫⁻ x in Tᶜ, μ (Prod.mk x ⁻¹' ((fun p : S × (ℕ → S) ↦ seqCons p.1 p.2) ⁻¹' Z)) ∂ν +
            a * (1 - δ) := by
          rw [lintegral_add_compl _ hT, ← Measure.prod_apply (hZ.preimage measurable_seqCons),
            (measurePreserving_seqCons ν).measure_preimage hZ.nullMeasurableSet, pow_succ]
      _ ≤ ∫⁻ _ in T, 1 ∂ν + ∫⁻ _ in Tᶜ, (1 - a) ∂ν + a * ν Tᶜ := by
          gcongr ?_ + ?_ + ?_
          · exact setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one
          · exact setLIntegral_mono measurable_const hsec
          · exact mul_le_mul_right hcompl a
      _ = ν T + ν Tᶜ := by
          rw [setLIntegral_one, setLIntegral_const, add_assoc, ← add_mul, tsub_add_cancel_of_le ha,
            one_mul]
      _ = 1 := by rw [measure_add_measure_compl hT, measure_univ]

/-- **Adaptive independent trials.** Let $\nu$ be a probability measure on $S$, let
$\mu = \nu^{\otimes \mathbb{N}}$ be the product measure on $S^{\mathbb{N}}$, let
$\delta \in [0, \infty]$ and $K \in \mathbb{N}$, and let $B_k \subseteq S^{\mathbb{N}}$ for
$k \in \mathbb{N}$. Assume for every $k < K$:

* $B_k$ depends only on the coordinates $\le k$: if $\omega_i = \omega'_i$ for all $i \le k$ and
  $\omega \in B_k$, then $\omega' \in B_k$;
* for every $\omega \in S^{\mathbb{N}}$, the set of $s \in S$ such that the sequence $\omega$ with
  its $k$-th term replaced by $s$ lies in $B_k$ has $\nu$-outer measure at most $\delta$.

Then
$$(1 - \delta)^K \le \mu\Big(\bigcap_{k < K} B_k^{c}\Big),$$
where $1 - \delta$ is truncated at $0$ and the right-hand side is the outer measure. No
measurability of the $B_k$ is assumed. This is the disjunction argument in the proof of Theorem 4
of [royer2020newton].

The measure $\mu$ is `MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ ν)`, and the sequence with its
$k$-th term replaced by $s$ is `Function.update ω k s`. The proof applies
`ProbabilityTheory.measure_add_pow_le_one_of_subset_biUnion` to the complement of
`MeasureTheory.toMeasurable` of the good event. -/
theorem measure_iInter_compl_ge_pow
    (hB : ∀ k < K, ∀ ω ω' : ℕ → S, (∀ i ≤ k, ω i = ω' i) → ω ∈ B k → ω' ∈ B k)
    (hδ : ∀ k < K, ∀ ω : ℕ → S, ν {s | Function.update ω k s ∈ B k} ≤ δ) :
    (1 - δ) ^ K ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) (⋂ k < K, (B k)ᶜ) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  set G := ⋂ k < K, (B k)ᶜ
  have hZ : MeasurableSet (toMeasurable μ G)ᶜ := (measurableSet_toMeasurable μ G).compl
  have hZB : (toMeasurable μ G)ᶜ ⊆ ⋃ k < K, B k := by
    intro ω hω
    by_contra h
    refine hω (subset_toMeasurable μ G ?_)
    simpa [G] using h
  have key := measure_add_pow_le_one_of_subset_biUnion hB hδ hZ hZB
  rw [← measure_toMeasurable G, ← compl_compl (toMeasurable μ G), prob_compl_eq_one_sub hZ]
  exact ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) key

/-- Under the hypotheses of `ProbabilityTheory.measure_iInter_compl_ge_pow`, every measurable
subset $Z$ of the bad event $\bigcup_{k < K} B_k$ has
$$\mu(Z) \le 1 - (1 - \delta)^K,$$
with truncated subtraction. -/
theorem measure_le_one_sub_pow_of_subset_biUnion
    (hB : ∀ k < K, ∀ ω ω' : ℕ → S, (∀ i ≤ k, ω i = ω' i) → ω ∈ B k → ω' ∈ B k)
    (hδ : ∀ k < K, ∀ ω : ℕ → S, ν {s | Function.update ω k s ∈ B k} ≤ δ)
    {Z : Set (ℕ → S)} (hZ : MeasurableSet Z) (hZB : Z ⊆ ⋃ k < K, B k) :
    Measure.infinitePi (fun _ ↦ ν) Z ≤ 1 - (1 - δ) ^ K :=
  ENNReal.le_sub_of_add_le_right (by finiteness)
    (measure_add_pow_le_one_of_subset_biUnion hB hδ hZ hZB)

/-- Under the hypotheses of `ProbabilityTheory.measure_iInter_compl_ge_pow`, if moreover the
events $B_k$, $k < K$, are measurable, then some step $k < K$ fails with probability at most
$1 - (1 - \delta)^K$:
$$\mu\Big(\bigcup_{k < K} B_k\Big) \le 1 - (1 - \delta)^K.$$
-/
theorem measure_biUnion_le_one_sub_pow
    (hB : ∀ k < K, ∀ ω ω' : ℕ → S, (∀ i ≤ k, ω i = ω' i) → ω ∈ B k → ω' ∈ B k)
    (hδ : ∀ k < K, ∀ ω : ℕ → S, ν {s | Function.update ω k s ∈ B k} ≤ δ)
    (hBm : ∀ k < K, MeasurableSet (B k)) :
    Measure.infinitePi (fun _ ↦ ν) (⋃ k < K, B k) ≤ 1 - (1 - δ) ^ K :=
  measure_le_one_sub_pow_of_subset_biUnion hB hδ
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ hBm k hk) subset_rfl

/-- The bound of `ProbabilityTheory.measure_iInter_compl_ge_pow` in real numbers: let
$0 \le \delta \le 1$, let $B_k$ depend only on the coordinates $\le k$, and let every section
$\{s \mid \omega[k \mapsto s] \in B_k\}$ have real-valued $\nu$-outer measure at most $\delta$ for
$k < K$. Then the good event $\bigcap_{k < K} B_k^c$ has real-valued $\mu$-outer measure at least
$(1 - \delta)^K$. -/
theorem measureReal_iInter_compl_ge_pow {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hB : ∀ k < K, ∀ ω ω' : ℕ → S, (∀ i ≤ k, ω i = ω' i) → ω ∈ B k → ω' ∈ B k)
    (hδ : ∀ k < K, ∀ ω : ℕ → S, ν.real {s | Function.update ω k s ∈ B k} ≤ δ) :
    (1 - δ) ^ K ≤ (Measure.infinitePi (fun _ : ℕ ↦ ν)).real (⋂ k < K, (B k)ᶜ) := by
  have h := measure_iInter_compl_ge_pow (δ := ENNReal.ofReal δ) hB fun k hk ω ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ₀).2 (hδ k hk ω)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ₀, ← ENNReal.ofReal_pow (by linarith)] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

end ProbabilityTheory
