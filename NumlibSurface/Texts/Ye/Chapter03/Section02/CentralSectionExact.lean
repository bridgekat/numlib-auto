/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionTermination

/-!
# Ye, Section 3.2.3: Exact central sections (Algorithm 3.1)

Each iteration clips one unfinished right-hand side and takes the analytic
center of the resulting section. An unclipped cut decreases the maximum
log potential by at least $1-\beta$. A clipped cut finishes one inequality.
The exact recomputation is a specification by the unique center. Newton
iteration from the old center attains any positive proximity tolerance.
This is §3.2.3 of [ye1997interior].
-/

open Filter Matrix Set Bornology
open scoped Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The right-hand side and exact center maintained by Algorithm 3.1. -/
structure ExactCentralSectionState (A : Matrix m n ℝ) (target : n → ℝ) where
  rhs : n → ℝ
  center : m → ℝ
  target_le : target ≤ rhs
  exact_center : IsDualAnalyticCenter A rhs center

omit [DecidableEq n] in
private theorem exists_center_of_relaxed_section (A : Matrix m n ℝ) {target rhs : n → ℝ}
    (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) (hle : target ≤ rhs) :
    ∃ y, IsDualAnalyticCenter A rhs y := by
  obtain ⟨y, hy⟩ := hstrict
  have hy' : y ∈ strictAnalyticPolytope A rhs := fun i =>
    (hy i).trans_le (sub_le_sub_right (hle i) _)
  have hinj := Matrix.mulVec_injective_iff.mpr
    (linearIndependent_rows_of_bounded_strictAnalyticPolytope A ⟨y, hy⟩ hb)
  exact (existsUnique_dualAnalyticCenter
    (isCompact_analyticPolytope_of_bounded_strict A ⟨y, hy⟩ hb rhs)
    ⟨y, hy'⟩ hinj).exists

/-- Clip the selected constraint and take the unique center of the new section. -/
noncomputable def centralSectionExactUpdate (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target))
    {β : ℝ} (hβ : β ∈ Ioo 0 1) (q : ExactCentralSectionState A target)
    {i : n} (hi : target i < q.rhs i) : ExactCentralSectionState A target := by
  let rhs := centralSectionRightHandSide A target q.rhs q.center β i
  have hle : target ≤ rhs :=
    (centralSectionRightHandSide_bounds A q.exact_center.1 q.target_le hβ.2 hi).1
  let hcenter := exists_center_of_relaxed_section A hstrict hb hle
  exact ⟨rhs, hcenter.choose, hle, hcenter.choose_spec⟩

omit [Fintype n] [DecidableEq n] in
private theorem exactCentralSection_unfinished {target rhs : n → ℝ}
    (hle : target ≤ rhs) (hne : rhs ≠ target) : ∃ i, target i < rhs i := by
  by_contra! h
  exact hne (le_antisymm h hle)

/-- An outer step of the conceptual algorithm with arbitrary choice of an
unfinished inequality. A terminal state is fixed. -/
noncomputable def centralSectionExactStep (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q : ExactCentralSectionState A target) : ExactCentralSectionState A target := by
  classical
  exact if h : q.rhs = target then q else
    centralSectionExactUpdate A hstrict hb hβ q
      (exactCentralSection_unfinished q.target_le h).choose_spec

/-- **Algorithm 3.1** of [ye1997interior]. Iterate exact central-section
steps from an initial section with its analytic center. -/
noncomputable def algorithm_3_1 (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) (k : ℕ) : ExactCentralSectionState A target :=
  (centralSectionExactStep A hstrict hb hβ)^[k] q₀

/-- The run starts at the supplied section and center. -/
@[simp] theorem algorithm_3_1_zero (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) :
    algorithm_3_1 A hstrict hb hβ q₀ 0 = q₀ := rfl

/-- A nonterminal step has the prescribed clipped right-hand side. The
successor state carries its exact analytic center. -/
theorem algorithm_3_1_succ (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) (k : ℕ) :
    let q := algorithm_3_1 A hstrict hb hβ q₀ k
    let next := algorithm_3_1 A hstrict hb hβ q₀ (k + 1)
    (q.rhs = target ∧ next = q) ∨ ∃ i, target i < q.rhs i ∧
      next.rhs = centralSectionRightHandSide A target q.rhs q.center β i := by
  classical
  let q := algorithm_3_1 A hstrict hb hβ q₀ k
  let next := algorithm_3_1 A hstrict hb hβ q₀ (k + 1)
  have hstep : next = centralSectionExactStep A hstrict hb hβ q :=
    Function.iterate_succ_apply' _ _ _
  change (q.rhs = target ∧ next = q) ∨ ∃ i, target i < q.rhs i ∧
    next.rhs = centralSectionRightHandSide A target q.rhs q.center β i
  rw [hstep, centralSectionExactStep]
  split
  · rename_i h
    exact Or.inl ⟨h, rfl⟩
  · rename_i h
    exact Or.inr ⟨_, (exactCentralSection_unfinished q.target_le h).choose_spec, rfl⟩

/-- The right-hand sides along the exact run are coordinatewise nonincreasing. -/
theorem algorithm_3_1_rhs_antitone (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) :
    Antitone (fun k => (algorithm_3_1 A hstrict hb hβ q₀ k).rhs) := by
  apply antitone_nat_of_succ_le
  intro k
  let q := algorithm_3_1 A hstrict hb hβ q₀ k
  let next := algorithm_3_1 A hstrict hb hβ q₀ (k + 1)
  change next.rhs ≤ q.rhs
  rcases algorithm_3_1_succ A hstrict hb hβ q₀ k with ⟨_, hnext⟩ | ⟨i, hi, he⟩
  · exact (congrArg ExactCentralSectionState.rhs hnext).le
  · rw [show next.rhs = _ from he]
    exact (centralSectionRightHandSide_bounds A q.exact_center.1 q.target_le hβ.2 hi).2.1

/-- **Equations (3.11)–(3.12)** of [ye1997interior]. Every exact cut
strictly decreases the maximal potential, by at least $1-\beta$ when the
chosen constraint still exceeds its target after the cut. -/
theorem centralSectionExactCut_potential (A : Matrix m n ℝ)
    {target rhs : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A rhs y)
    (ht : target ≤ rhs) {β : ℝ} (hβ : β ∈ Ioo 0 1) {i : n} (hi : target i < rhs i)
    {y' : m → ℝ}
    (hy' : IsDualAnalyticCenter A (centralSectionRightHandSide A target rhs y β i) y') :
    let rhs' := centralSectionRightHandSide A target rhs y β i
    dualAnalyticMaxPotential A rhs' < dualAnalyticMaxPotential A rhs ∧
      (target i < rhs' i →
        dualAnalyticMaxPotential A rhs' ≤ dualAnalyticMaxPotential A rhs - (1 - β)) := by
  let rhs' := centralSectionRightHandSide A target rhs y β i
  let s := polytopeSlack A rhs y
  have hs : 0 < s i := hy.positive_slack i
  have h := dualAnalyticPotential_sub_le_rhs_change hy hy'.1
  change dualAnalyticPotential (polytopeSlack A rhs' y') - dualAnalyticPotential s ≤
    (fun j => (s j)⁻¹) ⬝ᵥ (rhs' - rhs) at h
  have hsum : (fun j => (s j)⁻¹) ⬝ᵥ (rhs' - rhs) = (rhs' i - rhs i) / s i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm]
    · intro j _ hji
      change (s j)⁻¹ * (rhs' j - rhs j) = 0
      rw [show rhs' j = rhs j from centralSectionRightHandSide_apply_ne A target rhs y β hji,
        sub_self, mul_zero]
    · simp
  rw [hsum] at h
  change dualAnalyticMaxPotential A rhs' < dualAnalyticMaxPotential A rhs ∧ _
  have hpot : dualAnalyticMaxPotential A rhs' - dualAnalyticMaxPotential A rhs ≤
      (rhs' i - rhs i) / s i := by
    rw [hy.dualAnalyticMaxPotential_eq, hy'.dualAnalyticMaxPotential_eq]
    exact h
  have hcut : rhs' i < rhs i :=
    (centralSectionRightHandSide_bounds A hy.1 ht hβ.2 hi).2.2
  refine ⟨sub_neg.mp (hpot.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hcut) hs)), ?_⟩
  intro hnot
  have htarget : target i < β * s i + (Aᵀ *ᵥ y) i := by
    have hh := hnot
    change target i < rhs' i at hh
    rw [show rhs' i = max (target i) (β * s i + (Aᵀ *ᵥ y) i) from
      centralSectionRightHandSide_apply_same A target rhs y β i] at hh
    exact (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
  have heq : rhs' i - rhs i = -(1 - β) * s i := by
    rw [show rhs' i = max (target i) (β * s i + (Aᵀ *ᵥ y) i) from
      centralSectionRightHandSide_apply_same A target rhs y β i, max_eq_right htarget.le]
    dsimp only [s, polytopeSlack, Pi.sub_apply]
    ring
  rw [heq, mul_div_cancel_right₀ _ hs.ne'] at hpot
  linarith only [hpot]

/-- Algorithm 3.1 reaches the target in at most
$n+\lceil\Delta/(1-\beta)\rceil_+$ outer steps. Here $\Delta$ is the excess
of the initial maximal potential over the target maximal potential. The
returned state has an exact analytic center of the target section. -/
theorem algorithm_3_1_terminates (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) :
    let Δ := dualAnalyticMaxPotential A q₀.rhs - dualAnalyticMaxPotential A target
    ∃ k ≤ ⌈Δ / (1 - β)⌉₊ + Fintype.card n,
      let q := algorithm_3_1 A hstrict hb hβ q₀ k
      q.rhs = target ∧ IsDualAnalyticCenter A target q.center := by
  classical
  let q := algorithm_3_1 A hstrict hb hβ q₀
  let V : ℕ → ℝ := fun k => dualAnalyticMaxPotential A (q k).rhs
  let Vt := dualAnalyticMaxPotential A target
  let δ := 1 - β
  let Δ := V 0 - Vt
  let K := ⌈Δ / δ⌉₊ + Fintype.card n
  let U (k : ℕ) := Finset.univ.filter (fun i => target i < (q k).rhs i)
  let score (k : ℕ) := V k + δ * ((U k).card : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hβ.2
  obtain ⟨yt, hyt⟩ := exists_center_of_relaxed_section A hstrict hb (le_refl target)
  have hstep (k : ℕ) (hk : (q k).rhs ≠ target) : score (k + 1) + δ ≤ score k := by
    obtain ⟨i, hi, he⟩ := (algorithm_3_1_succ A hstrict hb hβ q₀ k).resolve_left
      (fun h => hk h.1)
    have hmono : (q (k + 1)).rhs ≤ (q k).rhs := by
      rw [he]
      exact (centralSectionRightHandSide_bounds A (q k).exact_center.1 (q k).target_le
        hβ.2 hi).2.1
    have hsub : U (k + 1) ⊆ U k := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2.trans_le (hmono j)⟩
    have hi' : i ∈ U k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have ha := (q (k + 1)).exact_center
    rw [he] at ha
    have hpot := centralSectionExactCut_potential A (q k).exact_center (q k).target_le hβ hi ha
    by_cases hclip : (q (k + 1)).rhs i = target i
    · have hsub' : U (k + 1) ⊆ (U k).erase i := by
        intro j hj
        apply Finset.mem_erase.mpr
        refine ⟨?_, hsub hj⟩
        intro hij
        subst j
        exact (lt_irrefl _ ((Finset.mem_filter.mp hj).2.trans_eq hclip))
      have hcount := Nat.succ_le_of_lt
        ((Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem hi'))
      have hcast : ((U (k + 1)).card : ℝ) + 1 ≤ ((U k).card : ℝ) := by exact_mod_cast hcount
      have hweighted := mul_le_mul_of_nonneg_left hcast hδ.le
      have hpot' : V (k + 1) < V k := by
        change dualAnalyticMaxPotential A (q (k + 1)).rhs < _
        rw [show (q (k + 1)).rhs = _ from he]
        exact hpot.1
      dsimp only [score]
      linarith only [hweighted, hpot']
    · have hcount : ((U (k + 1)).card : ℝ) ≤ ((U k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hweighted := mul_le_mul_of_nonneg_left hcount hδ.le
      have hnot : target i <
          centralSectionRightHandSide A target (q k).rhs (q k).center β i i := by
        rw [← he]
        exact lt_of_le_of_ne ((q (k + 1)).target_le i) (Ne.symm hclip)
      have hpot' : V (k + 1) ≤ V k - δ := by
        change dualAnalyticMaxPotential A (q (k + 1)).rhs ≤ _
        rw [show (q (k + 1)).rhs = _ from he]
        exact hpot.2 hnot
      dsimp only [score]
      linarith only [hweighted, hpot']
  have hhit : ∃ k ≤ K, (q k).rhs = target := by
    by_contra! hnone
    have hdesc (k : ℕ) (hk : k ≤ K) : score k + (k : ℝ) * δ ≤ score 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkn := Nat.le_of_succ_le hk
        have hprev := ih hkn
        have hs := hstep k (hnone k hkn)
        push_cast
        linarith only [hs, hprev]
    obtain ⟨i, hi⟩ := exactCentralSection_unfinished (q K).target_le (hnone K le_rfl)
    have hilast : i ∈ U K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hcardK : (1 : ℝ) ≤ ((U K).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i, hilast⟩)
    have hcard₀ : ((U 0).card : ℝ) ≤ Fintype.card n := by
      exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ)
    have hlower : Vt ≤ V K :=
      dualAnalyticMaxPotential_le_of_le A (q K).target_le hyt (q K).exact_center
    have hweightedK := mul_le_mul_of_nonneg_left hcardK hδ.le
    have hweighted₀ := mul_le_mul_of_nonneg_left hcard₀ hδ.le
    have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil (Δ / δ))
    have hcast : (K : ℝ) = (⌈Δ / δ⌉₊ : ℝ) + Fintype.card n := by
      dsimp only [K]
      push_cast
      rfl
    have htel := hdesc K le_rfl
    rw [hcast] at htel
    dsimp only [score] at htel
    dsimp only [Δ] at hceil
    linarith only [hweightedK, hweighted₀, hlower, hceil, htel, hδ]
  obtain ⟨k, hk, he⟩ := hhit
  refine ⟨k, hk, he, ?_⟩
  have ha := (q k).exact_center
  rwa [he] at ha

/-- If the initial and target potentials are bounded by $n\log R$ and
$n\log r$ respectively, the outer step bound uses $n\log(R/r)$. -/
theorem algorithm_3_1_terminates_of_log_bounds (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) {β r R : ℝ} (hβ : β ∈ Ioo 0 1)
    (q₀ : ExactCentralSectionState A target) (hr : 0 < r) (hR : 0 < R)
    (h₀ : dualAnalyticMaxPotential A q₀.rhs ≤ Fintype.card n * Real.log R)
    (ht : (Fintype.card n : ℝ) * Real.log r ≤ dualAnalyticMaxPotential A target) :
    ∃ k ≤ ⌈(Fintype.card n : ℝ) * Real.log (R / r) / (1 - β)⌉₊ + Fintype.card n,
      let q := algorithm_3_1 A hstrict hb hβ q₀ k
      q.rhs = target ∧ IsDualAnalyticCenter A target q.center := by
  obtain ⟨k, hk, he⟩ := algorithm_3_1_terminates A hstrict hb hβ q₀
  refine ⟨k, hk.trans (Nat.add_le_add_right (Nat.ceil_mono ?_) _), he⟩
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hβ.2.le)
  rw [Real.log_div hR.ne' hr.ne', mul_sub]
  linarith only [h₀, ht]

/-- Section 3.2.3's initialization takes the center of the relaxed
right-hand side $max(c,mathbf 1)$. -/
noncomputable def algorithm_3_1_initialState (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) :
    ExactCentralSectionState A target := by
  let rhs : n → ℝ := fun i => max (target i) 1
  have hle : target ≤ rhs := fun i => le_max_left (target i) 1
  let hc := exists_center_of_relaxed_section A hstrict hb hle
  exact ⟨rhs, hc.choose, hle, hc.choose_spec⟩

variable [DecidableEq m]

/-- After an exact-center cut, the preceding center is strictly feasible
in the new section and has dual Newton proximity at most $1-\beta<1$. -/
theorem centralSectionExactCut_newton_warm_start (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {target rhs : n → ℝ} {y : m → ℝ}
    (hy : IsDualAnalyticCenter A rhs y) (ht : target ≤ rhs)
    {β : ℝ} (hβ : β ∈ Ioo 0 1) {i : n} (hi : target i < rhs i) :
    let rhs' := centralSectionRightHandSide A target rhs y β i
    y ∈ strictAnalyticPolytope A rhs' ∧
      dualCenterProximity A (polytopeSlack A rhs' y) ≤ 1 - β := by
  let rhs' := centralSectionRightHandSide A target rhs y β i
  let s := polytopeSlack A rhs y
  let x : n → ℝ := fun j => (s j)⁻¹
  have hs : ∀ j, 0 < s j := hy.positive_slack
  have hx : x ∈ primalAnalyticCone A :=
    ⟨(isDualAnalyticCenter_iff_mulVec_inv_eq_zero hs).mp hy, fun j => inv_pos.mpr (hs j)⟩
  have hc (j : n) : x j * s j = 1 := inv_mul_cancel₀ (hs j).ne'
  have hzero : primalDualCenterProximity x s ≤ 0 := by
    simp [primalDualCenterProximity, hc, Pi.zero_def]
  obtain ⟨hfeas, hsame, hlower, hupper⟩ :=
    centralSectionRightHandSide_slack_bounds A hy.1 ht hβ hi
  have hprox := primalDualCenterProximity_le_of_single_slack_change
    (fun j => (hx.2 j).le) hβ.2.le hzero i hsame hlower hupper
  refine ⟨hfeas, (dualCenterProximity_le_primalDualCenterProximity A hA hfeas hx.1).trans ?_⟩
  simpa only [zero_add, add_zero, mul_one] using hprox

/-- The Newton recomputation in Algorithm 3.1 can attain any positive
proximity tolerance in finitely many full steps from the old center. -/
theorem centralSectionExactCut_newton_accuracy (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {target rhs : n → ℝ} {y : m → ℝ}
    (hy : IsDualAnalyticCenter A rhs y) (ht : target ≤ rhs)
    {β ε : ℝ} (hβ : β ∈ Ioo 0 1) (hε : 0 < ε) {i : n} (hi : target i < rhs i) :
    let rhs' := centralSectionRightHandSide A target rhs y β i
    ∃ k : ℕ, let y' := dualAnalyticNewtonRun A rhs' y k
      y' ∈ strictAnalyticPolytope A rhs' ∧
        dualCenterProximity A (polytopeSlack A rhs' y') ≤ ε := by
  let rhs' := centralSectionRightHandSide A target rhs y β i
  obtain ⟨hfeas, hprox⟩ := centralSectionExactCut_newton_warm_start A hA hy ht hβ hi
  have hsmall : 1 - β < 1 := sub_lt_self _ hβ.1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hsmall
  obtain ⟨hstrict, hnew⟩ := dualAnalyticNewtonRun_proximity_le A hA hfeas
    (hprox.trans_lt hsmall) k
  refine ⟨k, hstrict, hnew.trans ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hprox _).trans
    ((pow_le_pow_of_le_one (sub_nonneg.mpr hβ.2.le) hsmall.le k.lt_two_pow_self.le).trans hk.le)

/-- Full dual Newton iterations started below unit proximity converge to
the exact analytic center. This gives the limiting interpretation of the
conceptual recomputation in Algorithm 3.1. -/
theorem dualAnalyticNewtonRun_tendsto_center (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c : n → ℝ} {y ya : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    (hinit : dualCenterProximity A (polytopeSlack A c y) < 1) :
    Tendsto (dualAnalyticNewtonRun A c y) atTop (𝓝 ya) := by
  let η := dualCenterProximity A (polytopeSlack A c y)
  let s (k : ℕ) := polytopeSlack A c (dualAnalyticNewtonRun A c y k)
  let sa := polytopeSlack A c ya
  let p (k : ℕ) := dualCenterProximity A (s k)
  have hη₀ : 0 ≤ η := norm_nonneg _
  have hrun (k : ℕ) : dualAnalyticNewtonRun A c y k ∈ strictAnalyticPolytope A c ∧
      p k ≤ η ^ (2 ^ k) := dualAnalyticNewtonRun_proximity_le A hA hy hinit k
  have hpk (k : ℕ) : p k < 1 := (hrun k).2.trans_lt
    (pow_lt_one₀ hη₀ hinit (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)))
  have hp : Tendsto p atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (hrun k).2.trans (pow_le_pow_of_le_one hη₀ hinit.le k.lt_two_pow_self.le))
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη₀ hinit)
  have hpfrac : Tendsto (fun k => p k / (1 - p k)) atTop (𝓝 0) := by
    simpa only [Pi.div_def, sub_zero, zero_div] using
      hp.div (tendsto_const_nhds.sub hp) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hs (k : ℕ) (i : n) : 0 < s k i := (hrun k).1 i
  have hsa (i : n) : 0 < sa i := hya.positive_slack i
  have hst : Tendsto s atTop (𝓝 sa) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hr : Tendsto (fun k => sa i / s k i - 1) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hpfrac
      let x := dualCenterPrimalFit A (s k)
      have hx : x ∈ primalAnalyticCone A :=
        ⟨dualCenterPrimalFit_mulVec_eq_zero A hA (hs k), dualCenterPrimalFit_pos A (hs k) (hpk k)⟩
      have hbound := (dualAnalyticCenter_relative_errors hx (hrun k).1 hya (hpk k)).1
      exact (PiLp.norm_apply_le (WithLp.toLp 2 (fun j => sa j / s k j - 1)) i).trans hbound
    have hratio : Tendsto (fun k => sa i / s k i) atTop (𝓝 1) := by
      simpa only [sub_add_cancel, zero_add] using hr.add_const (1 : ℝ)
    have hdiv := (tendsto_const_nhds (x := sa i)).div hratio one_ne_zero
    rw [div_one] at hdiv
    apply hdiv.congr
    intro k
    change sa i / (sa i / s k i) = s k i
    field_simp [(hsa i).ne', (hs k i).ne']
  let L := Aᵀ.mulVecLin
  obtain ⟨C, -, hanti⟩ := L.injective_iff_antilipschitz.mp (Matrix.mulVec_injective_iff.mpr hA)
  apply (hanti.isInducing L.continuous_of_finiteDimensional).tendsto_nhds_iff.mpr
  have h : Tendsto (fun k => c - s k) atTop (𝓝 (c - sa)) := tendsto_const_nhds.sub hst
  simpa only [s, sa, polytopeSlack, sub_sub_cancel, Function.comp_def, L, Matrix.mulVecLin_apply]
    using h

/-- After a conceptual cut, the Newton run converges to the exact center
chosen by the update. -/
theorem centralSectionExactUpdate_newton_tendsto (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target))
    {β : ℝ} (hβ : β ∈ Ioo 0 1) (q : ExactCentralSectionState A target)
    {i : n} (hi : target i < q.rhs i) :
    let q' := centralSectionExactUpdate A hstrict hb hβ q hi
    Tendsto (dualAnalyticNewtonRun A q'.rhs q.center) atTop (𝓝 q'.center) := by
  have hA := linearIndependent_rows_of_bounded_strictAnalyticPolytope A hstrict hb
  let q' := centralSectionExactUpdate A hstrict hb hβ q hi
  obtain ⟨hy, hprox⟩ :=
    centralSectionExactCut_newton_warm_start A hA q.exact_center q.target_le hβ hi
  exact dualAnalyticNewtonRun_tendsto_center A hA hy q'.exact_center
    (hprox.trans_lt (sub_lt_self _ hβ.1))

end Ye
