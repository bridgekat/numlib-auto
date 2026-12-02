/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.HighOrder.AdaptiveRegularization
import Numlib.Optimization.ModelBased.HighOrderStep

/-!
# The adaptive-regularization method ARqpC for composite problems

The method ARqpC of [cartis2022evaluation] (§14.1, Algorithm 14.1.1) minimizes $w = f + h \circ c$,
where $f : E \to \mathbb{R}$ and $c : E \to F$ are smooth and $h : F \to \mathbb{R}$ is Lipschitz
continuous and possibly nonsmooth, over a feasible set $X$. The case $X = E$ is ARqpC, and a closed
$X$ gives the variant ARqpC-SC of §14.2. At the iterate $x_k$ with weight $\sigma_k$ the method uses
the composite model
$$\hat m_k(s) = T_{f,p}(x_k, s) + h\bigl(T_{c,p}(x_k, s)\bigr) + \frac{\sigma_k}{(p+1)!}
  \|s\|^{p+1}$$
of (14.1.11), which keeps $h$ exactly. ARqpC is the generic ARqp run `Optimization.IsARqpRun` for
the objective $w$ with the composite model data `Optimization.arqpcData`. Its Step 2 is computed by
the detailed Step 2 of Algorithm 14.1.2: an abstract procedure for the model $\hat m_k$ and its
decrements (14.1.14), which halves the radius of an order $j$ in a set $J$ of orders. In the source,
$J$ contains the orders $j \ge 2$, and also $j = 1$ if $h$ or $X$ is not convex.

## Main definitions

* `Optimization.arqpcData`, `Optimization.arqpcStop`: the model data and the termination test.
* `Optimization.IsARqpCDetailedStep`: the outputs of the detailed Step 2.
* `Optimization.compositeHalvingSet`: the orders at which the detailed Step 2 of the source halves
  the radii.
* `Optimization.IsARqpCRun`: the runs of ARqpC, which are ARqp runs with composite data whose Step 2
  is the detailed Step 2.

## Main results

* `Optimization.exists_isARqpCDetailedStep`: Lemma 14.1.3, in finite dimension the detailed Step 2
  has an output whose radii satisfy a lower bound at the halved orders and are $1$ at the other
  orders.
* `Optimization.IsARqpCDetailedStep.exists_arqpStep`: the outputs of the detailed Step 2 satisfy the
  Step-2 conditions of the run.
* `Optimization.exists_isARqpRun_composite`, `Optimization.exists_isARqpCRun`: ARqpC runs exist on
  every closed feasible set, for any $f$ and $c$ and any Lipschitz, subadditive $h$ with $h(0) = 0$.
  No smoothness is needed.
* `Optimization.isARqpCDetailedStep_of_isMinOn`: for $q = 1$ and convex $h$ and $X$, global
  minimizers of the model are outputs of the detailed Step 2.

## Implementation notes

* The detailed Step 2 is the transition system `Optimization.DetailedStepTrans`, and its outputs are
  `Optimization.IsDetailedStepOutput`. The halving set $J$ is a parameter of the run; the set of the
  source is `Optimization.compositeHalvingSet h X`.
* Lipschitz continuity of $h$ with constant $L_h$ is `Optimization.HasLipschitzConst h Lh`, which
  includes $L_h \ge 0$. Subadditivity $h(a + b) \le h(a) + h(b)$ is `Optimization.IsSubadditive h`.
-/

open Set Metric
open scoped Nat

namespace Optimization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

/-- The model data of ARqpC at iteration $k$, as in (14.1.10)–(14.1.15) of [cartis2022evaluation]:
the generalized Taylor decrements of $w = f + h \circ c$ at $x_k$, the composite model
$\hat m_k$ of (14.1.11), its decrements (14.1.14), and the predicted decrease
$\Delta T_{w,p}(x_k, \cdot)$.

It is `Optimization.ARqpData.ofComposite` for the Taylor series of $f$ and $c$ at $x_k$ and the
weight $\sigma_k$. -/
noncomputable abbrev arqpcData (f : E → ℝ) (c : E → F) (h : F → ℝ) (p : ℕ) (x : ℕ → E)
    (σ : ℕ → ℝ) (k : ℕ) : ARqpData E :=
  ARqpData.ofComposite (ftaylorSeries ℝ f (x k)) (ftaylorSeries ℝ c (x k)) h p (σ k)

/-- The termination test of ARqpC at iteration $k$: the Step-1 test holds, or the Step-2 test
$\hat m_k(s_k) = \hat m_k(0)$ holds. -/
abbrev arqpcStop (f : E → ℝ) (c : E → F) (h : F → ℝ) (P : ARqpParams) (p q : ℕ) (ε : ℕ → ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (d : ℕ → ℕ → E) (k : ℕ) : Prop :=
  IsARRun.Stop (arqpStop₁ P q ε (arqpcData f c h p x σ) δ d)
    (arqpStop₂ (arqpcData f c h p x σ) s) k

/-- The outputs of the detailed Step 2 of ARqpC, Algorithm 14.1.2 of [cartis2022evaluation]. At the
iterate $x$ with weight $\sigma$, a step $s$ with radii $\delta^s$ is an **output** if some
execution of the abstract detailed Step 2 returns $(s, \delta^s)$. The procedure works with the
composite model $\hat m$, the feasible steps $\{s \mid x + s \in X\}$, the displacements
$\{d \mid x + s + d \in X\}$ at a trial step $s$, the model decrements (14.1.14), and the
halving set $J$.

The abstract procedure is `Optimization.IsDetailedStepOutput`. An execution starts with some
$\mu_0 \in (0, 1]$ and all radii equal to $1$. -/
abbrev IsARqpCDetailedStep (f : E → ℝ) (c : E → F) (h : F → ℝ) (X : Set E) (p q : ℕ)
    (P : ARqpParams) (ε : ℕ → ℝ) (J : Set ℕ) (σ : ℝ) (x s : E) (δs : ℕ → ℝ) : Prop :=
  IsDetailedStepOutput
    (compositeRegularizedModel (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ)
    {s | x + s ∈ X} (fun s => {d | x + s + d ∈ X})
    (fun j s d => compositeModelDecrement (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ j s d)
    q P.ς P.θ ε J s δs

/-- The orders at which the detailed Step 2 of ARqpC halves the radius, Step 2.4.3 of Algorithm
14.1.2 of [cartis2022evaluation]: the set
$$\{j \in \mathbb{N} \mid j \ge 2, \text{ or } h \text{ is not convex, or } X \text{ is not
  convex}\}.$$
-/
def compositeHalvingSet (h : F → ℝ) (X : Set E) : Set ℕ :=
  {j | 2 ≤ j ∨ ¬ (ConvexOn ℝ univ h ∧ Convex ℝ X)}

/-- **A run of ARqpC**, Algorithm 14.1.1 of [cartis2022evaluation] with Step 2 computed by Algorithm
14.1.2; with a feasible set $X$ it is the variant ARqpC-SC of §14.2. Let $w = f + h \circ c$,
let $P$ be the constants, and let $J$ be a halving set. The sequences form a **run** if

* the orders satisfy $1 \le q \le p$, and $\varepsilon_j \in (0, 1]$ and
  $\delta_{0,j} \in (0, 1]$ for $j = 1, \ldots, q$;
* they form an ARqp run (`Optimization.IsARqpRun`) for $w$ with the composite model data
  `Optimization.arqpcData`: Step 1 is (14.1.10), Step 2 is (14.1.12)–(14.1.13), and Steps 3–4
  are (14.1.15)–(14.1.16);
* at every reached iteration at which the Step-1 test fails, the Step-2 pair $(s_k, \delta^s_k)$
  is an output of the detailed Step 2 (`Optimization.IsARqpCDetailedStep`).

The halving set of the source is `Optimization.compositeHalvingSet h X`. -/
structure IsARqpCRun (f : E → ℝ) (c : E → F) (h : F → ℝ) (X : Set E) (p q : ℕ) (P : ARqpParams)
    (J : Set ℕ) (ε δ₀ : ℕ → ℝ) (x s : ℕ → E) (σ : ℕ → ℝ) (δ δs : ℕ → ℕ → ℝ)
    (d dm : ℕ → ℕ → E) : Prop where
  /-- The order sought is at least one: $q \ge 1$. -/
  one_le_q : 1 ≤ q
  /-- The order sought is at most the model order: $q \le p$. -/
  q_le_p : q ≤ p
  /-- The accuracies satisfy $\varepsilon_j \in (0, 1]$ for $j = 1, \ldots, q$. -/
  ε_mem : ∀ j ∈ Finset.Icc 1 q, ε j ∈ Ioc 0 1
  /-- The initial radii satisfy $\delta_{0,j} \in (0, 1]$ for $j = 1, \ldots, q$. -/
  δ₀_mem : ∀ j ∈ Finset.Icc 1 q, δ₀ j ∈ Ioc 0 1
  /-- Steps 1–4: the sequences form an ARqp run with the composite model data. -/
  run : IsARqpRun (fun y => f y + h (c y)) X P q ε δ₀ (arqpcData f c h p x σ) x s σ δ δs d dm
  /-- Step 2 is computed by the detailed Step 2: at every reached iteration at which the Step-1 test
  fails, $(s_k, \delta^s_k)$ is an output of the detailed Step 2. -/
  detailed : ∀ k, (∀ i < k, ¬ arqpcStop f c h P p q ε x s σ δ d i) →
    ¬ arqpStop₁ P q ε (arqpcData f c h p x σ) δ d k →
    IsARqpCDetailedStep f c h X p q P ε J (σ k) (x k) (s k) (δs k)

variable {f : E → ℝ} {c : E → F} {h : F → ℝ} {X : Set E} {ε : ℕ → ℝ} {Lh : ℝ}

section HalvingSet

variable {j q : ℕ}

/-- An order $j$ lies in the halving set if and only if $j \ge 2$, or $h$ and $X$ are not both
convex. -/
theorem mem_compositeHalvingSet :
    j ∈ compositeHalvingSet h X ↔ 2 ≤ j ∨ ¬ (ConvexOn ℝ univ h ∧ Convex ℝ X) := Iff.rfl

/-- Every order $j \ge 2$ lies in the halving set. -/
theorem mem_compositeHalvingSet_of_two_le (hj : 2 ≤ j) : j ∈ compositeHalvingSet h X :=
  Or.inl hj

/-- If $h$ and $X$ are not both convex, then every order lies in the halving set. -/
theorem mem_compositeHalvingSet_of_not_convex (hn : ¬ (ConvexOn ℝ univ h ∧ Convex ℝ X)) :
    j ∈ compositeHalvingSet h X :=
  Or.inr hn

/-- If $h$ is convex on $F$ and $X$ is convex, then the order $1$ is not in the halving set, so the
first-order radius is never halved. -/
theorem one_notMem_compositeHalvingSet (hh : ConvexOn ℝ univ h) (hX : Convex ℝ X) :
    1 ∉ compositeHalvingSet h X := by
  rintro (h2 | hn)
  · omega
  · exact hn ⟨hh, hX⟩

/-- If an order $j \in \{1, \ldots, q\}$ is not in the halving set, then $j = 1$, $h$ is convex on
$F$ and $X$ is convex. -/
theorem eq_one_of_notMem_compositeHalvingSet (hj : j ∈ Finset.Icc 1 q)
    (hjJ : j ∉ compositeHalvingSet h X) : j = 1 ∧ ConvexOn ℝ univ h ∧ Convex ℝ X := by
  rw [mem_compositeHalvingSet, not_or, not_le, not_not] at hjJ
  exact ⟨by have := (Finset.mem_Icc.1 hj).1; omega, hjJ.2.1, hjJ.2.2⟩

end HalvingSet

/-- The termination test of ARqpC at iteration $k$ holds if and only if the Step-1 test or the
Step-2 test holds at $k$. -/
theorem arqpcStop_iff {P : ARqpParams} {p q : ℕ} {x s : ℕ → E} {σ : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
    {d : ℕ → ℕ → E} {k : ℕ} :
    arqpcStop f c h P p q ε x s σ δ d k ↔
      arqpStop₁ P q ε (arqpcData f c h p x σ) δ d k ∨ arqpStop₂ (arqpcData f c h p x σ) s k :=
  Iff.rfl

namespace IsARqpCRun

variable {p q : ℕ} {P : ARqpParams} {J : Set ℕ} {δ₀ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ}
  {δ δs : ℕ → ℕ → ℝ} {d dm : ℕ → ℕ → E}

/-- In a run of ARqpC, $x_k \in X$ for every reached iteration $k$. -/
theorem mem (hr : IsARqpCRun f c h X p q P J ε δ₀ x s σ δ δs d dm) {k : ℕ}
    (hk : ∀ i < k, ¬ arqpcStop f c h P p q ε x s σ δ d i) : x k ∈ X :=
  hr.run.mem k hk

/-- In a run of ARqpC, $0 < \delta_{k,j} \le 1$ for every reached iteration $k$ and every
$j = 1, \ldots, q$. -/
theorem delta_mem (hr : IsARqpCRun f c h X p q P J ε δ₀ x s σ δ δs d dm) {k : ℕ}
    (hk : ∀ i < k, ¬ arqpcStop f c h P p q ε x s σ δ d i) :
    ∀ j ∈ Finset.Icc 1 q, 0 < δ k j ∧ δ k j ≤ 1 :=
  hr.run.delta_mem hr.δ₀_mem k hk

/-- In a run of ARqpC, let iteration $k$ be reached and let the Step-1 test fail at $k$. Then the
Step-2 radius of every order $j \notin J$ is $\delta^s_{k,j} = 1$. -/
theorem radius_eq_one (hr : IsARqpCRun f c h X p q P J ε δ₀ x s σ δ δs d dm) {k : ℕ}
    (hk : ∀ i < k, ¬ arqpcStop f c h P p q ε x s σ δ d i)
    (h1 : ¬ arqpStop₁ P q ε (arqpcData f c h p x σ) δ d k) {j : ℕ} (hj : j ∉ J) :
    δs k j = 1 :=
  (hr.detailed k hk h1).spec.2.2.2.1 j hj

end IsARqpCRun

/-- **Lemma 14.1.3** of [cartis2022evaluation], existence of a step for ARqpC. Let $E$ be
finite-dimensional, and let $h$ be subadditive with $h(0) = 0$ and Lipschitz continuous with
constant $L_h$. Let $1 \le q \le p$, $\varepsilon_j \in (0, 1]$ for $j = 1, \ldots, q$, $X$
closed and $x \in X$. Let $K_f \ge 1$ and $K_c \ge 0$ satisfy $\|\nabla^i f(x)\| \le K_f$ and
$\|\nabla^i c(x)\| \le K_c$ for $i = 2, \ldots, p$, and let $\sigma > 0$. Let every order
$j \in \{1, \ldots, q\}$ outside the halving set $J$ be $j = 1$, with $h$ convex on $F$ and $X$
convex. Then the detailed Step 2 has an output $(s, \delta^s)$ such that $\delta^s_j = 1$ for
every $j \notin J$ and, if $\|s\| < 1$,
$$\delta^s_j \ge \frac{\varsigma \theta}{8 (3 (K_f + L_h K_c) + \sigma)} \varepsilon_j \qquad (j
  \in J, \ 1 \le j \le q),$$
as in (14.1.24). -/
theorem exists_isARqpCDetailedStep [FiniteDimensional ℝ E] (hLh : HasLipschitzConst h Lh)
    (hS : IsSubadditive h) (h0 : h 0 = 0) (P : ARqpParams) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hε : ∀ j ∈ Finset.Icc 1 q, ε j ∈ Ioc 0 1) (hX : IsClosed X) {x : E} (hx : x ∈ X)
    {Kf Kc : ℝ} (hKf : 1 ≤ Kf) (hKc : 0 ≤ Kc)
    (hDf : ∀ i ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ i f x‖ ≤ Kf)
    (hDc : ∀ i ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ i c x‖ ≤ Kc) {σ : ℝ} (hσ : 0 < σ)
    {J : Set ℕ} (hJ : ∀ j ∈ Finset.Icc 1 q, j ∉ J → j = 1 ∧ ConvexOn ℝ univ h ∧ Convex ℝ X) :
    ∃ s δs, IsARqpCDetailedStep f c h X p q P ε J σ x s δs ∧ (∀ j ∉ J, δs j = 1) ∧
      (‖s‖ < 1 → ∀ j ∈ Finset.Icc 1 q, j ∈ J →
        P.ς * P.θ / (8 * (3 * (Kf + Lh * Kc) + σ)) * ε j ≤ δs j) := by
  set Df := ftaylorSeries ℝ f x
  set Dc := ftaylorSeries ℝ c x
  set mod := compositeRegularizedModel Df Dc h p σ
  set T : Set E := {s | x + s ∈ X}
  have hLh0 := hLh.nonneg
  set K := 3 * (Kf + Lh * Kc) + σ
  have hK : 3 ≤ K := by
    have : 0 ≤ Lh * Kc := mul_nonneg hLh0 hKc
    simp only [K]; linarith
  have hp : 1 ≤ p := hq.trans hqp
  have hTc : IsClosed T := hX.preimage (continuous_const.add continuous_id)
  have hT0 : (0 : E) ∈ T := by simpa [T] using hx
  obtain ⟨sstar, hsT, hmin⟩ := exists_isMinOn_compositeRegularizedModel
    (Df := Df) (Dc := Dc) (p := p) hLh hσ hTc hT0
  have hinf : sInf (mod '' T) = mod sstar :=
    IsLeast.csInf_eq ⟨⟨sstar, hsT, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact isMinOn_iff.1 hmin t ht⟩
  rcases le_or_gt 1 ‖sstar‖ with hlong | hshort
  · -- a long step: returned at once (Step 2.3)
    refine ⟨sstar, fun _ => 1, ⟨1, ⟨one_pos, le_rfl⟩, Relation.ReflTransGen.single
      (DetailedStepTrans.ret hsT (by rw [hinf, one_mul]) hlong)⟩,
      fun _ _ => rfl, fun h' => absurd h' (not_lt.2 hlong)⟩
  · -- a short step: the argument of Lemma 12.2.9 (`exists_isDetailedStepOutput`)
    have hς := P.ς_pos
    have hθ := P.θ_pos
    set δbar : ℕ → ℝ := fun j => min 1 (P.ς * P.θ * ε j / (4 * K))
    have hfeas : ∀ d ∈ {d | x + sstar + d ∈ X}, sstar + d ∈ T := fun d hd => by
      simpa [T, add_assoc] using hd
    have hSd : IsClosed {d : E | x + sstar + d ∈ X} :=
      hX.preimage (continuous_const.add continuous_id)
    have hSd0 : (0 : E) ∈ {d : E | x + sstar + d ∈ X} := by simpa [T] using hsT
    obtain ⟨δs, hout, h1, h2⟩ := exists_isDetailedStepOutput (m := mod) (T := T)
      (Sd := fun s => {d | x + s + d ∈ X})
      (ΔT := fun j s d => compositeModelDecrement Df Dc h p σ j s d)
      (J := J) (δbar := δbar) (ε := ε) (ς := P.ς) (θ := P.θ) hq hsT
      (fun t ht => isMinOn_iff.1 hmin t ht) hfeas hSd0 hς P.ς_le_one hθ
      (fun j hj => (hε j hj).1)
      (fun j _ => by simp [compositeModelDecrement_def])
      (fun j _ δ hδ => by
        obtain ⟨d, hd, heq⟩ := exists_compositeTaylorMeasure_eq
          (Df := ftaylorSeries ℝ (regularizedModel Df p σ) sstar)
          (Dc := ftaylorSeries ℝ (Dc.taylorSum p) sstar) (h := h) (j := j)
          hLh.continuous hSd hSd0 hδ.1.le
        refine ⟨d, hd, fun d' hd' => ?_⟩
        simp only [compositeModelDecrement_def]
        rw [heq]
        exact compositeTaylorDecrement_le_compositeTaylorMeasure hLh hd')
      (fun j hj hjJ d hd => by
        obtain ⟨hj1, hconvh, hconvX⟩ := hJ j hj hjJ
        subst hj1
        have hTconv : Convex ℝ T := hconvX.translate_preimage_right x
        have hmloc : IsLocalMinOn (fun z => regularizedModel Df p σ z +
            h (Dc.taylorSum p z)) T sstar := hmin.isLocalMinOn
        exact compositeTaylorDecrement_one_nonpos_of_isLocalMinOn hTconv hsT
          ((contDiff_regularizedModel (D := Df) (p := p) (σ := σ)).differentiable
            (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hp) sstar)
          ((Dc.contDiff_taylorSum p (n := 1)).differentiable one_ne_zero sstar)
          hconvh hLh hmloc (hfeas d hd.2))
      (fun j hj _ => ⟨lt_min one_pos (by have := (hε j hj).1; positivity), min_le_left _ _⟩)
      (fun j hj _ δ hδ d hd hdec => by
        have hj' : j ∈ Finset.Icc 1 p := Finset.mem_Icc.2
          ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hqp⟩
        have hδα : 4 * (3 * (Kf + Lh * Kc) + σ) * δ ≤ P.ς * P.θ * ε j := by
          have := hδ.2.trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at this
          linarith
        have := compositeRegularizedModel_sub_ge_of_decrement_ge hLh hS h0
          (zero_le_one.trans hKf) hKc hDf hDc hσ.le hj' hshort.le hδ.1.le
          (hδ.2.trans (min_le_left _ _)) hδα (mem_closedBall_zero_iff.1 hd.1) hdec
        calc P.ς * P.θ * ε j * δ ^ j / (2 * j !) = P.ς * P.θ * ε j / 2 * δ ^ j / j ! := by
              field_simp
          _ ≤ _ := this)
    refine ⟨sstar, δs, hout, h1, fun _ j hj hjJ => (le_of_eq ?_).trans (h2 j hj hjJ)⟩
    have hε1 := hε j hj
    have hsm : P.ς * P.θ * ε j / (4 * K) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : P.ς * P.θ * ε j ≤ 1 := by
        have := P.ς_le_one; have := P.θ_lt_one.le
        have := hε1.1.le
        calc P.ς * P.θ * ε j ≤ 1 * 1 * 1 := by gcongr; exact hε1.2
          _ = 1 := by ring
      linarith
    simp only [δbar, min_eq_right hsm]
    field_simp
    ring

/-- Let $E$ be finite-dimensional, let $h$ be Lipschitz continuous with constant $L_h$, let $X$ be
closed, $\sigma > 0$ and $x \in X$. If $(s, \delta^s)$ is an output of the detailed Step 2 of
ARqpC at $x$ with weight $\sigma$, then there are model displacements $d^m$ such that
$(s, \delta^s, d^m)$ satisfies the Step-2 conditions `Optimization.ARqpStep` of the ARqp run for
$X$ and the composite model data at $x$. -/
theorem IsARqpCDetailedStep.exists_arqpStep [FiniteDimensional ℝ E]
    (hLh : HasLipschitzConst h Lh) (hX : IsClosed X) {P : ARqpParams} {J : Set ℕ} {σ : ℝ}
    (hσ : 0 < σ) {x s : E} (hx : x ∈ X) {δs : ℕ → ℝ}
    (hout : IsARqpCDetailedStep f c h X p q P ε J σ x s δs) :
    ∃ dm : ℕ → E, ARqpStep X P q ε
      (ARqpData.ofComposite (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ) x s δs dm := by
  classical
  obtain ⟨hsT, -, hrad, -, hbr⟩ := hout.spec
  have hTc : IsClosed {s : E | x + s ∈ X} := hX.preimage (continuous_const.add continuous_id)
  have hT0 : (0 : E) ∈ {s : E | x + s ∈ X} := by simpa using hx
  obtain ⟨smin, -, hmin⟩ := exists_isMinOn_compositeRegularizedModel
    (Df := ftaylorSeries ℝ f x) (Dc := ftaylorSeries ℝ c x) (p := p) hLh hσ hTc hT0
  have hbdd : BddBelow (compositeRegularizedModel (ftaylorSeries ℝ f x)
      (ftaylorSeries ℝ c x) h p σ '' {s | x + s ∈ X}) :=
    ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact isMinOn_iff.1 hmin t ht⟩
  have hdm : ∀ j, ∃ d : E, j ∈ Finset.Icc 1 q → ‖s‖ < 1 →
      IsApproxMeasureStep (compositeModelDecrement (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h
          p σ j s) (δs j) {e | x + s + e ∈ X} P.ς d ∧
        compositeModelDecrement (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ j s d ≤
          P.ς * P.θ * ε j * δs j ^ j / j ! := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 q
    · rcases hbr with hlong | hshort
      · exact ⟨0, fun _ h' => absurd hlong (not_le.2 h')⟩
      · obtain ⟨d, hd, h1, h2⟩ := hshort j hj
        exact ⟨d, fun _ _ => ⟨⟨hd, h1⟩, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose dm hdm using hdm
  refine ⟨dm, ⟨hsT, hout.le_of_bddBelow hT0 hbdd, fun heq => hout.isMinOn_of_eq hbdd heq,
    fun j _ => (hrad j).1, fun j _ => (hrad j).2, ?_⟩⟩
  rcases le_or_gt 1 ‖s‖ with hlong | hshort
  · exact Or.inl hlong
  · exact Or.inr fun j hj => hdm j hj hshort

/-- **Existence of ARqpC runs**: Algorithms 14.1.1–14.1.2 of [cartis2022evaluation] are well
defined, and no smoothness is needed. Let $E$ be finite-dimensional, let $f$ and $c$ be any
functions, and let $h$ be subadditive with $h(0) = 0$ and Lipschitz continuous with constant
$L_h$. Let $1 \le q \le p$, let $\varepsilon_j \in (0, 1]$ and $0 < \delta_{0,j} \le 1$ for
$j = 1, \ldots, q$, let $X$ be closed and $x_0 \in X$, and let the halving set $J$ satisfy the
hypothesis of `Optimization.exists_isARqpCDetailedStep`. Then there is an ARqp run from $x_0$
for $w = f + h \circ c$ with the composite model data, whose Step-2 pair is an output of the
detailed Step 2 at every reached iteration. -/
theorem exists_isARqpRun_composite [FiniteDimensional ℝ E] (hLh : HasLipschitzConst h Lh)
    (hS : IsSubadditive h) (h0 : h 0 = 0) (P : ARqpParams) (hq : 1 ≤ q) (hqp : q ≤ p)
    {δ₀ : ℕ → ℝ} (hε : ∀ j ∈ Finset.Icc 1 q, ε j ∈ Ioc 0 1)
    (hδ₀ : ∀ j ∈ Finset.Icc 1 q, 0 < δ₀ j ∧ δ₀ j ≤ 1) (hX : IsClosed X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {J : Set ℕ} (hJ : ∀ j ∈ Finset.Icc 1 q, j ∉ J → j = 1 ∧ ConvexOn ℝ univ h ∧ Convex ℝ X) :
    ∃ (x s : ℕ → E) (σ : ℕ → ℝ) (δ δs : ℕ → ℕ → ℝ) (d dm : ℕ → ℕ → E), x 0 = x₀ ∧
      IsARqpRun (fun y => f y + h (c y)) X P q ε δ₀ (arqpcData f c h p x σ) x s σ δ δs d dm ∧
      ∀ k, (∀ i < k, ¬ arqpcStop f c h P p q ε x s σ δ d i) →
        IsARqpCDetailedStep f c h X p q P ε J (σ k) (x k) (s k) (δs k) := by
  refine exists_isARqpRun_of_forall (fun y => f y + h (c y)) X P hδ₀
    (fun y σ => ARqpData.ofComposite (ftaylorSeries ℝ f y) (ftaylorSeries ℝ c y) h p σ)
    (fun y σ s δs _ => IsARqpCDetailedStep f c h X p q P ε J σ y s δs)
    (fun y hy δ hδ => ?_) (fun y hy σ hσ => ?_) hx₀
  · have h' : ∀ j, ∃ dj : E, j ∈ Finset.Icc 1 q → IsApproxMeasureStep
        (compositeTaylorDecrement (ftaylorSeries ℝ f y) (ftaylorSeries ℝ c y) h j) (δ j)
        {e | y + e ∈ X} P.ς dj := by
      intro j
      by_cases hj : j ∈ Finset.Icc 1 q
      · obtain ⟨dj, hdj⟩ := exists_isApproxMeasureStep
          (hX.preimage (continuous_const.add continuous_id)) (by simpa using hy) (hδ j hj).1.le
          (continuous_compositeTaylorDecrement _ _ h j hLh.continuous).continuousOn
          (compositeTaylorDecrement_zero_right _ _ h j) P.ς_le_one
        exact ⟨dj, fun _ => hdj⟩
      · exact ⟨0, fun h'' => absurd h'' hj⟩
    choose d hd using h'
    exact ⟨d, fun _ j hj => hd j hj⟩
  · have hDf : ∀ i ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ i f y‖ ≤
        1 + ∑ l ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ l f y‖ := fun i hi =>
      (Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l f y‖)
        (fun _ _ => norm_nonneg _) hi).trans (le_add_of_nonneg_left zero_le_one)
    have hDc : ∀ i ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ i c y‖ ≤
        ∑ l ∈ Finset.Icc 2 p, ‖iteratedFDeriv ℝ l c y‖ := fun i hi =>
      Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l c y‖)
        (fun _ _ => norm_nonneg _) hi
    obtain ⟨s, δs, hout, -⟩ := exists_isARqpCDetailedStep hLh hS h0 P hq hqp hε hX hy
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hDf hDc hσ hJ
    obtain ⟨dm, hdm⟩ := hout.exists_arqpStep hLh hX hσ hy
    exact ⟨s, δs, dm, hdm, hout⟩

/-- **Existence of ARqpC runs** (`Optimization.IsARqpCRun`). Let $E$ be finite-dimensional, let $h$
be subadditive with $h(0) = 0$ and Lipschitz continuous with constant $L_h$, let
$1 \le q \le p$, let $\varepsilon_j \in (0, 1]$ and $0 < \delta_{0,j} \le 1$ for
$j = 1, \ldots, q$, let $X$ be closed and $x_0 \in X$, and let every order
$j \in \{1, \ldots, q\}$ outside $J$ be $j = 1$, with $h$ convex on $F$ and $X$ convex. Then
there is a run of ARqpC from $x_0$. -/
theorem exists_isARqpCRun [FiniteDimensional ℝ E] (hLh : HasLipschitzConst h Lh)
    (hS : IsSubadditive h) (h0 : h 0 = 0) (P : ARqpParams) (hq : 1 ≤ q) (hqp : q ≤ p)
    {δ₀ : ℕ → ℝ} (hε : ∀ j ∈ Finset.Icc 1 q, ε j ∈ Ioc 0 1)
    (hδ₀ : ∀ j ∈ Finset.Icc 1 q, 0 < δ₀ j ∧ δ₀ j ≤ 1) (hX : IsClosed X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {J : Set ℕ} (hJ : ∀ j ∈ Finset.Icc 1 q, j ∉ J → j = 1 ∧ ConvexOn ℝ univ h ∧ Convex ℝ X) :
    ∃ (x s : ℕ → E) (σ : ℕ → ℝ) (δ δs : ℕ → ℕ → ℝ) (d dm : ℕ → ℕ → E), x 0 = x₀ ∧
      IsARqpCRun f c h X p q P J ε δ₀ x s σ δ δs d dm := by
  obtain ⟨x, s, σ, δ, δs, d, dm, h0', hrun, hdet⟩ := exists_isARqpRun_composite (f := f)
    (c := c) (p := p) hLh hS h0 P hq hqp hε hδ₀ hX hx₀ hJ
  exact ⟨x, s, σ, δ, δs, d, dm, h0', ⟨hq, hqp, hε, hδ₀, hrun, fun k hk _ => hdet k hk⟩⟩

/-- **Existence of ARqpC runs with the halving set of the source.** Let $E$ be finite-dimensional,
let $h$ be subadditive with $h(0) = 0$ and Lipschitz continuous with constant $L_h$, let
$1 \le q \le p$, let $\varepsilon_j \in (0, 1]$ and $0 < \delta_{0,j} \le 1$ for
$j = 1, \ldots, q$, and let $X$ be closed and $x_0 \in X$. Then there is a run of ARqpC from
$x_0$ with the halving set `Optimization.compositeHalvingSet h X`. -/
theorem exists_isARqpCRun_compositeHalvingSet [FiniteDimensional ℝ E]
    (hLh : HasLipschitzConst h Lh) (hS : IsSubadditive h) (h0 : h 0 = 0) (P : ARqpParams)
    (hq : 1 ≤ q) (hqp : q ≤ p) {δ₀ : ℕ → ℝ} (hε : ∀ j ∈ Finset.Icc 1 q, ε j ∈ Ioc 0 1)
    (hδ₀ : ∀ j ∈ Finset.Icc 1 q, 0 < δ₀ j ∧ δ₀ j ≤ 1) (hX : IsClosed X) {x₀ : E}
    (hx₀ : x₀ ∈ X) :
    ∃ (x s : ℕ → E) (σ : ℕ → ℝ) (δ δs : ℕ → ℕ → ℝ) (d dm : ℕ → ℕ → E), x 0 = x₀ ∧
      IsARqpCRun f c h X p q P (compositeHalvingSet h X) ε δ₀ x s σ δ δs d dm :=
  exists_isARqpCRun hLh hS h0 P hq hqp hε hδ₀ hX hx₀ fun _ hj hjJ =>
    eq_one_of_notMem_compositeHalvingSet hj hjJ

/-- **Global model minimizers are outputs of the detailed Step 2 for $q = 1$.** Let $p \ge 1$, let
$h$ be convex on $F$ and Lipschitz continuous with constant $L_h$, let $X$ be convex, let $J$ be
any halving set, and let $\varepsilon_1 \ge 0$. If $x + s \in X$ and $s$ minimizes the composite
model $\hat m$ over the feasible steps $\{t \mid x + t \in X\}$, then $(s, \delta^s)$ with all
radii $\delta^s_j = 1$ is an output of the detailed Step 2 with $q = 1$.

A long step is returned at once. For a short step, the model decrements of order $1$ at $s$ are
nonpositive by first-order necessity for the model, so the displacement $0$ passes the test of
order $1$ with radius $1$. -/
theorem isARqpCDetailedStep_of_isMinOn (hp : 1 ≤ p) (hLh : HasLipschitzConst h Lh)
    (hconv : ConvexOn ℝ univ h) (hX : Convex ℝ X) (P : ARqpParams) (J : Set ℕ) (hε : 0 ≤ ε 1)
    {σ : ℝ} {x s : E} (hs : x + s ∈ X)
    (hmin : IsMinOn (compositeRegularizedModel (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ)
      {t | x + t ∈ X} s) :
    IsARqpCDetailedStep f c h X p 1 P ε J σ x s (fun _ => 1) := by
  set mod := compositeRegularizedModel (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x) h p σ
  set T : Set E := {t | x + t ∈ X}
  have hsT : s ∈ T := hs
  have hinf : sInf (mod '' T) = mod s :=
    IsLeast.csInf_eq ⟨⟨s, hsT, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact isMinOn_iff.1 hmin t ht⟩
  rcases le_or_gt 1 ‖s‖ with hlong | hshort
  · exact ⟨1, ⟨one_pos, le_rfl⟩, Relation.ReflTransGen.single
      (DetailedStepTrans.ret hsT (by rw [hinf, one_mul]) hlong)⟩
  set D : Set E := closedBall (0 : E) 1 ∩ {d | x + s + d ∈ X}
  have hnp : ∀ d ∈ D, compositeModelDecrement (ftaylorSeries ℝ f x)
      (ftaylorSeries ℝ c x) h p σ 1 s d ≤ 0 := fun d hd =>
    compositeTaylorDecrement_one_nonpos_of_isLocalMinOn
      (hX.translate_preimage_right x) hsT
      ((contDiff_regularizedModel (D := ftaylorSeries ℝ f x) (p := p)
        (σ := σ)).differentiable (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hp) s)
      (((ftaylorSeries ℝ c x).contDiff_taylorSum p (n := 1)).differentiable one_ne_zero s)
      hconv hLh hmin.isLocalMinOn (by simpa [T, add_assoc] using hd.2)
  have h0 : (0 : E) ∈ D := ⟨by simp, by simpa using hs⟩
  have hsup : sSup ((fun d => compositeModelDecrement (ftaylorSeries ℝ f x)
      (ftaylorSeries ℝ c x) h p σ 1 s d) '' D) ≤ 0 :=
    csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ (by rintro _ ⟨d, hd, rfl⟩; exact hnp d hd)
  have hdec0 : compositeModelDecrement (ftaylorSeries ℝ f x) (ftaylorSeries ℝ c x)
      h p σ 1 s 0 = 0 := by
    simp [compositeModelDecrement_def]
  refine ⟨1, ⟨one_pos, le_rfl⟩, Relation.ReflTransGen.head
    (DetailedStepTrans.start hsT (by rw [hinf, one_mul]) hshort)
    (Relation.ReflTransGen.single (DetailedStepTrans.finish (d := 0) h0 ?_ ?_ le_rfl))⟩
  · rw [hdec0]
    exact mul_nonpos_of_nonneg_of_nonpos P.ς_pos.le hsup
  · rw [hdec0]
    have := P.ς_pos
    have := P.θ_pos
    positivity

end Optimization
