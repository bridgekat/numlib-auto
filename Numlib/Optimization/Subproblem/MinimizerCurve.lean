/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Optimization.Subproblem.Model

/-!
# Minimizer curves of regularized models

Let $E$ be a real inner product space, let $t : E \to \mathbb{R}$, let $p \ge 1$ and let
$\sigma \ge 0$. The regularized model of $t$ is
$$m_{t,\sigma}(s) = t(s) + \frac{\sigma}{p+1} \|s\|^{p+1}$$
(`Subproblem.regularized`). This module studies how the local minimizers of $m_{t,\sigma}$ move
with $\sigma$, following §4.2 and Appendix B.1 of [cartis2026efficient]:

* a **regularized minimizer** of $t$ is a local minimizer of $m_{t,\sigma}$ for some $\sigma > 0$;
* a **minimizer curve** is a continuous $\psi : I \to E$ on a nonempty interval
  $I \subseteq [0, \infty)$ with $\psi(\sigma)$ a local minimizer of $m_{t,\sigma}$ for every
  $\sigma \in I$; it is **maximal** if it has no extension to a minimizer curve on a strictly
  larger interval;
* a curve is **$c$-persistent** if $(c, \infty) \subseteq I$, **persistent** if it is
  $c$-persistent for some $c$, and **transient** otherwise; a regularized minimizer is persistent
  if it lies on a persistent maximal curve.

At a local minimizer $s$ of $m_{t,\sigma}$ the derivative of $t$ balances the regularization,
$\nabla t(s) = -\sigma \|s\|^{p-1} s$, so $\|\nabla t(s)\| = \sigma \|s\|^p$ ((41)–(42) of the
source). The main result is the general form of Theorem 1 of [cartis2026efficient]: if
$\nabla t(0) \ne 0$, $\nabla t$ is continuous at $0$ and grows at most like $\|s\|^{p-1}$, then for
every minimizer curve, maximal or not, the following are equivalent: it is persistent; it is
persistent and $\psi(\sigma) \to 0$ as $\sigma \to \infty$; $\inf_I \|\psi\| = 0$. The module also
treats the affine case $p = 1$ (AR1) completely.

## Main definitions

* `Subproblem.IsRegularizedMinimizer`: Definition 1 of [cartis2026efficient].
* `Subproblem.IsMinimizerCurve`, `Subproblem.IsMaximalMinimizerCurve`: Definition 2.
* `Subproblem.PersistsFrom`, `Subproblem.IsPersistent`,
  `Subproblem.IsPersistentRegularizedMinimizer`, `Subproblem.IsTransientRegularizedMinimizer`:
  Definition 3.

## Main results

* `Subproblem.norm_fderiv_eq_of_isLocalMin_regularized`: at a local minimizer $s$ of
  $m_{t,\sigma}$, $\|\nabla t(s)\| = \sigma \|s\|^p$.
* `Subproblem.IsMinimizerCurve.union`: two minimizer curves with the same function and
  overlapping domains glue to a minimizer curve on the union of the domains.
* `Subproblem.IsMinimizerCurve.exists_isMaximal`: every minimizer curve extends to a maximal one.
* `Subproblem.IsRegularizedMinimizer.exists_isMaximalMinimizerCurve`: every regularized minimizer
  lies on a maximal minimizer curve.
* `Subproblem.isPersistentRegularizedMinimizer_of_mem_image`: a point of a persistent curve, maximal
  or not, at a positive weight is a persistent regularized minimizer.
* `Subproblem.norm_le_of_isLocalMin_regularized`: the bound (43)–(44) on local minimizers.
* `Subproblem.IsMinimizerCurve.tfae_isPersistent`: Theorem 1 of [cartis2026efficient].
* `Subproblem.isMinimizerCurve_comp_linearIsometryEquiv_iff`: minimizer curves are invariant under
  linear isometries (Remark 2 of the source).
* `Subproblem.isMaximalMinimizerCurve_affine_iff`: the single maximal minimizer curve of AR1 is
  $\sigma \mapsto -\sigma^{-1} g$ on $(0, \infty)$.

## Proof outline

Maximal curves exist by Zorn's lemma applied to the extensions of a curve: the union of a chain of
extensions is again a curve, since every point of the union has a relative neighbourhood, on each
side, inside one member of the chain. For Theorem 1, a persistent curve tends to $0$ because the
bound (43)–(44) on $\|\psi(\sigma)\|$ tends to $0$ as $\sigma \to \infty$. Conversely, if
$\|\psi(\sigma)\|$ comes arbitrarily close to $0$, then near $0$ the norm $\|\nabla t\|$ is bounded
below, so the stationarity identity $\sigma = \|\nabla t(\psi(\sigma))\| / \|\psi(\sigma)\|^p$
makes $\sigma$ unbounded on $I$; an unbounded interval of weights is persistent.

## Implementation notes

* A minimizer curve is a predicate on a pair $(I, \psi)$ with `ψ : ℝ → E`; the values of $\psi$
  outside $I$ are irrelevant (`Subproblem.IsMinimizerCurve.congr`). The domain $I$ is a nonempty
  `Set.OrdConnected` subset of `Set.Ici 0`. The nonemptiness excludes the empty curve, which the
  source does not consider.
* Persistence depends only on the domain: `Subproblem.PersistsFrom I c` is `Ioi c ⊆ I`, and
  `Subproblem.IsPersistent I` is `∃ c, Ioi c ⊆ I`. Global persistence is `PersistsFrom I 0`,
  transience is `¬ IsPersistent I`, and boundedness of a curve is
  `Bornology.IsBounded (ψ '' I)`.
* An extension of a persistent curve is persistent (`Subproblem.IsPersistent.mono`). So a point is
  a persistent regularized minimizer as soon as it lies on some persistent curve, maximal or not.
* The source allows $0 \in I$, while Definition 1 asks $\sigma > 0$. Hence a point $\psi(\sigma)$
  of a curve is a regularized minimizer only for $\sigma > 0$
  (`Subproblem.IsMinimizerCurve.isRegularizedMinimizer`).
* Theorem 1 is stated for every minimizer curve, under explicit hypotheses on $t$ (differentiable,
  $\nabla t$ continuous at $0$, $\nabla t(0) \ne 0$, $\|\nabla t(s)\| \le C(1 + \|s\|^{p-1})$),
  which every Taylor polynomial of degree $p$ with $\nabla t(0) \ne 0$ satisfies.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {t : E → ℝ} {p : ℕ} {σ : ℝ} {s : E}

/-! ### Stationarity at a local minimizer -/

/-- At a local minimizer the derivative of $t$ balances the regularization: if $p \ge 1$, $t$ has
the derivative $t'$ at $s$, and $s$ is a local minimizer of $m_{t,\sigma}$, then
$$t' = -\sigma \|s\|^{p-1} \langle s, \cdot \rangle.$$
This is (41) of [cartis2026efficient]. -/
theorem fderiv_eq_of_isLocalMin_regularized (hp : 1 ≤ p) {t' : E →L[ℝ] ℝ}
    (ht : HasFDerivAt t t' s) (hmin : IsLocalMin (regularized t p σ) s) :
    t' = -((σ * ‖s‖ ^ (p - 1)) • innerSL ℝ s) :=
  eq_neg_of_add_eq_zero_left (hmin.hasFDerivAt_eq_zero (hasFDerivAt_regularized hp σ ht))

/-- The **stationarity identity** (41)–(42) of [cartis2026efficient]: if $p \ge 1$,
$\sigma \ge 0$, $t$ has the derivative $t'$ at $s$, and $s$ is a local minimizer of
$m_{t,\sigma}$, then $\|t'\| = \sigma \|s\|^p$. -/
theorem norm_fderiv_eq_of_isLocalMin_regularized (hp : 1 ≤ p) (hσ : 0 ≤ σ) {t' : E →L[ℝ] ℝ}
    (ht : HasFDerivAt t t' s) (hmin : IsLocalMin (regularized t p σ) s) :
    ‖t'‖ = σ * ‖s‖ ^ p := by
  rw [fderiv_eq_of_isLocalMin_regularized hp ht hmin, norm_neg, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity), mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]

/-- If $p \ge 1$, $t$ has a nonzero derivative at $0$ and $s$ is a local minimizer of
$m_{t,\sigma}$, then $s \ne 0$. -/
theorem ne_zero_of_isLocalMin_regularized (hp : 1 ≤ p) {t₀ : E →L[ℝ] ℝ}
    (ht : HasFDerivAt t t₀ 0) (h₀ : t₀ ≠ 0) (hmin : IsLocalMin (regularized t p σ) s) :
    s ≠ 0 := by
  rintro rfl
  apply h₀
  rw [fderiv_eq_of_isLocalMin_regularized hp ht hmin, map_zero, smul_zero, neg_zero]

/-! ### Definitions -/

variable (t p) in
/-- **Definition 1** of [cartis2026efficient]. A point $s \in E$ is a **regularized minimizer** of
$t$ (for the order $p$) if $s$ is a local minimizer of $m_{t,\sigma}$ for some $\sigma > 0$. -/
def IsRegularizedMinimizer (s : E) : Prop :=
  ∃ σ > 0, IsLocalMin (regularized t p σ) s

variable (t p) in
/-- **Definition 2** of [cartis2026efficient]. A **minimizer curve** of $t$ (for the order $p$) is
a pair $(I, \psi)$ of a nonempty interval $I \subseteq [0, \infty)$ and a function
$\psi : \mathbb{R} \to E$ that is continuous on $I$, such that $\psi(\sigma)$ is a local minimizer
of $m_{t,\sigma}$ for every $\sigma \in I$. The values of $\psi$ outside $I$ are irrelevant. -/
structure IsMinimizerCurve (I : Set ℝ) (ψ : ℝ → E) : Prop where
  /-- The domain is nonempty. -/
  nonempty : I.Nonempty
  /-- The domain is an interval. -/
  ordConnected : I.OrdConnected
  /-- The domain consists of nonnegative weights. -/
  subset_Ici : I ⊆ Ici 0
  /-- The curve is continuous on its domain. -/
  continuousOn : ContinuousOn ψ I
  /-- Each point of the curve is a local minimizer of the regularized model with its weight. -/
  isLocalMin : ∀ σ ∈ I, IsLocalMin (regularized t p σ) (ψ σ)

variable (t p) in
/-- **Definition 2** of [cartis2026efficient], maximality. A minimizer curve $(I, \psi)$ is
**maximal** if every minimizer curve $(J, \psi')$ with $I \subseteq J$ and $\psi' = \psi$ on $I$
has $J = I$. -/
structure IsMaximalMinimizerCurve (I : Set ℝ) (ψ : ℝ → E) : Prop extends
    IsMinimizerCurve t p I ψ where
  /-- Every extension has the same domain. -/
  eq_of_le : ∀ (J : Set ℝ) (ψ' : ℝ → E), IsMinimizerCurve t p J ψ' → I ⊆ J → EqOn ψ' ψ I → J = I

/-- **Definition 3** of [cartis2026efficient], item 1, on the domain of a curve. A domain $I$
**persists from** $c$ ($c$-persistence) if $(c, \infty) \subseteq I$. Global persistence is
persistence from $0$. -/
def PersistsFrom (I : Set ℝ) (c : ℝ) : Prop := Ioi c ⊆ I

/-- **Definition 3** of [cartis2026efficient], item 2. A domain $I$ is **persistent** if
$(c, \infty) \subseteq I$ for some $c$. A curve is transient if its domain is not persistent. -/
def IsPersistent (I : Set ℝ) : Prop := ∃ c, PersistsFrom I c

variable (t p) in
/-- **Definition 3** of [cartis2026efficient], last sentence. A point $s$ is a **persistent
regularized minimizer** of $t$ if it is a regularized minimizer of $t$ and $s = \psi(\sigma)$ for
some maximal minimizer curve $(I, \psi)$ of $t$ with persistent domain and some $\sigma \in I$. -/
def IsPersistentRegularizedMinimizer (s : E) : Prop :=
  IsRegularizedMinimizer t p s ∧
    ∃ (I : Set ℝ) (ψ : ℝ → E), IsMaximalMinimizerCurve t p I ψ ∧ IsPersistent I ∧
      ∃ σ ∈ I, ψ σ = s

variable (t p) in
/-- **Definition 3** of [cartis2026efficient], item 4, for points. A point $s$ is a **transient
regularized minimizer** of $t$ if it is a regularized minimizer of $t$ and not a persistent
one. -/
def IsTransientRegularizedMinimizer (s : E) : Prop :=
  IsRegularizedMinimizer t p s ∧ ¬ IsPersistentRegularizedMinimizer t p s

/-! ### Elementary constructions -/

variable {I J : Set ℝ} {ψ ψ' : ℝ → E}

omit [InnerProductSpace ℝ E] in
/-- A minimizer curve restricts to every nonempty subinterval of its domain: if $(I, \psi)$ is a
minimizer curve and $J \subseteq I$ is a nonempty interval, then $(J, \psi)$ is a minimizer
curve. -/
theorem IsMinimizerCurve.mono (h : IsMinimizerCurve t p I ψ) (hJ : J.Nonempty)
    (hJ' : J.OrdConnected) (hJI : J ⊆ I) : IsMinimizerCurve t p J ψ where
  nonempty := hJ
  ordConnected := hJ'
  subset_Ici := hJI.trans h.subset_Ici
  continuousOn := h.continuousOn.mono hJI
  isLocalMin σ hσ := h.isLocalMin σ (hJI hσ)

omit [InnerProductSpace ℝ E] in
/-- Only the values on the domain matter: if $(I, \psi)$ is a minimizer curve and $\psi' = \psi$
on $I$, then $(I, \psi')$ is a minimizer curve. -/
theorem IsMinimizerCurve.congr (h : IsMinimizerCurve t p I ψ) (heq : EqOn ψ' ψ I) :
    IsMinimizerCurve t p I ψ' where
  nonempty := h.nonempty
  ordConnected := h.ordConnected
  subset_Ici := h.subset_Ici
  continuousOn := h.continuousOn.congr heq
  isLocalMin σ hσ := by rw [heq hσ]; exact h.isLocalMin σ hσ

omit [InnerProductSpace ℝ E] in
/-- The constant curve on a single weight: if $\sigma \ge 0$ and $s$ is a local minimizer of
$m_{t,\sigma}$, then $(\{\sigma\}, \sigma' \mapsto s)$ is a minimizer curve. -/
theorem isMinimizerCurve_singleton (hσ : 0 ≤ σ) (h : IsLocalMin (regularized t p σ) s) :
    IsMinimizerCurve t p {σ} (fun _ => s) where
  nonempty := singleton_nonempty σ
  ordConnected := ordConnected_singleton
  subset_Ici := singleton_subset_iff.2 hσ
  continuousOn := continuousOn_const
  isLocalMin x hx := by rw [mem_singleton_iff.1 hx]; exact h

/-! ### Gluing and maximal extensions -/

/-- In a linear order, the union of two order-connected sets that meet is order-connected. -/
theorem _root_.Set.OrdConnected.union_of_inter_nonempty {α : Type*} [LinearOrder α]
    {I J : Set α} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hIJ : (I ∩ J).Nonempty) : (I ∪ J).OrdConnected := by
  obtain ⟨x, hxI, hxJ⟩ := hIJ
  refine ⟨fun a ha b hb z hz => ?_⟩
  rcases le_total z x with hzx | hzx
  · rcases ha with ha | ha
    · exact Or.inl (hI.out ha hxI ⟨hz.1, hzx⟩)
    · exact Or.inr (hJ.out ha hxJ ⟨hz.1, hzx⟩)
  · rcases hb with hb | hb
    · exact Or.inl (hI.out hxI hb ⟨hzx, hz.2⟩)
    · exact Or.inr (hJ.out hxJ hb ⟨hzx, hz.2⟩)

/-- If two intervals $I, J$ of $\mathbb{R}$ meet and $\sigma \in I \setminus J$, then $I$ is a
neighbourhood of $\sigma$ within $I \cup J$. -/
private lemma mem_nhdsWithin_union_of_notMem {I J : Set ℝ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) {x σ : ℝ} (hxI : x ∈ I) (hxJ : x ∈ J) (hσ : σ ∈ I) (hσJ : σ ∉ J) :
    I ∈ 𝓝[I ∪ J] σ := by
  rcases lt_or_gt_of_ne (show x ≠ σ by rintro rfl; exact hσJ hxJ) with hxσ | hxσ
  · refine mem_nhdsWithin.2 ⟨Ioi x, isOpen_Ioi, hxσ, ?_⟩
    rintro y ⟨hxy, hy | hy⟩
    · exact hy
    · rcases le_or_gt y σ with hyσ | hyσ
      · exact hI.out hxI hσ ⟨le_of_lt hxy, hyσ⟩
      · exact absurd (hJ.out hxJ hy ⟨hxσ.le, hyσ.le⟩) hσJ
  · refine mem_nhdsWithin.2 ⟨Iio x, isOpen_Iio, hxσ, ?_⟩
    rintro y ⟨hxy, hy | hy⟩
    · exact hy
    · rcases le_or_gt σ y with hyσ | hyσ
      · exact hI.out hσ hxI ⟨hyσ, le_of_lt hxy⟩
      · exact absurd (hJ.out hy hxJ ⟨hyσ.le, hxσ.le⟩) hσJ

omit [InnerProductSpace ℝ E] in
/-- A local criterion for continuity within a subset $K$ of $\mathbb{R}$ at $\sigma \in K$: it
suffices that every $a \in K$ lies, together with $\sigma$, in an interval $M$ within which $f$
is continuous at $\sigma$. -/
private lemma continuousWithinAt_of_forall_ordConnected {K : Set ℝ} {f : ℝ → E} {σ : ℝ}
    (h : ∀ a ∈ K, ∃ M : Set ℝ, M.OrdConnected ∧ a ∈ M ∧ σ ∈ M ∧ ContinuousWithinAt f M σ)
    (hσ : σ ∈ K) : ContinuousWithinAt f K σ := by
  have hK : K = (K ∩ Iic σ) ∪ (K ∩ Ici σ) := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  rw [hK]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases ha : ∃ a ∈ K, a < σ
    · obtain ⟨a, haK, haσ⟩ := ha
      obtain ⟨M, hM, haM, hσM, hc⟩ := h a haK
      refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, haσ, ?_⟩)
      rintro y ⟨hay, -, hyσ⟩
      exact hM.out haM hσM ⟨le_of_lt hay, hyσ⟩
    · simp only [not_exists, not_and, not_lt] at ha
      obtain ⟨M, -, -, hσM, hc⟩ := h σ hσ
      refine hc.mono fun y hy => ?_
      rw [le_antisymm hy.2 (ha y hy.1)]
      exact hσM
  · by_cases ha : ∃ a ∈ K, σ < a
    · obtain ⟨a, haK, haσ⟩ := ha
      obtain ⟨M, hM, haM, hσM, hc⟩ := h a haK
      refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio a, isOpen_Iio, haσ, ?_⟩)
      rintro y ⟨hay, -, hyσ⟩
      exact hM.out hσM haM ⟨hyσ, le_of_lt hay⟩
    · simp only [not_exists, not_and, not_lt] at ha
      obtain ⟨M, -, -, hσM, hc⟩ := h σ hσ
      refine hc.mono fun y hy => ?_
      rw [le_antisymm (ha y hy.1) hy.2]
      exact hσM

omit [InnerProductSpace ℝ E] in
/-- **Gluing.** If $(I, \psi)$ and $(J, \psi)$ are minimizer curves with the same function and
$I \cap J \ne \emptyset$, then $(I \cup J, \psi)$ is a minimizer curve. -/
theorem IsMinimizerCurve.union (hI : IsMinimizerCurve t p I ψ) (hJ : IsMinimizerCurve t p J ψ)
    (hIJ : (I ∩ J).Nonempty) : IsMinimizerCurve t p (I ∪ J) ψ where
  nonempty := hI.nonempty.mono subset_union_left
  ordConnected := hI.ordConnected.union_of_inter_nonempty hJ.ordConnected hIJ
  subset_Ici := union_subset hI.subset_Ici hJ.subset_Ici
  continuousOn := by
    obtain ⟨x, hxI, hxJ⟩ := hIJ
    intro σ hσ
    by_cases hσI : σ ∈ I <;> by_cases hσJ : σ ∈ J
    · exact (hI.continuousOn σ hσI).union (hJ.continuousOn σ hσJ)
    · exact (hI.continuousOn σ hσI).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_union_of_notMem hI.ordConnected hJ.ordConnected hxI hxJ hσI hσJ)
    · rw [union_comm]
      exact (hJ.continuousOn σ hσJ).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_union_of_notMem hJ.ordConnected hI.ordConnected hxJ hxI hσJ hσI)
    · exact absurd hσ (by simp [hσI, hσJ])
  isLocalMin σ hσ := hσ.elim (hI.isLocalMin σ) (hJ.isLocalMin σ)

omit [InnerProductSpace ℝ E] in
/-- Every minimizer curve $(I, \psi)$ extends to a maximal one: there are $J \supseteq I$ and
$\psi'$ with $\psi' = \psi$ on $I$ such that $(J, \psi')$ is a maximal minimizer curve. -/
theorem IsMinimizerCurve.exists_isMaximal (h : IsMinimizerCurve t p I ψ) :
    ∃ (J : Set ℝ) (ψ' : ℝ → E), I ⊆ J ∧ EqOn ψ' ψ I ∧ IsMaximalMinimizerCurve t p J ψ' := by
  classical
  -- the extensions of `(I, ψ)`, preordered by extension
  let X := {c : Set ℝ × (ℝ → E) // IsMinimizerCurve t p c.1 c.2 ∧ I ⊆ c.1 ∧ EqOn c.2 ψ I}
  let r : X → X → Prop := fun a b => a.1.1 ⊆ b.1.1 ∧ EqOn b.1.2 a.1.2 a.1.1
  have htrans : ∀ {a b c : X}, r a b → r b c → r a c := fun hab hbc =>
    ⟨hab.1.trans hbc.1, fun x hx => (hbc.2 (hab.1 hx)).trans (hab.2 hx)⟩
  have hchain : ∀ c : Set X, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨⟨(I, ψ), h, subset_rfl, eqOn_refl _ _⟩, by simp⟩
    -- any two members of the chain have a common extension in the chain
    have hcomp : ∀ a ∈ c, ∀ b ∈ c, ∃ m ∈ c, a.1.1 ⊆ m.1.1 ∧ b.1.1 ⊆ m.1.1 ∧
        EqOn m.1.2 a.1.2 a.1.1 ∧ EqOn m.1.2 b.1.2 b.1.1 := by
      intro a ha b hb
      by_cases hab : a = b
      · subst hab; exact ⟨a, ha, subset_rfl, subset_rfl, eqOn_refl _ _, eqOn_refl _ _⟩
      rcases hc ha hb hab with hab | hba
      · exact ⟨b, hb, hab.1, subset_rfl, hab.2, eqOn_refl _ _⟩
      · exact ⟨a, ha, subset_rfl, hba.1, eqOn_refl _ _, hba.2⟩
    -- the glued curve
    let K : Set ℝ := ⋃ a ∈ c, a.1.1
    let f : ℝ → E := fun σ => if hσ : ∃ a ∈ c, σ ∈ a.1.1 then hσ.choose.1.2 σ else ψ σ
    have hf : ∀ a ∈ c, EqOn f a.1.2 a.1.1 := by
      intro a ha σ hσ
      have hex : ∃ b ∈ c, σ ∈ b.1.1 := ⟨a, ha, hσ⟩
      have hfσ : f σ = hex.choose.1.2 σ := dite_eq_left hex
      obtain ⟨hb, hσb⟩ := hex.choose_spec
      obtain ⟨m, -, -, -, hma, hmb⟩ := hcomp a ha _ hb
      rw [hfσ, ← hmb hσb, hma hσ]
    have hcurve : IsMinimizerCurve t p K f :=
      { nonempty := by
          obtain ⟨x, hx⟩ := a₀.2.1.nonempty
          exact ⟨x, mem_biUnion ha₀ hx⟩
        ordConnected := ⟨fun x hx y hy z hz => by
          obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
          obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
          obtain ⟨m, hm, ham, hbm, -, -⟩ := hcomp a ha b hb
          exact mem_biUnion hm (m.2.1.ordConnected.out (ham hxa) (hbm hyb) hz)⟩
        subset_Ici := iUnion₂_subset fun a _ => a.2.1.subset_Ici
        continuousOn := fun σ hσ => by
          obtain ⟨a, ha, hσa⟩ := mem_iUnion₂.1 hσ
          refine continuousWithinAt_of_forall_ordConnected (fun x hx => ?_) hσ
          obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
          obtain ⟨m, hm, ham, hbm, -, -⟩ := hcomp a ha b hb
          exact ⟨m.1.1, m.2.1.ordConnected, hbm hxb, ham hσa,
            m.2.1.continuousOn.congr (hf m hm) σ (ham hσa)⟩
        isLocalMin := fun σ hσ => by
          obtain ⟨a, ha, hσa⟩ := mem_iUnion₂.1 hσ
          rw [hf a ha hσa]
          exact a.2.1.isLocalMin σ hσa }
    have hK : ∀ a ∈ c, a.1.1 ⊆ K := fun a ha => subset_biUnion_of_mem (u := fun a : X => a.1.1) ha
    refine ⟨⟨(K, f), hcurve, a₀.2.2.1.trans (hK a₀ ha₀), fun σ hσ => ?_⟩,
      fun a ha => ⟨hK a ha, hf a ha⟩⟩
    exact (hf a₀ ha₀ (a₀.2.2.1 hσ)).trans (a₀.2.2.2 hσ)
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  refine ⟨m.1.1, m.1.2, m.2.2.1, m.2.2.2, m.2.1, fun J ψ' hJ hmJ heq => ?_⟩
  have := hm ⟨(J, ψ'), hJ, m.2.2.1.trans hmJ, fun x hx => (heq (m.2.2.1 hx)).trans (m.2.2.2 hx)⟩
    ⟨hmJ, heq⟩
  exact subset_antisymm this.1 hmJ

omit [InnerProductSpace ℝ E] in
/-- Every regularized minimizer $s$ of $t$ lies on a maximal minimizer curve: there are a maximal
minimizer curve $(I, \psi)$ and $\sigma \in I$ with $\sigma > 0$ and $\psi(\sigma) = s$. -/
theorem IsRegularizedMinimizer.exists_isMaximalMinimizerCurve (h : IsRegularizedMinimizer t p s) :
    ∃ (I : Set ℝ) (ψ : ℝ → E) (σ : ℝ), σ ∈ I ∧ 0 < σ ∧ ψ σ = s ∧
      IsMaximalMinimizerCurve t p I ψ := by
  obtain ⟨σ, hσ, hmin⟩ := h
  obtain ⟨J, ψ', hJ, heq, hmax⟩ := (isMinimizerCurve_singleton hσ.le hmin).exists_isMaximal
  exact ⟨J, ψ', σ, hJ rfl, hσ, heq rfl, hmax⟩

omit [InnerProductSpace ℝ E] in
/-- For a minimizer curve $(I, \psi)$ and $\sigma \in I$ with $\sigma > 0$, the point
$\psi(\sigma)$ is a regularized minimizer of $t$. -/
theorem IsMinimizerCurve.isRegularizedMinimizer (h : IsMinimizerCurve t p I ψ) (hσ : σ ∈ I)
    (hσ₀ : 0 < σ) : IsRegularizedMinimizer t p (ψ σ) :=
  ⟨σ, hσ₀, h.isLocalMin σ hσ⟩

/-! ### Persistence -/

/-- A domain that contains a persistent domain is persistent: if $I \subseteq J$ and
$(c, \infty) \subseteq I$, then $(c, \infty) \subseteq J$. In particular every extension of a
persistent curve, e.g. a maximal one, is persistent. -/
theorem IsPersistent.mono (h : IsPersistent I) (hIJ : I ⊆ J) : IsPersistent J :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.trans hIJ⟩

/-- Characterizations of a persistent interval $I$: $I$ is persistent iff it persists from some
$c \ge 0$, iff it is not bounded above, iff $[\sigma, \infty) \subseteq I$ for every
$\sigma \in I$. -/
theorem isPersistent_iff (hI : I.Nonempty) (hI' : I.OrdConnected) :
    List.TFAE [IsPersistent I, ∃ c ≥ 0, PersistsFrom I c, ¬ BddAbove I,
      ∀ σ ∈ I, Ici σ ⊆ I] := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ =>
    ⟨max c 0, le_max_right _ _, (Ioi_subset_Ioi (le_max_left _ _)).trans hc⟩
  tfae_have 2 → 1 := fun ⟨c, _, hc⟩ => ⟨c, hc⟩
  tfae_have 1 → 3 := by
    rintro ⟨c, hc⟩ ⟨b, hb⟩
    have := hb (hc (show max c b + 1 ∈ Ioi c by rw [mem_Ioi]; linarith [le_max_left c b]))
    linarith [le_max_right c b]
  tfae_have 3 → 4 := by
    intro hb σ hσ y hy
    obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.1 hb y
    exact hI'.out hσ hz ⟨hy, hyz.le⟩
  tfae_have 4 → 1 := by
    intro h4
    obtain ⟨σ, hσ⟩ := hI
    exact ⟨σ, Ioi_subset_Ici_self.trans (h4 σ hσ)⟩
  tfae_finish

omit [InnerProductSpace ℝ E] in
/-- If $(I, \psi)$ is a minimizer curve with persistent domain, $\sigma \in I$ and $\sigma > 0$,
then $\psi(\sigma)$ is a persistent regularized minimizer of $t$. -/
theorem isPersistentRegularizedMinimizer_of_mem_image (h : IsMinimizerCurve t p I ψ)
    (hI : IsPersistent I) (hσ : σ ∈ I) (hσ₀ : 0 < σ) :
    IsPersistentRegularizedMinimizer t p (ψ σ) := by
  obtain ⟨J, ψ', hIJ, heq, hmax⟩ := h.exists_isMaximal
  exact ⟨h.isRegularizedMinimizer hσ hσ₀, J, ψ', hmax, hI.mono hIJ, σ, hIJ hσ, heq hσ⟩

/-- The bound (43)–(44) of [cartis2026efficient]. Let $p \ge 1$ and $\sigma > 0$, and suppose that
$\|\nabla t(s)\| \le C_1 \|s\|^{p-1}$ for $\|s\| \ge 1$ and $\|\nabla t(s)\| \le C_2$ for
$\|s\| \le 1$. Then every local minimizer $s$ of $m_{t,\sigma}$ at which $t$ is differentiable
satisfies
$$\|s\| \le \max\{C_1 / \sigma, (C_2 / \sigma)^{1/p}\}.$$ -/
theorem norm_le_of_isLocalMin_regularized (hp : 1 ≤ p) (hσ : 0 < σ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ s, 1 ≤ ‖s‖ → ‖fderiv ℝ t s‖ ≤ C₁ * ‖s‖ ^ (p - 1))
    (hC₂ : ∀ s, ‖s‖ ≤ 1 → ‖fderiv ℝ t s‖ ≤ C₂) (ht : DifferentiableAt ℝ t s)
    (hmin : IsLocalMin (regularized t p σ) s) :
    ‖s‖ ≤ max (C₁ / σ) ((C₂ / σ) ^ ((p : ℝ)⁻¹)) := by
  have hst := norm_fderiv_eq_of_isLocalMin_regularized hp hσ.le ht.hasFDerivAt hmin
  rcases le_total 1 ‖s‖ with h1 | h1
  · refine le_max_of_le_left ?_
    rw [le_div_iff₀ hσ]
    have hpos : 0 < ‖s‖ ^ (p - 1) := pow_pos (by linarith) _
    have hb := hC₁ s h1
    rw [hst, ← Nat.sub_add_cancel hp, pow_succ, Nat.add_sub_cancel] at hb
    refine le_of_mul_le_mul_right ?_ hpos
    linarith
  · refine le_max_of_le_right ?_
    have hb := hC₂ s h1
    rw [hst] at hb
    have hsp : ‖s‖ ^ p ≤ C₂ / σ := by rw [le_div_iff₀ hσ]; linarith
    calc ‖s‖ = (‖s‖ ^ p) ^ ((p : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)).symm
      _ ≤ (C₂ / σ) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hsp (by positivity)

/-- **Theorem 1** of [cartis2026efficient], general form. Let $p \ge 1$, let $t$ be differentiable
with $\nabla t$ continuous at $0$, $\nabla t(0) \ne 0$, and
$\|\nabla t(s)\| \le C (1 + \|s\|^{p-1})$ for all $s$. For every minimizer curve $(I, \psi)$ of
$t$, maximal or not, the following are equivalent:
1. $I$ is persistent;
2. $I$ is persistent and $\psi(\sigma) \to 0$ as $\sigma \to \infty$;
3. $\inf_{\sigma \in I} \|\psi(\sigma)\| = 0$. -/
theorem IsMinimizerCurve.tfae_isPersistent (hp : 1 ≤ p) (ht : Differentiable ℝ t)
    (hcont : ContinuousAt (fderiv ℝ t) 0) (h₀ : fderiv ℝ t 0 ≠ 0) {C : ℝ}
    (hC : ∀ s, ‖fderiv ℝ t s‖ ≤ C * (1 + ‖s‖ ^ (p - 1))) (h : IsMinimizerCurve t p I ψ) :
    List.TFAE [IsPersistent I, IsPersistent I ∧ Tendsto ψ atTop (𝓝 0),
      sInf ((fun σ => ‖ψ σ‖) '' I) = 0] := by
  have hnorm : ∀ σ ∈ I, ‖fderiv ℝ t (ψ σ)‖ = σ * ‖ψ σ‖ ^ p := fun σ hσ =>
    norm_fderiv_eq_of_isLocalMin_regularized hp (h.subset_Ici hσ) (ht _).hasFDerivAt
      (h.isLocalMin σ hσ)
  have hC0 : 0 ≤ C := by
    have h1 := hC 0
    have h2 : 0 < 1 + ‖(0 : E)‖ ^ (p - 1) := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith [norm_nonneg (fderiv ℝ t 0)]
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
  tfae_have 1 → 2 := by
    intro hI
    refine ⟨hI, ?_⟩
    obtain ⟨c, hc⟩ := hI
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun σ : ℝ => 2 * C / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun σ : ℝ => (2 * C / σ) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((p : ℝ)⁻¹) (Or.inr hp0.le)).tendsto).comp h1
      rwa [Real.zero_rpow hp0.ne'] at this
    have hB : Tendsto (fun σ : ℝ => max (2 * C / σ) ((2 * C / σ) ^ ((p : ℝ)⁻¹))) atTop (𝓝 0) := by
      simpa using h1.max h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [eventually_gt_atTop (max c 0)] with σ hσ
    have hσc : σ ∈ I := hc (lt_of_le_of_lt (le_max_left _ _) hσ)
    have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_right _ _) hσ
    refine norm_le_of_isLocalMin_regularized hp hσ0 (fun s hs => ?_) (fun s hs => ?_) (ht _)
      (h.isLocalMin σ hσc)
    · have := one_le_pow₀ (n := p - 1) hs
      nlinarith [hC s]
    · have := pow_le_one₀ (n := p - 1) (norm_nonneg s) hs
      nlinarith [hC s]
  tfae_have 2 → 3 := by
    rintro ⟨⟨c, hc⟩, hlim⟩
    have hnn : ∀ x ∈ (fun σ => ‖ψ σ‖) '' I, 0 ≤ x := by
      rintro _ ⟨σ, -, rfl⟩; exact norm_nonneg _
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Real.sInf_nonneg hnn)
    have hev := (tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually (gt_mem_nhds hε)
    obtain ⟨σ, hσ1, hσ2⟩ := (hev.and (eventually_gt_atTop c)).exists
    rw [zero_add]
    exact (csInf_le ⟨0, hnn⟩ ⟨σ, hc hσ2, rfl⟩).trans_lt hσ1
  tfae_have 3 → 1 := by
    intro hinf
    by_contra hI
    obtain ⟨b, hb⟩ : BddAbove I := by
      by_contra hb
      exact hI (((isPersistent_iff h.nonempty h.ordConnected).out 1 3).2 hb)
    set η := ‖fderiv ℝ t 0‖ / 2 with hη_def
    have hη : 0 < η := half_pos (norm_pos_iff.2 h₀)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont η hη
    set b' := max b 1
    have hb' : 0 < b' := lt_of_lt_of_le one_pos (le_max_right b 1)
    have hε : 0 < min (min δ 1) (η / b') := lt_min (lt_min hδ one_pos) (div_pos hη hb')
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (h.nonempty.image _)
      (show sInf ((fun σ => ‖ψ σ‖) '' I) < min (min δ 1) (η / b') by rw [hinf]; exact hε)
    have h1 : ‖ψ σ‖ < δ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ‖ψ σ‖ < 1 := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : ‖ψ σ‖ < η / b' := hlt.trans_le (min_le_right _ _)
    have hd := hδ' (show dist (ψ σ) 0 < δ by rwa [dist_zero_right])
    rw [dist_eq_norm] at hd
    have hlow : ‖fderiv ℝ t 0‖ - η < ‖fderiv ℝ t (ψ σ)‖ := by
      have := norm_sub_norm_le (fderiv ℝ t 0) (fderiv ℝ t (ψ σ))
      rw [norm_sub_rev] at this
      linarith
    have hσ0 : 0 ≤ σ := h.subset_Ici hσ
    have hpow : ‖ψ σ‖ ^ p ≤ ‖ψ σ‖ := pow_le_of_le_one (norm_nonneg _) h2.le (by omega)
    have hσb : σ ≤ b' := (hb hσ).trans (le_max_left _ _)
    have hup : ‖fderiv ℝ t (ψ σ)‖ ≤ b' * ‖ψ σ‖ := by
      rw [hnorm σ hσ]
      exact mul_le_mul hσb hpow (by positivity) hb'.le
    have : b' * ‖ψ σ‖ < η := by rwa [lt_div_iff₀ hb', mul_comm] at h3
    linarith
  tfae_finish

/-! ### Invariance under linear isometries -/

/-- For a linear isometry $L$ of $E$, the regularized model of $t \circ L$ is
$m_{t \circ L, \sigma} = m_{t,\sigma} \circ L$. -/
theorem regularized_comp_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) (σ : ℝ) :
    regularized (t ∘ L) p σ = regularized t p σ ∘ L := by
  funext s
  simp [regularized_def]

/-- For a linear isometry $L$ of $E$, $s$ is a local minimizer of $m_{t \circ L, \sigma}$ if and
only if $L s$ is a local minimizer of $m_{t,\sigma}$. -/
theorem isLocalMin_regularized_comp_linearIsometryEquiv_iff (L : E ≃ₗᵢ[ℝ] E) :
    IsLocalMin (regularized (t ∘ L) p σ) s ↔ IsLocalMin (regularized t p σ) (L s) := by
  rw [regularized_comp_linearIsometryEquiv]
  refine ⟨fun h => ?_, fun h => h.comp_continuous L.continuous.continuousAt⟩
  have h' : IsLocalMin (regularized t p σ ∘ L) (L.symm (L s)) := by simpa using h
  simpa [Function.comp_def] using h'.comp_continuous L.symm.continuous.continuousAt

/-- Let $L$ be a linear isometry of $E$. Then $(I, \psi)$ is a minimizer curve of $t \circ L$ if
and only if $(I, L \circ \psi)$ is a minimizer curve of $t$. With $L = -1$ on $\mathbb{R}$ this is
Remark 2 of [cartis2026efficient]. -/
theorem isMinimizerCurve_comp_linearIsometryEquiv_iff (L : E ≃ₗᵢ[ℝ] E) :
    IsMinimizerCurve (t ∘ L) p I ψ ↔ IsMinimizerCurve t p I (L ∘ ψ) :=
  ⟨fun h => ⟨h.nonempty, h.ordConnected, h.subset_Ici, L.comp_continuousOn_iff.2 h.continuousOn,
      fun σ hσ => (isLocalMin_regularized_comp_linearIsometryEquiv_iff L).1 (h.isLocalMin σ hσ)⟩,
    fun h => ⟨h.nonempty, h.ordConnected, h.subset_Ici, L.comp_continuousOn_iff.1 h.continuousOn,
      fun σ hσ => (isLocalMin_regularized_comp_linearIsometryEquiv_iff L).2 (h.isLocalMin σ hσ)⟩⟩

/-- Let $L$ be a linear isometry of $E$. Then $(I, \psi)$ is a maximal minimizer curve of
$t \circ L$ if and only if $(I, L \circ \psi)$ is a maximal minimizer curve of $t$. -/
theorem isMaximalMinimizerCurve_comp_linearIsometryEquiv_iff (L : E ≃ₗᵢ[ℝ] E) :
    IsMaximalMinimizerCurve (t ∘ L) p I ψ ↔ IsMaximalMinimizerCurve t p I (L ∘ ψ) := by
  constructor
  · intro h
    refine ⟨(isMinimizerCurve_comp_linearIsometryEquiv_iff L).1 h.toIsMinimizerCurve,
      fun J ψ' hJ hIJ heq => h.eq_of_le J (L.symm ∘ ψ')
        ((isMinimizerCurve_comp_linearIsometryEquiv_iff L).2 ?_) hIJ fun x hx => ?_⟩
    · have : L ∘ (L.symm ∘ ψ') = ψ' := by funext x; simp
      rwa [this]
    · simp [heq hx]
  · intro h
    exact ⟨(isMinimizerCurve_comp_linearIsometryEquiv_iff L).2 h.toIsMinimizerCurve,
      fun J ψ' hJ hIJ heq => h.eq_of_le J (L ∘ ψ')
        ((isMinimizerCurve_comp_linearIsometryEquiv_iff L).1 hJ) hIJ fun x hx => by
          simp [heq hx]⟩

/-- Let $L$ be a linear isometry of $E$. Then $s$ is a regularized minimizer of $t \circ L$ if
and only if $L s$ is a regularized minimizer of $t$. -/
theorem isRegularizedMinimizer_comp_linearIsometryEquiv_iff (L : E ≃ₗᵢ[ℝ] E) :
    IsRegularizedMinimizer (t ∘ L) p s ↔ IsRegularizedMinimizer t p (L s) :=
  ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, (isLocalMin_regularized_comp_linearIsometryEquiv_iff L).1 h⟩,
    fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, (isLocalMin_regularized_comp_linearIsometryEquiv_iff L).2 h⟩⟩

/-- Let $L$ be a linear isometry of $E$. Then $s$ is a persistent regularized minimizer of
$t \circ L$ if and only if $L s$ is a persistent regularized minimizer of $t$. -/
theorem isPersistentRegularizedMinimizer_comp_linearIsometryEquiv_iff (L : E ≃ₗᵢ[ℝ] E) :
    IsPersistentRegularizedMinimizer (t ∘ L) p s ↔ IsPersistentRegularizedMinimizer t p (L s) := by
  constructor
  · rintro ⟨hs, I, ψ, hmax, hI, σ, hσ, rfl⟩
    exact ⟨(isRegularizedMinimizer_comp_linearIsometryEquiv_iff L).1 hs, I, L ∘ ψ,
      (isMaximalMinimizerCurve_comp_linearIsometryEquiv_iff L).1 hmax, hI, σ, hσ, rfl⟩
  · rintro ⟨hs, I, ψ, hmax, hI, σ, hσ, hψσ⟩
    refine ⟨(isRegularizedMinimizer_comp_linearIsometryEquiv_iff L).2 hs, I, L.symm ∘ ψ,
      (isMaximalMinimizerCurve_comp_linearIsometryEquiv_iff L).2 ?_, hI, σ, hσ, by simp [hψσ]⟩
    have : L ∘ (L.symm ∘ ψ) = ψ := by funext x; simp
    rwa [this]

/-! ### The affine case (AR1) -/

/-- The affine function $s \mapsto a + \langle g, s \rangle$ has the derivative
$\langle g, \cdot \rangle$ everywhere. -/
private lemma hasFDerivAt_affine (a : ℝ) (g s : E) :
    HasFDerivAt (fun s => a + ⟪g, s⟫) (innerSL ℝ g) s := by
  simpa using ((innerSL ℝ g).hasFDerivAt (x := s)).const_add a

/-- At a local minimizer $s$ of $a + \langle g, s \rangle + \frac{\sigma}{2}\|s\|^2$ (any real
$\sigma$), $g + \sigma s = 0$. -/
private lemma add_smul_eq_zero_of_isLocalMin_affine {a : ℝ} {g : E}
    (hmin : IsLocalMin (regularized (fun s => a + ⟪g, s⟫) 1 σ) s) : g + σ • s = 0 := by
  have h := fderiv_eq_of_isLocalMin_regularized le_rfl (hasFDerivAt_affine a g s) hmin
  have h0 : innerSL ℝ (g + σ • s) = 0 := by
    rw [map_add, map_smulₛₗ, h]
    simp
  rw [← norm_eq_zero, ← innerSL_apply_norm (𝕜 := ℝ), h0, norm_zero]

/-- The AR1 subproblem: for $\sigma > 0$ the point $-\sigma^{-1} g$ is the global minimizer of
$a + \langle g, s \rangle + \frac{\sigma}{2}\|s\|^2$. -/
theorem isMinOn_regularized_affine (a : ℝ) (g : E) (hσ : 0 < σ) :
    IsMinOn (regularized (fun s => a + ⟪g, s⟫) 1 σ) univ (-σ⁻¹ • g) := by
  refine isMinOn_iff.2 fun u _ => ?_
  simp only [regularized_def, Nat.cast_one]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_inv, abs_of_pos hσ]
  have h1 := abs_real_inner_le_norm g u
  have h2 := neg_abs_le ⟪g, u⟫
  have h3 := mul_nonneg hσ.le (sq_nonneg (‖u‖ - σ⁻¹ * ‖g‖))
  have h4 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
  have h5 : σ * (‖u‖ - σ⁻¹ * ‖g‖) ^ 2 = σ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖g‖ + σ⁻¹ * ‖g‖ ^ 2 := by
    linear_combination (‖g‖ ^ 2 * σ⁻¹ - 2 * ‖u‖ * ‖g‖) * h4
  have h6 : σ / (1 + 1) * (σ⁻¹ * ‖g‖) ^ (1 + 1) = σ⁻¹ * ‖g‖ ^ 2 / 2 := by
    linear_combination (σ⁻¹ * ‖g‖ ^ 2 / 2) * h4
  have h7 : σ / (1 + 1) * ‖u‖ ^ (1 + 1) = σ * ‖u‖ ^ 2 / 2 := by ring
  rw [h6, h7]
  linarith

/-- The AR1 subproblem: for $a \in \mathbb{R}$, $g \in E$ and $\sigma > 0$, the point $s$ is a
local minimizer of $a + \langle g, s \rangle + \frac{\sigma}{2}\|s\|^2$ if and only if
$s = -\sigma^{-1} g$. -/
theorem isLocalMin_regularized_affine_iff (a : ℝ) (g : E) (hσ : 0 < σ) :
    IsLocalMin (regularized (fun s => a + ⟪g, s⟫) 1 σ) s ↔ s = -σ⁻¹ • g := by
  refine ⟨fun hmin => ?_, ?_⟩
  · have h2 : σ • s = -g := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact add_smul_eq_zero_of_isLocalMin_affine hmin
    rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  · rintro rfl
    exact (isMinOn_regularized_affine a g hσ).isLocalMin univ_mem

/-- For $g \ne 0$, the affine function $s \mapsto a + \langle g, s \rangle$ has no local
minimizer, so no minimizer curve of it (for the order $1$) contains the weight $0$: its domain
lies in $(0, \infty)$. -/
theorem subset_Ioi_of_isMinimizerCurve_affine (a : ℝ) {g : E} (hg : g ≠ 0)
    (h : IsMinimizerCurve (fun s => a + ⟪g, s⟫) 1 I ψ) : I ⊆ Ioi 0 := by
  intro σ hσ
  refine lt_of_le_of_ne (mem_Ici.1 (h.subset_Ici hσ)) fun h0 => hg ?_
  have := add_smul_eq_zero_of_isLocalMin_affine (h.isLocalMin σ hσ)
  rwa [← h0, zero_smul, add_zero] at this

/-- The AR1 curve: $\sigma \mapsto -\sigma^{-1} g$ on $(0, \infty)$ is a minimizer curve of
$s \mapsto a + \langle g, s \rangle$ for the order $1$. -/
theorem isMinimizerCurve_affine (a : ℝ) (g : E) :
    IsMinimizerCurve (fun s => a + ⟪g, s⟫) 1 (Ioi 0) (fun σ => -σ⁻¹ • g) where
  nonempty := nonempty_Ioi
  ordConnected := ordConnected_Ioi
  subset_Ici := Ioi_subset_Ici_self
  continuousOn := ((continuousOn_inv₀.mono fun _ hx => (mem_Ioi.1 hx).ne').neg).smul
    continuousOn_const
  isLocalMin _ hσ := (isLocalMin_regularized_affine_iff a g hσ).2 rfl

/-- The AR1 minimizer curves: for $g \ne 0$, $(I, \psi)$ is a maximal minimizer curve of
$s \mapsto a + \langle g, s \rangle$ for the order $1$ if and only if $I = (0, \infty)$ and
$\psi(\sigma) = -\sigma^{-1} g$ on $I$. -/
theorem isMaximalMinimizerCurve_affine_iff (a : ℝ) {g : E} (hg : g ≠ 0) :
    IsMaximalMinimizerCurve (fun s => a + ⟪g, s⟫) 1 I ψ ↔
      I = Ioi 0 ∧ EqOn ψ (fun σ => -σ⁻¹ • g) I := by
  constructor
  · intro h
    have hsub : I ⊆ Ioi 0 := subset_Ioi_of_isMinimizerCurve_affine a hg h.toIsMinimizerCurve
    have heq : EqOn ψ (fun σ => -σ⁻¹ • g) I := fun σ hσ =>
      (isLocalMin_regularized_affine_iff a g (hsub hσ)).1 (h.isLocalMin σ hσ)
    exact ⟨(h.eq_of_le _ _ (isMinimizerCurve_affine a g) hsub heq.symm).symm, heq⟩
  · rintro ⟨rfl, heq⟩
    exact ⟨(isMinimizerCurve_affine a g).congr heq,
      fun J ψ' hJ hIJ _ => (subset_Ioi_of_isMinimizerCurve_affine a hg hJ).antisymm hIJ⟩

end Subproblem

end
