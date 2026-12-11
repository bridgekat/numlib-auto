/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.CapitalStock

/-!
# An invariant capital-stock model

Section 1.4.4 of [facchinei2003finite] seeks a constant activity path that optimizes
infinite-horizon discounted utility from its own reproduced resource stock. The two
complementarity conditions certify the finite-horizon inequalities and optimality.

The comparison series need not converge in $\mathbb{R}$. The formal objective uses the
extended-real limit superior of the discounted partial sums. For a convergent utility
series it gives the usual discounted comparison.
-/

open Complementarity Filter
open scoped Gradient Topology

namespace FacchineiPang.Chapter01

variable {m n : ℕ}
local notation "Activity" => EuclideanSpace ℝ (Fin n)
local notation "Resource" => EuclideanSpace ℝ (Fin m)
local notation "Technology" => Matrix (Fin m) (Fin n) ℝ

/-- Feasibility in the problem $\mathrm{P}(b_0)$ of [facchinei2003finite], with periods
indexed from zero. The vector $b$ is the exogenous flow and $b_0$ is the initial stock. -/
abbrev isCapitalStockFeasiblePath (A B : Technology) (b b₀ : Resource) (z : ℕ → Activity) :
    Prop := CapitalStock.IsFeasiblePath A B b b₀ z

/-- A solution of the discounted production problem $\mathrm{P}(b_0)$ described in §1.4.4
of [facchinei2003finite], with utility defined by the limit superior of partial sums. -/
noncomputable abbrev isCapitalStockOptimalPath (A B : Technology) (b b₀ : Resource)
    (u : Activity → ℝ) (ρ : ℝ) (z : ℕ → Activity) : Prop :=
  CapitalStock.IsOptimalPath A B b b₀ u ρ z

/-- An invariant optimal capital stock in §1.4.4 of [facchinei2003finite] is a stationary
activity whose constant path optimizes discounted utility from initial stock $Bx$. -/
noncomputable abbrev isInvariantOptimalCapitalStock (A B : Technology) (b : Resource)
    (u : Activity → ℝ) (ρ : ℝ) (x : Activity) : Prop :=
  CapitalStock.IsInvariantOptimalStock A B b u ρ x

/-- **Equation (1.4.16)** of [facchinei2003finite]. The resource price $y$ is nonnegative
and complementary to the nonnegative stationary surplus $(B-A)x+b$. -/
noncomputable abbrev equation_1_4_16 (A B : Technology) (b : Resource) (x : Activity)
    (y : Resource) : Prop :=
  IsNonlinearSolution (fun _ ↦ CapitalStock.resourceSlack A B b x) y

/-- **Equation (1.4.17)** of [facchinei2003finite]. The activity $x$ is nonnegative and
complementary to the nonnegative slack $-\nabla u(x)+(A^T-\rho B^T)y$. -/
noncomputable abbrev equation_1_4_17 (A B : Technology) (u : Activity → ℝ) (ρ : ℝ)
    (x : Activity) (y : Resource) : Prop :=
  IsNonlinearSolution (fun _ ↦ CapitalStock.stationaritySlack A B u ρ x y) x

/-- **Equation (1.4.18)** of [facchinei2003finite]. The combined complementarity field
on $(x,y)$ returns the activity slack followed by the resource slack. -/
noncomputable abbrev equation_1_4_18 (A B : Technology) (b : Resource) (u : Activity → ℝ)
    (ρ : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  CapitalStock.residual A B b u ρ

/-- The NCP of Equation (1.4.18) holds exactly when both complementary slack systems
(1.4.16) and (1.4.17) hold. -/
theorem equation_1_4_18_iff {A B : Technology} {b : Resource} {u : Activity → ℝ} {ρ : ℝ}
    {x : Activity} {y : Resource} :
    IsNonlinearSolution (equation_1_4_18 A B b u ρ)
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp y))) ↔
    equation_1_4_16 A B b x y ∧ equation_1_4_17 A B u ρ x y :=
  CapitalStock.isNonlinearSolution_residual_iff

/-- **Proposition 1.4.5** of [facchinei2003finite]. If output technology is nonnegative,
utility is concave and continuously differentiable, and the discount lies in $(0,1)$,
then (1.4.16) and (1.4.17) certify that $x$ is an invariant optimal capital stock.

The proof on printed page 41 passes to a real series without a convergence
hypothesis. The formal conclusion compares extended-real limits superior of partial sums.
It gives the ordinary series comparison for every feasible path with convergent utility. -/
theorem proposition_1_4_5 {A B : Technology} {b : Resource} {u : Activity → ℝ} {ρ : ℝ}
    {x : Activity} {y : Resource} (hB : ∀ j i, 0 ≤ B j i)
    (hu : ConcaveOn ℝ Set.univ u) (hd : ContDiff ℝ 1 u) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (h₁ : equation_1_4_16 A B b x y) (h₂ : equation_1_4_17 A B u ρ x y) :
    isInvariantOptimalCapitalStock A B b u ρ x :=
  CapitalStock.IsCertificate.isInvariantOptimalStock ⟨h₁, h₂⟩ hu ((hd.differentiable one_ne_zero) x)
    hρ₀.le hρ₁ hB

/-- The finite-horizon bounds in the proof of Proposition 1.4.5. The exact terminal term
uses the difference between the two terminal outputs, and entrywise nonnegativity of
$B$ bounds it by $\rho^{N+1}\langle y,Bx\rangle$. -/
theorem proposition_1_4_5_partialUtility {A B : Technology} {b : Resource} {u : Activity → ℝ}
    {ρ : ℝ} {x : Activity} {y : Resource} (hB : ∀ j i, 0 ≤ B j i)
    (hu : ConcaveOn ℝ Set.univ u) (hd : ContDiff ℝ 1 u) (hρ₀ : 0 < ρ)
    (h₁ : equation_1_4_16 A B b x y) (h₂ : equation_1_4_17 A B u ρ x y)
    {z : ℕ → Activity} (hz : isCapitalStockFeasiblePath A B b (B.toEuclideanLin x) z) (N : ℕ) :
    CapitalStock.partialUtility u ρ z (N + 1) ≤
      CapitalStock.partialUtility u ρ (fun _ ↦ x) (N + 1) -
        ρ ^ (N + 1) * inner ℝ y (B.toEuclideanLin (z N - x)) ∧
    CapitalStock.partialUtility u ρ z (N + 1) ≤
      CapitalStock.partialUtility u ρ (fun _ ↦ x) (N + 1) +
        ρ ^ (N + 1) * inner ℝ y (B.toEuclideanLin x) := by
  have hc : CapitalStock.IsCertificate A B b u ρ x y := ⟨h₁, h₂⟩
  have hdx := (hd.differentiable one_ne_zero) x
  exact ⟨hc.partialUtility_le_sub_terminal hu hdx hρ₀.le hz N,
    hc.partialUtility_le_add_terminal hu hdx hρ₀.le hB hz (N + 1)⟩

/-- With a convergent utility series, the comparison in the proof of Proposition 1.4.5
holds for the real discounted sum. The constant path has value $u(x)/(1-\rho)$. -/
theorem proposition_1_4_5_tsum {A B : Technology} {b : Resource} {u : Activity → ℝ} {ρ : ℝ}
    {x : Activity} {y : Resource} (hB : ∀ j i, 0 ≤ B j i)
    (hu : ConcaveOn ℝ Set.univ u) (hd : ContDiff ℝ 1 u) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (h₁ : equation_1_4_16 A B b x y) (h₂ : equation_1_4_17 A B u ρ x y)
    {z : ℕ → Activity} (hz : isCapitalStockFeasiblePath A B b (B.toEuclideanLin x) z)
    (hs : Summable fun t : ℕ ↦ ρ ^ t * u (z t)) :
    (∑' t : ℕ, ρ ^ t * u (z t)) ≤ u x / (1 - ρ) :=
  (proposition_1_4_5 hB hu hd hρ₀ hρ₁ h₁ h₂).tsum_le hρ₀.le hρ₁ hz hs

/-- The assumptions of Proposition 1.4.5 allow a feasible path whose utility series has
no real sum. In one dimension with zero technology and resources, discount $1/2$, and
utility $u(z)=-z$, the path with activities $2^t$ has discounted term $-1$ in every period. -/
theorem proposition_1_4_5_nonsummable_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u : E →L[ℝ] ℝ := -EuclideanSpace.proj (0 : Fin 1)
    let z : ℕ → E := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ) ^ t)
    (∀ j i, 0 ≤ Z j i) ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      ConcaveOn ℝ Set.univ u ∧ ContDiff ℝ 1 u ∧
      equation_1_4_16 Z Z 0 0 0 ∧ equation_1_4_17 Z Z u (1 / 2) 0 0 ∧
      isCapitalStockFeasiblePath Z Z 0 0 z ∧
      ¬ Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * u (z t)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u : E →L[ℝ] ℝ := -EuclideanSpace.proj (0 : Fin 1)
  let z : ℕ → E := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ) ^ t)
  change (∀ j i, 0 ≤ Z j i) ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
    ConcaveOn ℝ Set.univ u ∧ ContDiff ℝ 1 u ∧
    equation_1_4_16 Z Z 0 0 0 ∧ equation_1_4_17 Z Z u (1 / 2) 0 0 ∧
    isCapitalStockFeasiblePath Z Z 0 0 z ∧ ¬ Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * u (z t))
  have hgrad : HasGradientAt (u : E → ℝ) (-EuclideanSpace.single 0 1) 0 := by
    apply hasGradientAt_iff_hasFDerivAt.2
    have he : InnerProductSpace.toDual ℝ E (-EuclideanSpace.single 0 1) = u := by
      ext w
      rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, EuclideanSpace.inner_single_left]
      change -(star (1 : ℝ) * w 0) = -(w 0)
      rw [star_one, one_mul]
    rw [he]
    exact u.hasFDerivAt
  refine ⟨by simp [Z], by norm_num, u.toLinearMap.concaveOn convex_univ, u.contDiff,
    ?_, ?_, ?_, ?_⟩
  · apply isNonlinearSolution_iff.2
    intro j
    simp [CapitalStock.resourceSlack_eq, Z]
  · apply isNonlinearSolution_iff.2
    intro i
    rw [show CapitalStock.stationaritySlack Z Z u (1 / 2) 0 0 = EuclideanSpace.single 0 1 by
      rw [CapitalStock.stationaritySlack, hgrad.gradient, neg_neg, map_zero, add_zero]]
    simp [Fin.eq_zero i]
  · apply CapitalStock.isFeasiblePath_iff.2
    refine ⟨fun t i ↦ pow_nonneg (by norm_num) t, ?_, ?_⟩
    · intro j
      simp [Z]
    · intro t j
      simp [Z]
  · intro h
    have he : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * u (z t)) = fun _ ↦ (-1 : ℝ) := by
      funext t
      change (1 / 2 : ℝ) ^ t * -(2 ^ t) = -1
      rw [mul_neg, ← mul_pow]
      norm_num
    have ht := h.tendsto_atTop_zero
    rw [he] at ht
    have hbad := tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) ht
    norm_num at hbad

end FacchineiPang.Chapter01
