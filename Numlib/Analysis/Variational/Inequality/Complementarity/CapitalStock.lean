/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Numlib.Analysis.Convex.Saddle.Differential
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Discounted optimization and invariant capital stock

A production path starts from a resource stock and uses the preceding period's output plus
an exogenous resource flow. A stationary complementarity certificate bounds the utility of
every feasible path through each finite horizon. For a nonnegative output matrix, the
upper bound on the terminal term tends to zero. This gives optimality for the limit superior
of discounted partial sums, including paths whose utility has no real series sum.
-/

open Complementarity ConvexAnalysis Filter Matrix Set
open scoped Gradient Topology

namespace CapitalStock

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Vec" => EuclideanSpace ℝ

/-- A path is feasible when its activities are nonnegative, the initial activities use
at most the initial stock plus the exogenous flow, and every later period uses at most
the preceding output plus that flow. Periods start at zero. -/
def IsFeasiblePath (A B : Matrix κ ι ℝ) (b b₀ : Vec κ) (z : ℕ → Vec ι) : Prop :=
  (∀ t, z t ∈ nonnegOrthant ι) ∧
    b₀ + b - A.toEuclideanLin (z 0) ∈ nonnegOrthant κ ∧
    ∀ t, B.toEuclideanLin (z t) + b - A.toEuclideanLin (z (t + 1)) ∈ nonnegOrthant κ

omit [DecidableEq κ] in
/-- A production path is feasible exactly when its activities and resource balances satisfy
the coordinate inequalities in each period. -/
theorem isFeasiblePath_iff {A B : Matrix κ ι ℝ} {b b₀ : Vec κ} {z : ℕ → Vec ι} :
    IsFeasiblePath A B b b₀ z ↔
      (∀ t i, 0 ≤ z t i) ∧
      (∀ j, A.toEuclideanLin (z 0) j ≤ b₀ j + b j) ∧
      ∀ t j, A.toEuclideanLin (z (t + 1)) j ≤ B.toEuclideanLin (z t) j + b j := by
  simp only [IsFeasiblePath, mem_nonnegOrthant_iff, PiLp.sub_apply, PiLp.add_apply, sub_nonneg]

/-- Resource surplus $(B-A)x+b$ at stationary activity $x$. -/
noncomputable def resourceSlack (A B : Matrix κ ι ℝ) (b : Vec κ) (x : Vec ι) : Vec κ :=
  (B - A).toEuclideanLin x + b

omit [Fintype κ] [DecidableEq κ] in
/-- The resource slack also equals the resources available for the next period minus the
resources used by the stationary activity. -/
theorem resourceSlack_eq {A B : Matrix κ ι ℝ} {b : Vec κ} {x : Vec ι} :
    resourceSlack A B b x = B.toEuclideanLin x + b - A.toEuclideanLin x := by
  rw [resourceSlack, Matrix.toEuclideanLin_sub_apply]
  abel

/-- Discounted input price minus marginal utility, $(A^T-\rho B^T)y-\nabla u(x)$. -/
noncomputable def stationaritySlack (A B : Matrix κ ι ℝ) (u : Vec ι → ℝ) (ρ : ℝ)
    (x : Vec ι) (y : Vec κ) : Vec ι :=
  -gradient u x + (A.transpose - ρ • B.transpose).toEuclideanLin y

/-- The resource price and activity vectors are complementary to their respective slacks. -/
noncomputable def IsCertificate (A B : Matrix κ ι ℝ) (b : Vec κ) (u : Vec ι → ℝ)
    (ρ : ℝ) (x : Vec ι) (y : Vec κ) : Prop :=
  IsNonlinearSolution (fun _ ↦ resourceSlack A B b x) y ∧
    IsNonlinearSolution (fun _ ↦ stationaritySlack A B u ρ x y) x

omit [DecidableEq ι] in
private theorem constant_isNonlinearSolution_iff {v s : Vec ι} :
    IsNonlinearSolution (fun _ ↦ s) v ↔ v ∈ nonnegOrthant ι ∧ s ∈ nonnegOrthant ι ∧
      inner ℝ v s = 0 := by
  rw [IsNonlinearSolution, isSolution_iff]
  change (v ∈ nonnegOrthant ι ∧ s ∈ (PointedCone.dual (innerₗ (Vec ι))
    (nonnegOrthant ι) : Set _) ∧ inner ℝ v s = 0) ↔ _
  rw [dual_nonnegOrthant]

/-- The combined complementarity field has the stationarity slack followed by the
resource slack. -/
noncomputable def residual (A B : Matrix κ ι ℝ) (b : Vec κ) (u : Vec ι → ℝ)
    (ρ : ℝ) (v : Vec (ι ⊕ κ)) : Vec (ι ⊕ κ) :=
  let x : Vec ι := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
  let y : Vec κ := WithLp.toLp 2 (fun j ↦ v (Sum.inr j))
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp (stationaritySlack A B u ρ x y))
    (WithLp.ofLp (resourceSlack A B b x)))

/-- A packed activity and price vector solves the field's NCP exactly when it is a
stationary complementarity certificate. -/
theorem isNonlinearSolution_residual_iff {A B : Matrix κ ι ℝ} {b : Vec κ} {u : Vec ι → ℝ}
    {ρ : ℝ} {x : Vec ι} {y : Vec κ} :
    IsNonlinearSolution (residual A B b u ρ) (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x)
      (WithLp.ofLp y))) ↔ IsCertificate A B b u ρ x y := by
  simp only [IsCertificate, isNonlinearSolution_iff]
  constructor
  · intro h
    exact ⟨fun j ↦ h (Sum.inr j), fun i ↦ h (Sum.inl i)⟩
  · rintro ⟨hy, hx⟩ (i | j)
    · exact hx i
    · exact hy j

section Utility

variable {X : Type*}

/-- Discounted utility of the first $N$ periods of a path. -/
noncomputable def partialUtility (u : X → ℝ) (ρ : ℝ) (z : ℕ → X) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ρ ^ t * u (z t)

/-- The infinite-horizon objective is the extended-real limit superior of the discounted
partial utilities. -/
noncomputable def limsupUtility (u : X → ℝ) (ρ : ℝ) (z : ℕ → X) : EReal :=
  limsup (fun N ↦ (partialUtility u ρ z N : EReal)) atTop

/-- If the utility series converges to a real number, the objective equals that number. -/
theorem limsupUtility_eq_of_hasSum {u : X → ℝ} {ρ : ℝ} {z : ℕ → X} {c : ℝ}
    (h : HasSum (fun t ↦ ρ ^ t * u (z t)) c) : limsupUtility u ρ z = (c : EReal) := by
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp h.tendsto_sum_nat).limsup_eq

/-- A constant path has discounted utility $u(x)/(1-\rho)$ when $0\le\rho<1$. -/
theorem hasSum_discountedUtility_const {u : X → ℝ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x : X) : HasSum (fun t : ℕ ↦ ρ ^ t * u x) (u x / (1 - ρ)) := by
  simpa only [div_eq_mul_inv, mul_comm] using (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_right (u x)

end Utility

/-- An optimal path from the given initial stock is feasible and has maximal extended-real
limit superior of discounted partial utilities among feasible paths. -/
noncomputable def IsOptimalPath (A B : Matrix κ ι ℝ) (b b₀ : Vec κ) (u : Vec ι → ℝ)
    (ρ : ℝ) (z : ℕ → Vec ι) : Prop :=
  IsFeasiblePath A B b b₀ z ∧
    ∀ w, IsFeasiblePath A B b b₀ w → limsupUtility u ρ w ≤ limsupUtility u ρ z

/-- Activity $x$ is invariant and optimal if the constant path is optimal from its own
reproduced stock $Bx$. -/
noncomputable def IsInvariantOptimalStock (A B : Matrix κ ι ℝ) (b : Vec κ) (u : Vec ι → ℝ)
    (ρ : ℝ) (x : Vec ι) : Prop :=
  IsOptimalPath A B b (B.toEuclideanLin x) u ρ (fun _ ↦ x)

variable {A B : Matrix κ ι ℝ} {b : Vec κ} {u : Vec ι → ℝ} {ρ : ℝ} {x : Vec ι} {y : Vec κ}

/-- A stationary certificate makes the constant path feasible from its own produced stock. -/
theorem IsCertificate.isFeasiblePath_const (h : IsCertificate A B b u ρ x y) :
    IsFeasiblePath A B b (B.toEuclideanLin x) (fun _ ↦ x) := by
  have hx := (constant_isNonlinearSolution_iff.1 h.2).1
  have hr := (constant_isNonlinearSolution_iff.1 h.1).2.1
  rw [resourceSlack_eq] at hr
  exact ⟨fun _ ↦ hx, hr, fun _ ↦ hr⟩

omit [DecidableEq ι] in
private theorem inner_nonneg_of_mem_orthant {v w : Vec ι} (hv : v ∈ nonnegOrthant ι)
    (hw : w ∈ nonnegOrthant ι) : 0 ≤ inner ℝ v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_nonneg_of_nonneg hw hv

omit [DecidableEq κ] in
private theorem output_mem_nonnegOrthant (hB : ∀ j i, 0 ≤ B j i) {v : Vec ι}
    (hv : v ∈ nonnegOrthant ι) : B.toEuclideanLin v ∈ nonnegOrthant κ := by
  intro j
  change 0 ≤ ∑ i, B j i * v i
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB j i) (hv i)

private theorem utility_le_of_certificate (h : IsCertificate A B b u ρ x y)
    (hu : ConcaveOn ℝ Set.univ u) (hd : DifferentiableAt ℝ u x)
    {v : Vec ι} (hv : v ∈ nonnegOrthant ι) :
    u v ≤ u x + inner ℝ y (A.toEuclideanLin (v - x)) -
      ρ * inner ℝ y (B.toEuclideanLin (v - x)) := by
  have ⟨_, hs, hz⟩ := constant_isNonlinearSolution_iff.1 h.2
  have hn := inner_nonneg_of_mem_orthant hs hv
  have he : 0 ≤ inner ℝ (stationaritySlack A B u ρ x y) (v - x) := by
    rw [inner_sub_right, real_inner_comm x (stationaritySlack A B u ρ x y), hz, sub_zero]
    exact hn
  simp only [stationaritySlack, Matrix.toEuclideanLin_sub_apply, Matrix.toEuclideanLin_smul_apply,
    inner_add_left, inner_neg_left, inner_sub_left, real_inner_smul_left,
    Matrix.toEuclideanLin_transpose_inner_left] at he
  have ht := le_add_of_hasFDerivAt_of_concaveOn isOpen_univ hu (mem_univ x)
    hd.hasGradientAt.hasFDerivAt (mem_univ v)
  rw [InnerProductSpace.toDual_apply_apply] at ht
  linarith

private theorem resource_shadowPrice_le_of_certificate (h : IsCertificate A B b u ρ x y)
    {v w : Vec ι} (hstep : B.toEuclideanLin v + b - A.toEuclideanLin w ∈ nonnegOrthant κ) :
    inner ℝ y (A.toEuclideanLin (w - x)) ≤ inner ℝ y (B.toEuclideanLin (v - x)) := by
  have ⟨hy, _, hz⟩ := constant_isNonlinearSolution_iff.1 h.1
  have hp := inner_nonneg_of_mem_orthant hy hstep
  rw [resourceSlack_eq] at hz
  simp only [inner_sub_right, inner_add_right] at hp hz
  simp only [map_sub, inner_sub_right]
  linarith

/-- A feasible path's discounted utility through period $N+1$ is at most the constant path's
utility through that period minus the discounted shadow value of the difference between their
terminal outputs. Only nonnegativity of the discount factor is needed for this finite bound. -/
theorem IsCertificate.partialUtility_le_sub_terminal (h : IsCertificate A B b u ρ x y)
    (hu : ConcaveOn ℝ Set.univ u) (hd : DifferentiableAt ℝ u x) (hρ : 0 ≤ ρ)
    {z : ℕ → Vec ι} (hz : IsFeasiblePath A B b (B.toEuclideanLin x) z) (N : ℕ) :
    partialUtility u ρ z (N + 1) ≤ partialUtility u ρ (fun _ ↦ x) (N + 1) -
      ρ ^ (N + 1) * inner ℝ y (B.toEuclideanLin (z N - x)) := by
  let p : ℕ → ℝ
    | 0 => 0
    | t + 1 => inner ℝ y (B.toEuclideanLin (z t - x))
  have hstep (t : ℕ) : u (z t) ≤ u x + p t - ρ * p (t + 1) := by
    have hutility := utility_le_of_certificate h hu hd (hz.1 t)
    cases t with
    | zero =>
        have hr := resource_shadowPrice_le_of_certificate h hz.2.1
        rw [sub_self, map_zero, inner_zero_right] at hr
        change u (z 0) ≤ u x + 0 - ρ * inner ℝ y (B.toEuclideanLin (z 0 - x))
        linarith
    | succ t =>
        have hr := resource_shadowPrice_le_of_certificate h (hz.2.2 t)
        change u (z (t + 1)) ≤ u x + inner ℝ y (B.toEuclideanLin (z t - x)) -
          ρ * inner ℝ y (B.toEuclideanLin (z (t + 1) - x))
        linarith
  have htel (n : ℕ) : partialUtility u ρ z n ≤ partialUtility u ρ (fun _ ↦ x) n - ρ ^ n * p n := by
    induction n with
    | zero => simp [partialUtility, p]
    | succ n ih =>
        have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hρ n)
        simp only [partialUtility, Finset.sum_range_succ, pow_succ ρ n]
        unfold partialUtility at ih
        linarith only [ih, hs]
  exact htel (N + 1)

/-- With nonnegative output technology, the finite-horizon bound has a terminal error at most
$\rho^N\langle y,Bx\rangle$, independently of the comparison path. -/
theorem IsCertificate.partialUtility_le_add_terminal (h : IsCertificate A B b u ρ x y)
    (hu : ConcaveOn ℝ Set.univ u) (hd : DifferentiableAt ℝ u x) (hρ : 0 ≤ ρ)
    (hB : ∀ j i, 0 ≤ B j i) {z : ℕ → Vec ι}
    (hz : IsFeasiblePath A B b (B.toEuclideanLin x) z) (N : ℕ) :
    partialUtility u ρ z N ≤ partialUtility u ρ (fun _ ↦ x) N +
      ρ ^ N * inner ℝ y (B.toEuclideanLin x) := by
  have hy := (constant_isNonlinearSolution_iff.1 h.1).1
  cases N with
  | zero =>
      have hx := (constant_isNonlinearSolution_iff.1 h.2).1
      simpa [partialUtility] using inner_nonneg_of_mem_orthant hy (output_mem_nonnegOrthant hB hx)
  | succ N =>
      have hle := h.partialUtility_le_sub_terminal hu hd hρ hz N
      have hpos := mul_nonneg (pow_nonneg hρ (N + 1))
        (inner_nonneg_of_mem_orthant hy (output_mem_nonnegOrthant hB (hz.1 N)))
      rw [map_sub, inner_sub_right] at hle
      linarith only [hle, hpos]

/-- A complementarity certificate implies optimality of the invariant stock when the output
matrix is nonnegative and the discount is less than one. -/
theorem IsCertificate.isInvariantOptimalStock (h : IsCertificate A B b u ρ x y)
    (hu : ConcaveOn ℝ Set.univ u) (hd : DifferentiableAt ℝ u x) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hB : ∀ j i, 0 ≤ B j i) : IsInvariantOptimalStock A B b u ρ x := by
  refine ⟨h.isFeasiblePath_const, fun z hz ↦ ?_⟩
  have hsum := hasSum_discountedUtility_const (u := u) hρ₀ hρ₁ x
  have herror : Tendsto (fun n : ℕ ↦ ρ ^ n * inner ℝ y (B.toEuclideanLin x)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const
      (inner ℝ y (B.toEuclideanLin x))
  have hbound : Tendsto (fun n : ℕ ↦ partialUtility u ρ (fun _ ↦ x) n +
      ρ ^ n * inner ℝ y (B.toEuclideanLin x)) atTop (𝓝 (u x / (1 - ρ))) := by
    simpa only [partialUtility, add_zero] using hsum.tendsto_sum_nat.add herror
  rw [limsupUtility_eq_of_hasSum hsum]
  calc
    limsupUtility u ρ z ≤ limsup (fun n : ℕ ↦ ((partialUtility u ρ (fun _ ↦ x) n +
        ρ ^ n * inner ℝ y (B.toEuclideanLin x) : ℝ) : EReal)) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2
        (h.partialUtility_le_add_terminal hu hd hρ₀ hB hz n))
    _ = ((u x / (1 - ρ) : ℝ) : EReal) :=
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hbound).limsup_eq

omit [DecidableEq κ] in
/-- Every feasible path whose discounted utility has a real sum has utility at most
that of an invariant optimal stock. -/
theorem IsInvariantOptimalStock.tsum_le (h : IsInvariantOptimalStock A B b u ρ x)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {z : ℕ → Vec ι}
    (hz : IsFeasiblePath A B b (B.toEuclideanLin x) z)
    (hs : Summable fun t : ℕ ↦ ρ ^ t * u (z t)) :
    (∑' t : ℕ, ρ ^ t * u (z t)) ≤ u x / (1 - ρ) := by
  have hl := h.2 z hz
  rw [limsupUtility_eq_of_hasSum hs.hasSum,
    limsupUtility_eq_of_hasSum (hasSum_discountedUtility_const (u := u) hρ₀ hρ₁ x)] at hl
  exact EReal.coe_le_coe_iff.1 hl

end CapitalStock
