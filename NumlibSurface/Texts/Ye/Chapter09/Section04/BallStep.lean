/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.PiLp
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.LinearAlgebra.Matrix.SaddlePoint.NullSpaceReduction
import Numlib.Optimization.Subproblem.TrustRegion
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram

/-!
# Ye, Section 9.4.1: The scaled quadratic ball problem

Diagonal scaling gives a quadratic model on the kernel of the scaled
constraint matrix. An orthonormal frame for this kernel reduces the
subproblem to an ordinary Euclidean trust region. A negative curvature
direction forces a positive multiplier and an active radius.
-/

open Matrix Set Metric WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Ye

variable {m n r : Type*} [Fintype n]

/-- **§9.4.1** of [ye1997interior], problem (BQP). The Hessian in
scaled step coordinates is $XQX$. -/
def indefiniteQpScaledHessian [DecidableEq n] (Q : Matrix n n ℝ) (x : n → ℝ) : Matrix n n ℝ :=
  diagonal x * Q * diagonal x

/-- **§9.4.1** of [ye1997interior], problem (BQP). The scaled linear
coefficient is $X(Qx+c)-(Delta/
u)e$. -/
noncomputable def indefiniteQpScaledGradient [DecidableEq n] (Q : Matrix n n ℝ)
    (c x : n → ℝ) (Δ ν : ℝ) : n → ℝ :=
  diagonal x *ᵥ (Q *ᵥ x + c) - (Δ / ν) • 1

/-- **§9.4.1** of [ye1997interior], problem (BQP). A scaled step satisfies
the homogeneous equality and has Euclidean norm at most $alpha$. -/
def indefiniteQpScaledFeasible (A : Matrix m n ℝ) (α : ℝ) : Set (n → ℝ) :=
  {d | A *ᵥ d = 0 ∧ ‖(toLp 2 d : EuclideanSpace ℝ n)‖ ≤ α}

/-- **§9.4.1** of [ye1997interior], problem (BHP). The columns of the
kernel frame are orthonormal, belong to the kernel, and span that kernel. -/
def indefiniteQpKernelFrame [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (N : Matrix n r ℝ) : Prop :=
  Nᵀ * N = 1 ∧ A * N = 0 ∧ ∀ d, A *ᵥ d = 0 → ∃ v, N *ᵥ v = d

/-- **Equation (9.36)** of [ye1997interior]. A multiplier for the
equality-constrained scaled ball problem has shifted stationarity,
nonnegative shifted curvature on the kernel, and ball complementarity. -/
def indefiniteQpBallStep [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (H : Matrix n n ℝ) (g d : n → ℝ) (α μ : ℝ) (y : m → ℝ) : Prop :=
  d ∈ indefiniteQpScaledFeasible A α ∧ 0 ≤ μ ∧
    (H + μ • (1 : Matrix n n ℝ)) *ᵥ d - Aᵀ *ᵥ y = -g ∧
    (∀ v, A *ᵥ v = 0 → 0 ≤ v ⬝ᵥ ((H + μ • (1 : Matrix n n ℝ)) *ᵥ v)) ∧
    μ * (‖(toLp 2 d : EuclideanSpace ℝ n)‖ - α) = 0

/-- Under negative kernel curvature, a nonnegative shifted model is
possible only with a strictly positive multiplier and an active radius. -/
theorem indefiniteQpBallStep_boundary [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {H : Matrix n n ℝ} {g d : n → ℝ} {α μ : ℝ} {y : m → ℝ}
    (hstep : indefiniteQpBallStep A H g d α μ y)
    (hneg : ∃ v, A *ᵥ v = 0 ∧ v ⬝ᵥ (H *ᵥ v) < 0) :
    0 < μ ∧ ‖(toLp 2 d : EuclideanSpace ℝ n)‖ = α := by
  obtain ⟨_, hμ, _, hpos, hcomp⟩ := hstep
  obtain ⟨v, hv, hvneg⟩ := hneg
  have hμne : μ ≠ 0 := by
    intro he
    have h := hpos v hv
    rw [he, zero_smul, add_zero] at h
    exact (not_lt_of_ge h) hvneg
  exact ⟨lt_of_le_of_ne hμ hμne.symm, sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hμne)⟩

/-- **§9.4.1** of [ye1997interior]. The kernel frame transports the
Euclidean radius and the objective to the reduced quadratic ball problem. -/
theorem indefiniteQpBallStep_reduction [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame A N)
    (H : Matrix n n ℝ) (g : n → ℝ) (α : ℝ) (v : r → ℝ) :
    (N *ᵥ v ∈ indefiniteQpScaledFeasible A α ↔ ‖(toLp 2 v : EuclideanSpace ℝ r)‖ ≤ α) ∧
    quadraticProgramObjective H g (N *ᵥ v) =
      quadraticProgramObjective (Nᵀ * H * N) (Nᵀ *ᵥ g) v := by
  have hnorm : ‖(toLp 2 (N *ᵥ v) : EuclideanSpace ℝ n)‖ =
      ‖(toLp 2 v : EuclideanSpace ℝ r)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dotProduct_self_eq_norm_sq, ← dotProduct_self_eq_norm_sq, dotProduct_comm (N *ᵥ v),
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hN.1, one_mulVec]
  have heq : A *ᵥ (N *ᵥ v) = 0 := by rw [mulVec_mulVec, hN.2.1, zero_mulVec]
  refine ⟨⟨fun h ↦ hnorm ▸ h.2, fun h ↦ ⟨heq, hnorm.symm ▸ h⟩⟩, ?_⟩
  have hquad : (N *ᵥ v) ⬝ᵥ (H *ᵥ (N *ᵥ v)) = v ⬝ᵥ ((Nᵀ * H * N) *ᵥ v) := by
    rw [dotProduct_comm (N *ᵥ v), dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm v, mulVec_mulVec, mulVec_mulVec]
  have hlin : g ⬝ᵥ (N *ᵥ v) = (Nᵀ *ᵥ g) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  simp only [quadraticProgramObjective, hquad, hlin]

/-- The isometric kernel parametrization preserves global minimization. -/
theorem indefiniteQpBallStep_reduced_isMinOn [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame A N)
    (H : Matrix n n ℝ) (g : n → ℝ) (α : ℝ) (v : r → ℝ) :
    IsMinOn (quadraticProgramObjective H g) (indefiniteQpScaledFeasible A α) (N *ᵥ v) ↔
    IsMinOn (quadraticProgramObjective (Nᵀ * H * N) (Nᵀ *ᵥ g))
      {w | ‖(toLp 2 w : EuclideanSpace ℝ r)‖ ≤ α} v := by
  have hev (w : r → ℝ) := indefiniteQpBallStep_reduction hN H g α w
  constructor
  · intro h
    apply isMinOn_iff.mpr
    intro w hw
    have hh := isMinOn_iff.mp h _ ((hev w).1.mpr hw)
    rw [(hev v).2, (hev w).2] at hh
    exact hh
  · intro h
    apply isMinOn_iff.mpr
    intro d hd
    obtain ⟨w, rfl⟩ := hN.2.2 d hd.1
    rw [(hev v).2, (hev w).2]
    exact isMinOn_iff.mp h w ((hev w).1.mp hd)

/-- Euclidean coordinates identify the quadratic program objective with the trust-region model. -/
theorem euclideanQuadModel_eq_quadraticProgramObjective [Fintype r] [DecidableEq r]
    (H : Matrix r r ℝ) (g v : r → ℝ) :
    Subproblem.quadModel (toLp 2 g) (toEuclideanCLM (n := r) (𝕜 := ℝ) H) (toLp 2 v) =
      quadraticProgramObjective H g v := by
  simp only [Subproblem.quadModel, quadraticProgramObjective, toEuclideanCLM_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [dotProduct_comm v g, dotProduct_comm (H *ᵥ v) v, add_comm]

/-- **Equation (9.37)** of [ye1997interior]. The Euclidean trust-region
certificate and the matrix certificate use the same fixed shift. -/
theorem indefiniteQpReduced_isTrustRegionMultiplier_iff [Fintype r] [DecidableEq r]
    {H : Matrix r r ℝ} (hH : H.IsSymm) {g v : r → ℝ} {α μ : ℝ} :
    Subproblem.IsTrustRegionMultiplier (toLp 2 g) (toEuclideanCLM (n := r) (𝕜 := ℝ) H)
      α (toLp 2 v) μ ↔
      0 ≤ μ ∧ (H + μ • (1 : Matrix r r ℝ)) *ᵥ v = -g ∧
        (H + μ • (1 : Matrix r r ℝ)).PosSemidef ∧
        μ * (‖(toLp 2 v : EuclideanSpace ℝ r)‖ - α) = 0 := by
  let T := toEuclideanCLM (n := r) (𝕜 := ℝ) H
  have hT : toEuclideanCLM (n := r) (𝕜 := ℝ) (H + μ • (1 : Matrix r r ℝ)) =
      T + μ • (1 : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) := by
    exact toEuclideanCLM_add_smul_one H μ
  have hshift :
      (T + μ • (1 : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r)) (toLp 2 v) =
        -(toLp 2 g : EuclideanSpace ℝ r) ↔ (H + μ • (1 : Matrix r r ℝ)) *ᵥ v = -g := by
    rw [← hT, toEuclideanCLM_toLp, ← toLp_neg]
    exact (WithLp.equiv 2 (r → ℝ)).symm.injective.eq_iff
  have hpos :
      ((T + μ • (1 : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) : _) :
        EuclideanSpace ℝ r →ₗ[ℝ] EuclideanSpace ℝ r).IsPositive ↔
        (H + μ • (1 : Matrix r r ℝ)).PosSemidef := by
    rw [← hT, LinearMap.isPositive_iff, posSemidef_iff_dotProduct_mulVec]
    have hh : (H + μ • (1 : Matrix r r ℝ)).IsHermitian := by
      rw [isHermitian_iff_isSymm]
      simp [Matrix.IsSymm, hH.eq]
    refine ⟨fun ⟨_, hp⟩ ↦ ⟨hh, ?_⟩, fun ⟨_, hp⟩ ↦ ⟨?_, ?_⟩⟩
    · intro u
      simpa only [ContinuousLinearMap.coe_coe, toEuclideanCLM_toLp,
        EuclideanSpace.inner_toLp_toLp, star_trivial] using hp (toLp 2 u)
    · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
    · intro u
      obtain ⟨w, rfl⟩ := (WithLp.equiv 2 (r → ℝ)).symm.surjective u
      change 0 ≤ ⟪toEuclideanCLM (n := r) (𝕜 := ℝ) (H + μ • 1) (toLp 2 w),
        toLp 2 w⟫
      simpa only [toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial] using hp w
  exact ⟨fun h ↦ ⟨h.nonneg, hshift.mp h.shifted, hpos.mp h.isPositive, h.complementarity⟩,
    fun ⟨hn, hs, hp, hc⟩ ↦ ⟨hn, hshift.mpr hs, hpos.mpr hp, hc⟩⟩

/-- **Equation (9.37)** of [ye1997interior]. The reduced Euclidean
quadratic ball problem has the standard trust-region characterization. -/
theorem indefiniteQpBallStep_reduced_iff [Fintype r] [DecidableEq r]
    {H : Matrix r r ℝ} (hH : H.IsSymm) (g : r → ℝ) {α : ℝ} (hα : 0 < α)
    {v : r → ℝ} (hv : ‖(toLp 2 v : EuclideanSpace ℝ r)‖ ≤ α) :
    IsMinOn (quadraticProgramObjective H g) {w | ‖(toLp 2 w : EuclideanSpace ℝ r)‖ ≤ α} v ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (H + μ • (1 : Matrix r r ℝ)) *ᵥ v = -g ∧
        (H + μ • (1 : Matrix r r ℝ)).PosSemidef ∧
          μ * (‖(toLp 2 v : EuclideanSpace ℝ r)‖ - α) = 0 := by
  let T := toEuclideanCLM (n := r) (𝕜 := ℝ) H
  have hsym : (T : EuclideanSpace ℝ r →ₗ[ℝ] EuclideanSpace ℝ r).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
  have htrans :
      IsMinOn (quadraticProgramObjective H g) {w | ‖(toLp 2 w : EuclideanSpace ℝ r)‖ ≤ α} v ↔
      IsMinOn (Subproblem.quadModel (toLp 2 g) T) (closedBall 0 α) (toLp 2 v) := by
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro h w hw
      obtain ⟨u, rfl⟩ := (WithLp.equiv 2 (r → ℝ)).symm.surjective w
      rw [mem_closedBall_zero_iff] at hw
      change Subproblem.quadModel (toLp 2 g) T (toLp 2 v) ≤
        Subproblem.quadModel (toLp 2 g) T (toLp 2 u)
      simpa only [T, euclideanQuadModel_eq_quadraticProgramObjective] using h u hw
    · intro h w hw
      have ht := h (toLp 2 w) (mem_closedBall_zero_iff.mpr hw)
      simpa only [T, euclideanQuadModel_eq_quadraticProgramObjective] using ht
  rw [htrans, Subproblem.isMinOn_closedBall_iff hsym hα hv]
  exact exists_congr fun μ ↦ indefiniteQpReduced_isTrustRegionMultiplier_iff hH

/-- **Equation (9.38)** of [ye1997interior]. The reduced stationarity
residual is the scaled dual slack minus the uniform barrier term. -/
theorem indefiniteQp_scaledResidual_eq [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c x d : n → ℝ)
    (y : m → ℝ) (Δ ν : ℝ) :
    indefiniteQpScaledHessian Q x *ᵥ d + indefiniteQpScaledGradient Q c x Δ ν -
        (A * diagonal x)ᵀ *ᵥ y =
      diagonal x *ᵥ (Q *ᵥ (x + diagonal x *ᵥ d) + c - Aᵀ *ᵥ y) -
        (Δ / ν) • (1 : n → ℝ) := by
  simp only [indefiniteQpScaledHessian, indefiniteQpScaledGradient, transpose_mul,
    diagonal_transpose, mulVec_mulVec, mulVec_sub, mulVec_add, Matrix.mul_assoc]
  abel

/-- **Equation (9.39)** of [ye1997interior]. The stationarity residual is
the scaled step multiplied by the negative trust-region multiplier. -/
theorem indefiniteQpBallStep_residual_eq [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {H : Matrix n n ℝ} {g d : n → ℝ} {α μ : ℝ} {y : m → ℝ}
    (hstep : indefiniteQpBallStep A H g d α μ y) :
    H *ᵥ d + g - Aᵀ *ᵥ y = -μ • d := by
  have h := hstep.2.2.1
  rw [add_mulVec, smul_mulVec, one_mulVec] at h
  have h' := congrArg (fun u : n → ℝ ↦ u + g) h
  simp only [neg_add_cancel] at h'
  rw [neg_smul]
  calc
    _ = ((H *ᵥ d + μ • d) - Aᵀ *ᵥ y + g) - μ • d := by abel
    _ = _ := by rw [h']; simp

/-- **Equation (9.40)** of [ye1997interior]. A successful ball solve
decreases its model by at least half the product of the multiplier and
the squared radius. -/
theorem indefiniteQpBallStep_model_le [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {H : Matrix n n ℝ} {g d : n → ℝ} {α μ : ℝ} {y : m → ℝ}
    (hstep : indefiniteQpBallStep A H g d α μ y) :
    quadraticProgramObjective H g d ≤ - μ * α ^ 2 / 2 := by
  have hkernel : (Aᵀ *ᵥ y) ⬝ᵥ d = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hstep.1.1,
      zero_dotProduct]
  have hshift := congrArg (fun v : n → ℝ ↦ v ⬝ᵥ d) hstep.2.2.1
  simp only [sub_dotProduct, add_mulVec, smul_mulVec, one_mulVec, add_dotProduct,
    smul_dotProduct, neg_dotProduct, smul_eq_mul, hkernel, sub_zero] at hshift
  have hcurv := hstep.2.2.2.1 d hstep.1.1
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hcurv
  have hquad : μ * (d ⬝ᵥ d) = μ * α ^ 2 := by
    rw [dotProduct_self_eq_norm_sq]
    rcases mul_eq_zero.mp hstep.2.2.2.2 with hμ | hα
    · simp [hμ]
    · rw [sub_eq_zero.mp hα]
  change (1 / 2) * (d ⬝ᵥ (H *ᵥ d)) + g ⬝ᵥ d ≤ _
  rw [dotProduct_comm (H *ᵥ d), hquad] at hshift
  rw [hquad] at hcurv
  linarith only [hshift, hcurv]

/-- **Equation (9.39)** of [ye1997interior]. The scaled residual norm is
the multiplier times the ball radius, including at multiplier zero. -/
theorem indefiniteQpBallStep_residual_norm [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {H : Matrix n n ℝ} {g d : n → ℝ} {α μ : ℝ} {y : m → ℝ}
    (hstep : indefiniteQpBallStep A H g d α μ y) :
    ‖(toLp 2 (H *ᵥ d + g - Aᵀ *ᵥ y) : EuclideanSpace ℝ n)‖ = μ * α := by
  rw [indefiniteQpBallStep_residual_eq hstep, toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hstep.2.1]
  exact sub_eq_zero.mp (by rw [← mul_sub]; exact hstep.2.2.2.2)

private theorem indefiniteQpKernelFrame_isNullBasis [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame A N) :
    IsNullBasis A N := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have h := congrArg (fun w ↦ Nᵀ *ᵥ w) huv
    simpa only [mulVec_mulVec, hN.1, one_mulVec] using h
  · ext d
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ u, N *ᵥ u = d) ↔ A *ᵥ d = 0
    refine ⟨?_, hN.2.2 d⟩
    rintro ⟨u, rfl⟩
    rw [mulVec_mulVec, hN.2.1, zero_mulVec]

/-- **Equations (9.36)–(9.37)** of [ye1997interior]. A reduced shifted
stationarity solve lifts to the equality-constrained stationarity equation
with the same shift. This also applies to shifts from inside the ball. -/
theorem indefiniteQpKernelFrame_exists_shiftMultiplier [Fintype m] [Fintype r]
    [DecidableEq n] [DecidableEq r] {A : Matrix m n ℝ} {N : Matrix n r ℝ}
    (hN : indefiniteQpKernelFrame A N) {H : Matrix n n ℝ} {g : n → ℝ} {v : r → ℝ}
    {μ : ℝ} (h : (Nᵀ * H * N + μ • (1 : Matrix r r ℝ)) *ᵥ v = -(Nᵀ *ᵥ g)) :
    ∃ y, (H + μ • (1 : Matrix n n ℝ)) *ᵥ (N *ᵥ v) - Aᵀ *ᵥ y = -g := by
  let T : Matrix n n ℝ := H + μ • 1
  let U : Matrix r r ℝ := Nᵀ * H * N + μ • 1
  have hU : Nᵀ * T * N = U := by
    simp [T, U, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hN.1]
  have hproj : Nᵀ *ᵥ (T *ᵥ (N *ᵥ v)) = U *ᵥ v := by
    rw [← hU, mulVec_mulVec, mulVec_mulVec]
  let w := T *ᵥ (N *ᵥ v) + g
  have hw : Nᵀ *ᵥ w = 0 := by
    change U *ᵥ v = -(Nᵀ *ᵥ g) at h
    simp only [w, mulVec_add, hproj, h, neg_add_cancel]
  obtain ⟨y, hy⟩ := Matrix.exists_transpose_mulVec_eq_of_nullBasis
    (indefiniteQpKernelFrame_isNullBasis hN) hw
  refine ⟨y, ?_⟩
  change T *ᵥ (N *ᵥ v) - Aᵀ *ᵥ y = -g
  rw [hy]
  dsimp only [w]
  abel

/-- **Equations (9.36)–(9.37)** of [ye1997interior]. The original and
reduced optimality conditions use the same trust-region shift. -/
theorem indefiniteQpBallStep_lift_iff [Fintype m] [Fintype r] [DecidableEq n] [DecidableEq r]
    {A : Matrix m n ℝ} {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame A N)
    {H : Matrix n n ℝ} (hH : H.IsSymm) {g : n → ℝ} {v : r → ℝ} {α μ : ℝ}
    (hv : ‖(toLp 2 v : EuclideanSpace ℝ r)‖ ≤ α) :
    (0 ≤ μ ∧ (Nᵀ * H * N + μ • (1 : Matrix r r ℝ)) *ᵥ v = -(Nᵀ *ᵥ g) ∧
      (Nᵀ * H * N + μ • (1 : Matrix r r ℝ)).PosSemidef ∧
      μ * (‖(toLp 2 v : EuclideanSpace ℝ r)‖ - α) = 0) ↔
      ∃ y, indefiniteQpBallStep A H g (N *ᵥ v) α μ y := by
  have hd := (indefiniteQpBallStep_reduction hN H g α v).1.mpr hv
  have hs : (Nᵀ * H * N).IsSymm := by
    change (Nᵀ * H * N)ᵀ = Nᵀ * H * N
    simp [transpose_mul, hH.eq, Matrix.mul_assoc]
  let T : Matrix n n ℝ := H + μ • 1
  let U : Matrix r r ℝ := Nᵀ * H * N + μ • 1
  have hU : Nᵀ * T * N = U := by
    simp [T, U, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hN.1]
  have hproj (u : r → ℝ) : Nᵀ *ᵥ (T *ᵥ (N *ᵥ u)) = U *ᵥ u := by
    rw [← hU, mulVec_mulVec, mulVec_mulVec]
  have hquad (u : r → ℝ) : (N *ᵥ u) ⬝ᵥ (T *ᵥ (N *ᵥ u)) = u ⬝ᵥ (U *ᵥ u) := by
    have he := (indefiniteQpBallStep_reduction hN T 0 α u).2
    simp only [quadraticProgramObjective, zero_dotProduct, mulVec_zero, add_zero, hU] at he
    linarith only [he]
  have hNAt : Nᵀ * Aᵀ = 0 := by rw [← transpose_mul, hN.2.1, transpose_zero]
  have hshift : U.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    simp [U, Matrix.IsSymm, hs.eq]
  have hnorm : ‖(toLp 2 (N *ᵥ v) : EuclideanSpace ℝ n)‖ =
      ‖(toLp 2 v : EuclideanSpace ℝ r)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dotProduct_self_eq_norm_sq, ← dotProduct_self_eq_norm_sq, dotProduct_comm (N *ᵥ v),
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hN.1, one_mulVec]
  constructor
  · rintro ⟨hμ, hstationary, hcurv, hcomp⟩
    obtain ⟨y, hy⟩ := indefiniteQpKernelFrame_exists_shiftMultiplier hN hstationary
    refine ⟨y, hd, hμ, hy, ?_, hnorm.symm ▸ hcomp⟩
    intro u hu
    obtain ⟨u', rfl⟩ := hN.2.2 u hu
    rw [hquad]
    simpa only [star_trivial] using hcurv.dotProduct_mulVec_nonneg u'
  · rintro ⟨y, _, hμ, hstationary, hcurv, hcomp⟩
    refine ⟨hμ, ?_, ?_, hnorm ▸ hcomp⟩
    · change U *ᵥ v = -(Nᵀ *ᵥ g)
      have h := congrArg (fun w ↦ Nᵀ *ᵥ w) hstationary
      change Nᵀ *ᵥ (T *ᵥ (N *ᵥ v) - Aᵀ *ᵥ y) = Nᵀ *ᵥ (-g) at h
      have hy : Nᵀ *ᵥ (Aᵀ *ᵥ y) = 0 := by rw [mulVec_mulVec, hNAt, zero_mulVec]
      rwa [mulVec_sub, hproj, hy, sub_zero, mulVec_neg] at h
    · change U.PosSemidef
      refine PosSemidef.of_dotProduct_mulVec_nonneg hshift fun u ↦ ?_
      rw [star_trivial, ← hquad]
      exact hcurv (N *ᵥ u) (by rw [mulVec_mulVec, hN.2.1, zero_mulVec])

/-- **Equations (9.36) and (9.37)** of [ye1997interior]. A feasible scaled
step is a global quadratic ball minimizer exactly when it admits the
original-coordinate multiplier conditions. The multiplier for the ball
is inherited from the reduced problem and the equality multiplier is
recovered in the orthogonal complement of the kernel. -/
theorem indefiniteQpBallStep_iff_isMinOn [Fintype m] [Fintype r] [DecidableEq n] [DecidableEq r]
    {A : Matrix m n ℝ} {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame A N)
    {H : Matrix n n ℝ} (hH : H.IsSymm) (g : n → ℝ) {d : n → ℝ} {α : ℝ}
    (hα : 0 < α) (hd : d ∈ indefiniteQpScaledFeasible A α) :
    IsMinOn (quadraticProgramObjective H g) (indefiniteQpScaledFeasible A α) d ↔
      ∃ μ y, indefiniteQpBallStep A H g d α μ y := by
  obtain ⟨v, rfl⟩ := hN.2.2 d hd.1
  have hv := (indefiniteQpBallStep_reduction hN H g α v).1.mp hd
  have hs : (Nᵀ * H * N).IsSymm := by
    change (Nᵀ * H * N)ᵀ = Nᵀ * H * N
    simp [transpose_mul, hH.eq, Matrix.mul_assoc]
  rw [indefiniteQpBallStep_reduced_isMinOn hN, indefiniteQpBallStep_reduced_iff hs _ hα hv]
  refine exists_congr fun μ ↦ ?_
  exact indefiniteQpBallStep_lift_iff hN hH hv

end Ye
