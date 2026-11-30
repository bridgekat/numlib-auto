/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Nonlinear.NonlinearGalerkin
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticBranch

/-!
# Uniform quadratic Galerkin approximation on compact parameter sets

For a continuous regular exact branch, compactness gives uniform control of the trial defect and the
projected linearizations. The fixed-parameter contraction gives a common uniqueness radius. Local
implicit functions then identify the discrete branch as $C^1$.
-/

open Filter Set
open scoped Topology ContDiff

section CompactOperators

variable {𝕜 U V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- If bounded operators converge strongly to zero, postcomposition by them converges
in operator norm uniformly on each norm-compact set of compact operators. -/
theorem tendstoUniformlyOn_comp_of_isCompact_of_isCompactOperator
    {A : ℕ → V →L[𝕜] W} (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 0))
    {S : Set (U →L[𝕜] V)} (hS : IsCompact S) (hcomp : ∀ T ∈ S, IsCompactOperator T) :
    TendstoUniformlyOn (fun n T ↦ (A n).comp T) (fun _ ↦ 0) atTop S := by
  let Q := compactOperator (RingHom.id 𝕜) U V
  have hclosed : IsClosed (Q : Set (U →L[𝕜] V)) := isClosed_setOfPred_isCompactOperator
  let : IsClosed (Q : Set (U →L[𝕜] V)) := hclosed
  let : CompleteSpace Q := IsClosed.completeSpace_coe
  let T (n : ℕ) : Q →L[𝕜] U →L[𝕜] W :=
    (ContinuousLinearMap.compL 𝕜 U V W (A n)).comp Q.subtypeL
  have hT (q : Q) : Tendsto (fun n ↦ T n q) atTop (𝓝 ((0 : Q →L[𝕜] U →L[𝕜] W) q)) := by
    rw [zero_apply, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      Submodule.subtypeL_apply] using tendsto_opNorm_comp_of_isCompactOperator hA q.property
  have hSp : IsCompact (Subtype.val ⁻¹' S : Set Q) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS
  have h := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_of_tendsto_of_isCompact hT hSp)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn q hq
  exact hn ⟨q, hcomp q hq⟩ hq

end CompactOperators

namespace NonlinearGalerkin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Op" => X →L[ℝ] X
local notation "Bil" => X →L[ℝ] X →L[ℝ] X

/-- Apply the trial projection to the perturbation and loads of the quadratic residual.
The identity term acts on the ambient state. -/
noncomputable def projectedQuadraticResidual (P D : Op) (B : Bil) (f₀ f₁ : X) : ℝ × X → X :=
  parameterizedQuadraticResidual 1 (P.comp D)
    ((ContinuousLinearMap.compL ℝ X X X P).comp B) (P f₀) (P f₁)

/-- A zero of the projected residual satisfies the quadratic projection equation. -/
theorem projectedQuadraticResidual_eq_zero_iff (P D : Op) (B : Bil) (f₀ f₁ : X) (t : ℝ) (x : X) :
    projectedQuadraticResidual P D B f₀ f₁ (t, x) = 0 ↔
      x + P ((t • D) x + (t • B) x x) = P (f₀ + t • f₁) := by
  simp only [projectedQuadraticResidual, parameterizedQuadraticResidual, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, map_add, map_smul,
    smul_apply, smul_add, sub_eq_zero]

private theorem projectedQuadraticResidual_stateDerivative_eq (P D : Op) (B : Bil) (t : ℝ)
    (x : X) :
    1 + t • (P.comp D + (((ContinuousLinearMap.compL ℝ X X X P).comp B) x +
        ((ContinuousLinearMap.compL ℝ X X X P).comp B).flip x)) =
      1 + P.comp (t • (D + (B x + B.flip x))) := by
  ext y
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, one_apply_eq_self, map_add, map_smul, smul_add]

/-- The derivative of the projected residual with respect to the state. -/
theorem projectedQuadraticResidual_hasFDerivAt_state (P D : Op) (B : Bil) (f₀ f₁ : X)
    (t : ℝ) (x : X) :
    HasFDerivAt (fun y ↦ projectedQuadraticResidual P D B f₀ f₁ (t, y))
      (1 + P.comp (t • (D + (B x + B.flip x)))) x := by
  unfold projectedQuadraticResidual
  rw [← projectedQuadraticResidual_stateDerivative_eq]
  exact parameterizedQuadraticResidual_hasFDerivAt_state 1 _ _ _ _ t x

variable [CompleteSpace X]

private theorem projectedQuadraticResidual_exists_contDiff (P D : Op) (B : Bil) (f₀ f₁ : X)
    {t : ℝ} {x : X} (hzero : projectedQuadraticResidual P D B f₀ f₁ (t, x) = 0)
    (hInv : (1 + P.comp (t • (D + (B x + B.flip x))) : Op).IsInvertible) :
    ∃ y : ℝ → X, y t = x ∧ ContDiffAt ℝ 1 y t ∧
      ∀ᶠ s in 𝓝 t, projectedQuadraticResidual P D B f₀ f₁ (s, y s) = 0 := by
  have hInv' := projectedQuadraticResidual_stateDerivative_eq P D B t x ▸ hInv
  obtain ⟨y, hy, hreg, hzero', -⟩ := parameterizedQuadraticResidual_exists_contDiff
    1 (P.comp D) ((ContinuousLinearMap.compL ℝ X X X P).comp B) (P f₀) (P f₁) hzero hInv'
  exact ⟨y, hy, hreg, hzero'⟩

private theorem exists_uniform_projectedInverse
    (P : ℕ → Op) (hPt : ∀ x, Tendsto (fun n ↦ P n x) atTop (𝓝 x))
    {S : Set ℝ} (hS : IsCompact S) (K : ℝ → Op) (hK : ContinuousOn K S)
    (hcomp : ∀ t ∈ S, IsCompactOperator (K t))
    (hInv : ∀ t ∈ S, (1 + K t : Op).IsInvertible) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ t ∈ S, ∃ L : X ≃L[ℝ] X,
      (L : Op) = 1 + (P n).comp (K t) ∧ ‖(L.symm : Op)‖ ≤ C := by
  have hJcont : ContinuousOn (fun t ↦ (1 + K t : Op)) S := continuousOn_const.add hK
  have hJinv : ContinuousOn (fun t ↦ (1 + K t : Op).inverse) S := by
    intro t ht
    exact ((hInv t ht).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt
      (f := fun r : ℝ ↦ (1 + K r : Op)) (hJcont t ht)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hS.image_of_continuousOn hJinv).isBounded
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (t : ℝ) (ht : t ∈ S) : ‖(1 + K t : Op).inverse‖ ≤ C :=
    (hM _ ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  let A (n : ℕ) : Op := P n - 1
  have hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 0) := by
    intro x
    simpa only [A, sub_apply, one_apply_eq_self, sub_self] using
      (hPt x).sub (tendsto_const_nhds (x := x))
  have hunif := tendstoUniformlyOn_comp_of_isCompact_of_isCompactOperator hA
    (hS.image_of_continuousOn hK) (by rintro _ ⟨t, ht, rfl⟩; exact hcomp t ht)
  have hsmall := Metric.tendstoUniformlyOn_iff.mp hunif (1 / (2 * C)) (by positivity)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hsmall] with n hn t ht
  obtain ⟨J, hJ⟩ := hInv t ht
  have hJbound : ‖(J.symm : Op)‖ ≤ C := by
    simpa only [← hJ, ContinuousLinearMap.inverse_equiv] using hbound t ht
  have hpert : ‖(A n).comp (K t)‖ < 1 / (2 * C) := by
    simpa only [dist_zero_left] using hn (K t) ⟨t, ht, rfl⟩
  have hmul : ‖(J.symm : Op)‖ * ‖(A n).comp (K t)‖ < 1 / 2 := by
    calc
      _ ≤ C * ‖(A n).comp (K t)‖ := mul_le_mul_of_nonneg_right hJbound (norm_nonneg _)
      _ < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left hpert hC
      _ = _ := by field_simp
  obtain ⟨L, hL, hLinv, -⟩ :=
    J.exists_symm_norm_le_of_add ((A n).comp (K t)) (hmul.trans (by norm_num))
  refine ⟨L, ?_, hLinv.trans ?_⟩
  · rw [hL, hJ]
    ext x
    simp only [A, add_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]
    abel
  · rw [div_le_iff₀ (by linarith : 0 < 1 - ‖(J.symm : Op)‖ * ‖(A n).comp (K t)‖)]
    refine hJbound.trans ?_
    calc
      C = (2 * C) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hmul]) (by positivity)

omit [CompleteSpace X] in
private theorem smul_quadraticLinearization (t : ℝ) (D : Op) (B : Bil) (u : X) :
    t • D + ((t • B) u + (t • B).flip u) = t • (D + (B u + B.flip u)) := by
  ext x
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_add]

private theorem projectedJacobian_isInvertible_of_norm (P D : Op) (B : Bil) {u y : X}
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + P.comp (D + (B u + B.flip u)))
    {C r : ℝ} (hC : 0 < C) (hInv : ‖(J.symm : Op)‖ ≤ C)
    (hsmall : C * ‖P‖ * ‖B‖ * r ≤ 1 / 4) (hy : ‖y - u‖ ≤ r) :
    (1 + P.comp (D + (B y + B.flip y)) : Op).IsInvertible := by
  let Δ := P.comp (B (y - u) + B.flip (y - u))
  have hΔ : ‖Δ‖ ≤ ‖P‖ * (2 * ‖B‖ * ‖y - u‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ‖B (y - u)‖ + ‖B.flip (y - u)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖y - u‖ + ‖B.flip‖ * ‖y - u‖ :=
        add_le_add (B.le_opNorm _) (B.flip.le_opNorm _)
      _ = _ := by rw [ContinuousLinearMap.opNorm_flip]; ring
  have hlip : ‖(J.symm : Op)‖ * ‖Δ‖ < 1 := by
    calc
      _ ≤ C * (‖P‖ * (2 * ‖B‖ * ‖y - u‖)) :=
        mul_le_mul hInv hΔ (norm_nonneg _) hC.le
      _ ≤ C * (‖P‖ * (2 * ‖B‖ * r)) := by gcongr
      _ = 2 * (C * ‖P‖ * ‖B‖ * r) := by ring
      _ < 1 := by linarith only [hsmall]
  obtain ⟨J', hJ', -, -⟩ := J.exists_symm_norm_le_of_add Δ hlip
  refine ⟨J', ?_⟩
  rw [hJ', hJ]
  ext x
  simp only [Δ, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_add, map_sub,
    sub_apply]
  abel

/-- A compact regular real-parameter branch of the identity plus a linear and quadratic
perturbation has a uniformly quasi-optimal projected branch. The projections converge strongly
and have a uniform norm bound. The linearized perturbation is compact and the exact state
derivative is invertible at each parameter. A single level threshold serves all parameters,
and each discrete solution is nonsingular and unique in a tube of fixed radius.

The discrete branch is $C^1$ on the compact set and hence on its interior. Apply the theorem
on a larger compact interval inside the regular parameter region to obtain a common open
neighborhood of a smaller compact interval. -/
theorem exists_projectedQuadratic_contDiffOn_of_isCompact
    (D : Op) (B : Bil) (f₀ f₁ : X) (P : ℕ → Op)
    (hP : ∀ n, IsIdempotentElem (P n))
    (hPt : ∀ x, Tendsto (fun n ↦ P n x) atTop (𝓝 x))
    {M : ℝ} (hM : ∀ n, ‖P n‖ ≤ M)
    {S : Set ℝ} (hS : IsCompact S) {u : ℝ → X} (hu : ContinuousOn u S)
    (hroot : ∀ t ∈ S, parameterizedQuadraticResidual 1 D B f₀ f₁ (t, u t) = 0)
    (hcomp : ∀ t ∈ S, IsCompactOperator (t • (D + (B (u t) + B.flip (u t)))))
    (hInv : ∀ t ∈ S, (1 + t • (D + (B (u t) + B.flip (u t))) : Op).IsInvertible) :
    ∃ C > 0, ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ y : ℝ → X,
      ContDiffOn ℝ 1 y S ∧ ∀ t ∈ S,
        P n (y t) = y t ∧ projectedQuadraticResidual (P n) D B f₀ f₁ (t, y t) = 0 ∧
        ‖y t - u t‖ < r ∧
        ‖y t - u t‖ ≤ C * Metric.infDist (u t) (LinearMap.range (P n : X →ₗ[ℝ] X)) ∧
        (1 + (P n).comp (t • (D + (B (y t) + B.flip (y t)))) : Op).IsInvertible ∧
        ∀ z : X, ‖z - u t‖ ≤ r → projectedQuadraticResidual (P n) D B f₀ f₁ (t, z) = 0 →
          z = y t := by
  classical
  let K (t : ℝ) : Op := t • (D + (B (u t) + B.flip (u t)))
  have hK : ContinuousOn K S := continuous_id.continuousOn.smul
    (continuousOn_const.add
      ((B.continuous.comp_continuousOn hu).add (B.flip.continuous.comp_continuousOn hu)))
  obtain ⟨C, hC, hL⟩ := exists_uniform_projectedInverse P hPt hS K hK hcomp hInv
  obtain ⟨T, hT⟩ := isBounded_iff_forall_norm_le.mp hS.isBounded
  have hM₀ : 0 ≤ M := (norm_nonneg (P 0)).trans (hM 0)
  let A := C * M * (max T 0 * ‖B‖)
  let r := (1 / 4 : ℝ) / (A + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hAr : A * r ≤ 1 / 4 := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < A + 1)]
    linarith
  have hstrong : ∀ x : X, Tendsto (fun n ↦ P n x) atTop (𝓝 ((1 : Op) x)) := by
    simpa only [one_apply_eq_self] using hPt
  have hdef := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_tendsto_of_isCompact hstrong (hS.image_of_continuousOn hu))
    (r / (2 * C)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.and hdef)
  refine ⟨2 * C * (1 + M), by positivity, r, hr, N, fun n hn ↦ ?_⟩
  obtain ⟨hnL, hnDef⟩ := hN n hn
  let Good (t : ℝ) (y : X) : Prop :=
    P n y = y ∧ projectedQuadraticResidual (P n) D B f₀ f₁ (t, y) = 0 ∧
      ‖y - u t‖ < r ∧
      ‖y - u t‖ ≤ 2 * C * (1 + M) * Metric.infDist (u t) (LinearMap.range (P n : X →ₗ[ℝ] X)) ∧
      (1 + (P n).comp (t • (D + (B y + B.flip y))) : Op).IsInvertible ∧
      ∀ z : X, ‖z - u t‖ ≤ r → projectedQuadraticResidual (P n) D B f₀ f₁ (t, z) = 0 → z = y
  have hex (t : ℝ) (ht : t ∈ S) : ∃ y : X, Good t y := by
    obtain ⟨J, hJ, hJbound⟩ := hnL t ht
    have hJ' : (J : Op) = 1 + (P n).comp (t • D + ((t • B) (u t) + (t • B).flip (u t))) := by
      rw [hJ, smul_quadraticLinearization]
    have hroot' : u t + ((t • D) (u t) + (t • B) (u t) (u t)) = f₀ + t • f₁ := by
      simpa only [parameterizedQuadraticResidual, one_apply_eq_self, sub_eq_zero,
        smul_apply, smul_add] using hroot t ht
    have hnorm : ‖t • B‖ ≤ max T 0 * ‖B‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hT t ht).trans (le_max_left _ _)) (norm_nonneg _)
    have hrad : C * ‖P n‖ * ‖t • B‖ * r ≤ 1 / 4 := by
      refine le_trans ?_ hAr
      dsimp only [A]
      gcongr
      exact hM n
    have hdt : ‖P n (u t) - u t‖ < r / (2 * C) := by
      simpa only [one_apply_eq_self, dist_eq_norm, norm_sub_rev] using
        hnDef (u t) ⟨t, ht, rfl⟩
    have hds : 2 * C * ‖P n (u t) - u t‖ < r := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hdt
    obtain ⟨y, hyP, hy, hErr, hUniq⟩ :=
      existsUnique_projectedQuadratic_near_withLinearPart (t • B) (t • D) (P n) (hP n)
        hroot' J hJ' hC hr hJbound hrad hds.le
    have hyR := hErr.trans_lt hds
    have hyJ := projectedJacobian_isInvertible_of_norm (P n) (t • D) (t • B)
      J hJ' hC hJbound hrad hyR.le
    rw [smul_quadraticLinearization] at hyJ
    have hbest := norm_projectionDefect_le_infDist (P n) (hP n) (u t)
    have hbest' := mul_le_mul_of_nonneg_left hbest (by positivity : 0 ≤ 2 * C)
    refine ⟨y, hyP, (projectedQuadraticResidual_eq_zero_iff _ _ _ _ _ _ _).mpr hy,
      hyR, hErr.trans (hbest'.trans ?_), hyJ, fun z hz hs ↦
        hUniq z hz ((projectedQuadraticResidual_eq_zero_iff _ _ _ _ _ _ _).mp hs)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (hM n)) (by positivity))
      Metric.infDist_nonneg
  choose v hv using fun t : S ↦ hex t t.property
  let y (t : ℝ) : X := if ht : t ∈ S then v ⟨t, ht⟩ else 0
  have hy (t : ℝ) (ht : t ∈ S) : Good t (y t) := by
    simpa only [y, dite_eq_left ht] using hv ⟨t, ht⟩
  refine ⟨y, ?_, hy⟩
  intro t ht
  obtain ⟨-, hyt, hyr, -, hyJ, -⟩ := hy t ht
  obtain ⟨g, hg, hreg, hsol⟩ := projectedQuadraticResidual_exists_contDiff
    (P n) D B f₀ f₁ hyt hyJ
  apply hreg.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ ht
  have hc : ContinuousWithinAt (fun s ↦ ‖g s - u s‖) S t :=
    (hreg.continuousAt.continuousWithinAt.sub (hu t ht)).norm
  have hnear : ∀ᶠ s in 𝓝[S] t, ‖g s - u s‖ < r :=
    hc.tendsto.eventually_lt_const (by rw [hg]; exact hyr)
  filter_upwards [self_mem_nhdsWithin, hnear, hsol.filter_mono nhdsWithin_le_nhds]
    with s hs hdist hzero
  obtain ⟨-, -, -, -, -, huniq⟩ := hy s hs
  exact (huniq _ hdist.le hzero).symm

end NonlinearGalerkin
