/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorForcedReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ParallelogramNonsingularResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ParallelogramQ1WeightedApproximation

/-! # Explicit mixed Stokes reliability on fitted affine parallelograms

The physical Stokes cell balance and arclength traction pairing give the
signed momentum residual. Boundary-preserving mapped Q₁ approximation
and the ambient gradient-pressure stability bound control its error.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" j "," Ω "]" => SobolevEuclidean 2 j 2 Ω
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
  (F : NavierStokesParallelogramSidePairing M)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)

variable {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
  (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
  (D : M.EssentialBoundarySides)

local notation "T₀" => stokesBoundaryTrace Ω tg D.carrier
local notation "U₀" => homogeneousVelocitySpace Ω T₀
local notation "ℓ[" f "," n "]" => navierStokesLoad Ω f + navierStokesParallelogramNaturalLoad tg n

/-- The explicit unit-viscosity Stokes indicator, with actual volume force,
weighted physical side tractions and unweighted weak divergence. -/
def stokesParallelogramExplicitEstimatorSq (f : Fin 2 → P) (n : Fin 2 → Lp ℝ 2 B.σ)
    (uh : U) (wT : ∀ i, Fin 2 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]]) : ℝ :=
  (∑ k : Fin 2, poissonParallelogramWeightedResidualSq M
    (stokesParallelogramForcedMomentum M f wT pT k)
    (navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT k)) +
    ‖stokesDivergence Ω uh‖ ^ 2

/-- The unweighted divergence term is the sum of the physical cell terms. -/
theorem stokesParallelogramDivergenceSq_eq (uh : U) :
    ‖stokesDivergence Ω uh‖ ^ 2 =
      ∑ i, ‖stokesDivergence K[i] (stokesParallelogramRestrictVelocity M i uh)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul,
    (stokesQuadrilateralPartition M).integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← stokesParallelogramRestrictPressure_divergence, ← real_inner_self_eq_norm_sq,
    L2.inner_eq_integral_mul]
  have h := Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)
    (stokesDivergence Ω uh)
  exact integral_congr_ae ((h.symm.mul h.symm).mono fun _ hh => hh)

omit [Fintype I] in
private theorem component_trace_zero_iff (v : U) :
    T₀ v = 0 ↔ ∀ k, poissonBoundaryTrace tg D.carrier (v k) = 0 := by
  constructor
  · intro h k
    exact congrArg (fun g : StokesBoundaryValues (B.σ.restrict D.carrier) => g k) h
  · intro h
    exact PiLp.ext fun k => h k

set_option maxHeartbeats 2400000 in
-- Combine the scalar Stokes cell balance with the common whole-side pairing.
/-- The signed scalar Stokes momentum error is the physical volume residual
minus the paired traction residual on a homogeneous essential test. -/
theorem stokesParallelogramMomentumErrorTest_eq_dual
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (f : Fin 2 → P) (n : Fin 2 → Lp ℝ 2 B.σ) (u uh : U) (p ph : P)
    (wT : ∀ i, Fin 2 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (wT i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hMom : ∀ v : U₀, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ[f,n] v)
    (k : Fin 2) (b : H[1,Ω]) (hb : poissonBoundaryTrace tg D.carrier b = 0) :
    stokesParallelogramMomentumErrorTest (u - uh) (p - ph) k b =
      poissonParallelogramVolumeSideDual M t hσT (stokesParallelogramForcedMomentum M f wT pT k)
        (navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT k) b := by
  have hload (v : U₀) : stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
      ∑ j, (Elliptic.load Ω (f j) ((v : U) j) + ⟪n j, tg.traceL 2 p₂ ((v : U) j)⟫_ℝ) := by
    rw [hMom v]
    simp only [navierStokesLoad, navierStokesParallelogramNaturalLoad, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply, Finset.sum_add_distrib]
  have hc := stokesParallelogram_assembled_test_balance M tg D f n u uh p ph t wT pT
    hw hp hload b k hb
  dsimp only at hc
  have hpair := @navierStokesParallelogramSidePairing_eq Ω I M F hpar B BT tg t _
    hd hσ hσT D 1 n wT pT k b hb
  have herr := stokesParallelogramMomentumErrorTest_eq_sum M (u - uh) (p - ph) k b
  have he (i : I) : stokesParallelogramRestrictVelocity M i (u - uh) =
      stokesParallelogramRestrictVelocity M i u - stokesParallelogramRestrictVelocity M i uh := by
    apply PiLp.ext
    intro j
    exact (stokesParallelogramRestrictH1 M i).map_sub _ _
  simp only [he, map_sub] at herr
  rw [poissonParallelogramVolumeSideDual_apply, Finset.sum_sub_distrib]
  have hs (i : I) (a : Fin 4) :
      ⟪navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT k i a,
        poissonParallelogramSideTraceL M t hσT i a b⟫_ℝ =
      ∫ x, navierStokesParallelogramSideResidual M F t D 1 n wT pT k (i, a) x *
        navierStokesParallelogramSideTrace M t (i, a) b x
          ∂poissonParallelogramSideMeasure M (i, a) := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae
      (((@navierStokesParallelogramSideResidual_memLp Ω I M F hpar B BT t hσ hσT D
        1 n wT pT k (i, a)).coeFn_toLp).mul
        (poissonParallelogramCellSideTraceL_ae_eq M t hσT i a _))
  simp_rw [hs, ← Elliptic.load_apply_inner, ← Fintype.sum_prod_type']
  change stokesParallelogramMomentumErrorTest (u - uh) (p - ph) k b =
    (∑ i, Elliptic.load K[i] (stokesParallelogramForcedMomentum M f wT pT k i)
      (stokesParallelogramRestrictH1 M i b)) -
    ∑ e : I × Fin 4, ∫ x, navierStokesParallelogramSideResidual M F t D 1 n wT pT k e x *
      navierStokesParallelogramSideTrace M t e b x ∂poissonParallelogramSideMeasure M e
  rw [hpair, herr]
  unfold navierStokesOutwardTraction
  simp only [Finset.sum_sub_distrib] at hc
  linarith only [hc]

set_option maxHeartbeats 950000 in
-- Evaluate the sum of the single-component tests in the vector Sobolev space.
private theorem momentumError_sum (u : U) (p : P) (v : U) :
    (∑ k, stokesParallelogramMomentumErrorTest u p k (v k)) =
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v := by
  let s (k : Fin 2) : U := PiLp.single 2 k (v k)
  have hs : (∑ k, s k) = v := by
    apply PiLp.ext
    intro j
    change (∑ k, s k).ofLp j = v j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [s, PiLp.single_eq_same]
    · intro k _ hk
      simp only [s, PiLp.single_eq_of_ne 2 (Ne.symm hk)]
  simp only [stokesParallelogramMomentumErrorTest, Finset.sum_sub_distrib]
  change (∑ k, stokesVelocityForm Ω u (s k)) - ∑ k, stokesPressureForm Ω p (s k) = _
  rw [← map_sum, ← map_sum, hs]

private theorem twoTerm_cauchy (a b x y : ℝ) :
    a * x + b * y ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![a, b] ![x, y])

set_option maxHeartbeats 2400000 in
-- The energy bound combines physical cell pressure, trace and velocity carriers.
/-- The weighted physical estimator controls the gradient-pressure error under
the ambient signed B-stability estimate and conforming Q₁ approximation. -/
theorem stokesParallelogramExplicitReliability_of_weightedApproximation
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonParallelogramQ1WeightedApproximation M t hσT tg D C)
    (f : Fin 2 → P) (n : Fin 2 → Lp ℝ 2 B.σ) (u uh : U) (p ph : P)
    (wT : ∀ i, Fin 2 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (wT i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0)
    (Q : Submodule ℝ P) {γ : ℝ} (hγ : 0 < γ) (hstable : stokesGradientBStability Ω U₀ Q γ)
    (he : u - uh ∈ U₀) (hq : p - ph ∈ Q)
    (hMom : ∀ v : U₀, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ[f,n] v)
    (hdiv : stokesDivergence Ω u = 0)
    (hdisc : ∀ v : U, (∀ k, v k ∈ M.q1EssentialTestSpace D) →
      stokesVelocityForm Ω uh v - stokesPressureForm Ω ph v = ℓ[f,n] v) :
    stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
      (Real.sqrt 2 * max C 1 / γ) * Real.sqrt
        (stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n uh wT pT) := by
  let r (k : Fin 2) := stokesParallelogramForcedMomentum M f wT pT k
  let s := navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT
  let a (k : Fin 2) := poissonParallelogramWeightedResidualSq M (r k) (s k)
  let ηm := Real.sqrt (∑ k, a k)
  let d := ‖stokesDivergence Ω uh‖
  let η := Real.sqrt (stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n uh wT pT)
  have ha (k : Fin 2) : 0 ≤ a k := poissonParallelogramWeightedResidualSq_nonneg M _ _
  have hη : η = Real.sqrt (ηm ^ 2 + d ^ 2) := by
    dsimp only [η, ηm, d]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => ha k)]
    rfl
  have hEq (k : Fin 2) (b : H[1,Ω]) (hb : poissonBoundaryTrace tg D.carrier b = 0) :
      stokesParallelogramMomentumErrorTest (u - uh) (p - ph) k b =
        poissonParallelogramVolumeSideDual M t hσT (r k) (s k) b :=
    stokesParallelogramMomentumErrorTest_eq_dual M F hpar tg t hσ hσT D hd
      f n u uh p ph wT pT hw hp hMom k b hb
  have horth (k : Fin 2) (z : M.q1EssentialTestSpace D) :
      poissonParallelogramVolumeSideDual M t hσT (r k) (s k) z = 0 := by
    let v : U := PiLp.single 2 k (z : H[1,Ω])
    have hmem (j : Fin 2) : v j ∈ M.q1EssentialTestSpace D := by
      by_cases hj : j = k
      · subst j
        simpa only [v, PiLp.single_eq_same] using z.property
      · rw [show v j = 0 from PiLp.single_eq_of_ne 2 hj _]
        exact Submodule.zero_mem _
    have hv : T₀ v = 0 := (component_trace_zero_iff M tg D v).2
      fun j => (M.q1EssentialTestSpace_le_traceKer tg D) (hmem j)
    rw [← hEq k z ((M.q1EssentialTestSpace_le_traceKer tg D) z.property)]
    have hm : stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ[f,n] v :=
      hMom ⟨v, hv⟩
    have hm' := hdisc v hmem
    change stokesVelocityForm Ω (u - uh) v - stokesPressureForm Ω (p - ph) v = 0
    rw [map_sub, sub_apply, map_sub, sub_apply]
    linarith only [hm, hm']
  have hmomentum (v : U₀) :
      |stokesVelocityForm Ω (u - uh) v - stokesPressureForm Ω (p - ph) v| ≤
        C * ηm * stokesVelocityGradientNorm (v : U) := by
    rw [← momentumError_sum (u - uh) (p - ph) (v : U)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let g (k : Fin 2) := gradNorm ((v : U) k)
    have hg (k : Fin 2) : poissonBoundaryTrace tg D.carrier ((v : U) k) = 0 :=
      (component_trace_zero_iff M tg D v).1 v.property k
    calc
      _ ≤ ∑ k, C * g k * Real.sqrt (a k) := Finset.sum_le_sum fun k _ => by
        rw [hEq k _ (hg k)]
        exact poissonParallelogramVolumeSideDual_bound M t hσT hpar tg D hC happrox
          (r k) (s k) (horth k) ((v : U) k) (hg k)
      _ = C * ∑ k, Real.sqrt (a k) * g k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C * (Real.sqrt (∑ k, (Real.sqrt (a k)) ^ 2) * Real.sqrt (∑ k, (g k) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun k => Real.sqrt (a k)) g) hC
      _ = _ := by simp only [Real.sq_sqrt (ha _), mul_assoc, ηm, g, stokesVelocityGradientNorm]
  let e : StokesDiscretePair Ω U₀ Q := WithLp.toLp 1 (⟨u - uh, he⟩, ⟨p - ph, hq⟩)
  let E := stokesMixedGradientEnergy (Ω := Ω) (X := U₀) (Q := Q)
  let K₀ := max C 1
  have hK : 0 ≤ K₀ := zero_le_one.trans (le_max_right _ _)
  have hres (z : StokesDiscretePair Ω U₀ Q) :
      |stokesDiscreteMixedForm Ω U₀ Q e z| ≤ K₀ * η * E z := by
    let g := stokesVelocityGradientNorm (z.fst : U)
    let q := ‖z.snd‖
    have hpressure : -stokesPressureForm Ω z.snd (u - uh) =
        ⟪(z.snd : P), stokesDivergence Ω uh⟫_ℝ := by
      change -⟪(z.snd : P), stokesDivergence Ω (u - uh)⟫_ℝ = _
      rw [map_sub, hdiv, zero_sub, inner_neg_right, neg_neg]
    have hqdiv : |⟪(z.snd : P), stokesDivergence Ω uh⟫_ℝ| ≤ q * d := by
      change _ ≤ ‖(z.snd : P)‖ * ‖stokesDivergence Ω uh‖
      exact abs_real_inner_le_norm (z.snd : P) (stokesDivergence Ω uh)
    rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    change |stokesVelocityForm Ω (u - uh) z.fst - stokesPressureForm Ω z.snd (u - uh) -
      stokesPressureForm Ω (p - ph) z.fst| ≤ _
    rw [sub_right_comm, sub_eq_add_neg, hpressure]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ C * ηm * g + q * d :=
        add_le_add (hmomentum z.fst) hqdiv
      _ ≤ K₀ * ηm * g + K₀ * d * q := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        · rw [mul_comm q]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (le_max_right C 1) (norm_nonneg _)) (norm_nonneg _)
      _ = K₀ * (ηm * g + d * q) := by ring
      _ ≤ _ := by
        rw [hη, mul_assoc]
        exact mul_le_mul_of_nonneg_left (twoTerm_cauchy ηm d g q) hK
  have he' : E e ≤ K₀ * η / γ := by
    by_cases hz : E e = 0
    · rw [hz]
      exact div_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hγ.le
    · let : Nonempty {z : StokesDiscretePair Ω U₀ Q // 0 < E z} :=
        ⟨⟨e, lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)⟩⟩
      apply (le_div_iff₀' hγ).2
      exact (hstable e).trans (ciSup_le fun z =>
        (div_le_iff₀ z.2).2 ((le_abs_self _).trans (hres z.1)))
  have hsum : stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤ Real.sqrt 2 * E e := by
    change _ ≤ Real.sqrt 2 * Real.sqrt (stokesVelocityGradientNorm (u - uh) ^ 2 + ‖p - ph‖ ^ 2)
    simpa only [one_mul, one_pow, show (1 : ℝ) + 1 = 2 by norm_num] using
      twoTerm_cauchy 1 1 (stokesVelocityGradientNorm (u - uh)) ‖p - ph‖
  exact hsum.trans ((mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _)).trans_eq (by
    change Real.sqrt 2 * (K₀ * η / γ) = (Real.sqrt 2 * K₀ / γ) * η
    ring))

set_option maxHeartbeats 2600000 in
-- The shape-uniform constant precedes the physical mesh and the dependent trace fibres.
/-- The explicit reliability step (3.150) in **Theorem 3.18** of
[elman2014finite] extends to mixed, fitted affine parallelograms. The
ambient B-stability constant is separated from the mesh shape, path length
and patch overlap bounds. The stabilized equation supplies the momentum
orthogonality, and the actual mapped Q₁–P₀ fields supply the cell residuals. -/
theorem theorem_3_18_explicitReliability_mixed_parallelogram_q1pzero
    {ρ : ℝ} (hρ : 0 ≤ ρ) (N L : ℕ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
      (F : NavierStokesParallelogramSidePairing M)
      (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
      (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
      (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (D : M.EssentialBoundarySides),
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      ParallelogramQ1AveragingPaths M F D N L →
      (∀ i, let A := parallelogramLinearPart (M.strictConvex i)
        ‖(A.symm : V →L[ℝ] V)‖ * ‖(A : V →L[ℝ] V)‖ ≤ ρ) →
      ∀ (f : Fin 2 → StokesPressure Ω),
      let Γ := frontier (Ω : Set V) \ D.carrier
      ∀ (n : StokesBoundaryValues (B.σ.restrict Γ))
        (u uh : StokesVelocity Ω) (p ph : StokesPressure Ω) (pc : I → ℝ)
        (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let T := stokesBoundaryTrace Ω tg D.carrier
      let ℓ := navierStokesLoad Ω f + stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) n
      stokesGradientBStability Ω T.ker Q γ →
      T u = T uh → p - ph ∈ Q → stokesDivergence Ω u = 0 →
      (∀ v : T.ker, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      (∀ k, uh k ∈ LinearMap.range M.q1SobolevInterpolate) →
      (∀ i, (ph : V → ℝ) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => pc i) →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1EssentialTestSpace D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (uh, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      let n₀ := navierStokesParallelogramExtendTraction Γ
        (measurableSet_frontier.diff D.measurableSet_carrier) n
      ∃ (wT : ∀ i, Fin 2 → H[2,quadrilateralOpenCell (M.vertex i)])
        (pT : ∀ i, H[1,quadrilateralOpenCell (M.vertex i)]),
        (∀ i, stokesParallelogramRestrictVelocity M i uh =
          stokesVelocityOfH2 (quadrilateralOpenCell (M.vertex i)) (wT i)) ∧
        (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤ (C / γ) * Real.sqrt
          (stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n₀ uh wT pT) := by
  obtain ⟨A, hA, happ⟩ := exists_poissonParallelogramQ1WeightedApproximation hρ N L
  refine ⟨Real.sqrt 2 * max A 1, mul_pos (Real.sqrt_pos.2 (by norm_num))
    (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro Ω I _ M F hpar B BT tg t hσ hσT D hd G hshape f Γ n u uh p ph pc Q Qh c γ hγ
    T ℓ hstable htrace hq hdiv hMom hQ1 hP0 hdisc n₀
  have hx : u - uh ∈ T.ker := by
    change T (u - uh) = 0
    rw [map_sub, htrace, sub_self]
  obtain ⟨wT, pT, hw, hp, _⟩ := exists_stokesParallelogramQ1PZeroCellData M hpar uh ph pc hQ1 hP0
  have hload : navierStokesLoad Ω f + navierStokesParallelogramNaturalLoad tg n₀ = ℓ := by
    rw [show navierStokesParallelogramNaturalLoad tg n₀ =
        stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) n from
      navierStokesParallelogramNaturalLoad_extend tg Γ _ n]
  refine ⟨wT, pT, hw, hp, stokesParallelogramExplicitReliability_of_weightedApproximation
    M F hpar tg t hσ hσT D hd hA.le (happ M F hpar tg t hσ hσT D hd G hshape)
    f n₀ u uh p ph wT pT hw hp Q hγ hstable hx hq ?_ hdiv ?_⟩
  · rw [hload]
    exact hMom
  · intro v hv
    rw [hload]
    have hm := hdisc v hv (0 : Qh)
    simpa only [stabilizedStokesMixedForm_apply, stokesMixedForms_apply, stokesMixedLoad_apply,
      Submodule.coe_zero, map_zero, zero_apply, sub_zero] using hm

end
end ElmanSilvesterWathen.Chapter03
