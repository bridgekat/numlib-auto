/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularPolynomialError
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularHybridPressure

/-!
# Physical approximation by the triangular Taylor–Hood spaces

Quadratic triangular interpolation gives a second-order velocity estimate in
the full $H^1$ norm on a bounded enclosure. Linear triangular interpolation
gives a second-order $L^2$ estimate for mean-zero pressure after projection onto
the physical pressure space.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "energyVelocity" => fun u => WithLp.toLp 2 (fun a => poissonHigherToH1 (u a))

variable {D : Opens V}

/-- The homogeneous physical quadratic velocity space has finite dimension. -/
theorem finiteDimensional_stokesTriangleP2Velocity (T : Triangulation D)
    (hfront : T.FrontierSubsetEdges) :
    FiniteDimensional ℝ (stokesTriangleP2Velocity T hfront) := by
  let A := stokesTriangleP2Assembly T hfront
  let S := (A.space (by decide)).map (SobolevEuclideanZero 2 1 2 D).subtype
  let : FiniteDimensional ℝ (A.space (by decide)) :=
    (A.basis (by decide)).finiteDimensional_of_finite
  let : FiniteDimensional ℝ S := inferInstance
  let X := stokesTriangleP2Velocity T hfront
  let L : X →ₗ[ℝ] Fin 2 → S := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[1,D]) a).toLinearMap).comp X.subtype).codRestrict
      S (fun v => Submodule.mem_pi.mp v.property a (Set.mem_univ a))
  apply FiniteDimensional.of_injective L
  intro v w h
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun f : Fin 2 → S => (f a : H[1,D])) h

/-- The full physical continuous affine pressure space has finite dimension. -/
theorem finiteDimensional_stokesTriangleP1Pressure (T : Triangulation D) :
    FiniteDimensional ℝ (stokesTriangleP1Pressure T) := by
  let E := conformingTriangleP1 T
  let : Fintype (TriangleGlobalNode T E.node) := Fintype.ofFinite _
  let : FiniteDimensional ℝ (T.polySpace 2 1) :=
    (globalSimplicialNodalSpaces E).symm.finiteDimensional
  unfold stokesTriangleP1Pressure
  infer_instance

/-- The physical mean-zero continuous affine pressure space has finite dimension. -/
theorem finiteDimensional_stokesTriangleP1MeanZero [IsFiniteMeasure μ[D]] (T : Triangulation D) :
    FiniteDimensional ℝ (stokesTriangleP1MeanZero T) := by
  let : FiniteDimensional ℝ (stokesTriangleP1Pressure T) :=
    finiteDimensional_stokesTriangleP1Pressure T
  exact Submodule.finiteDimensional_of_le (show stokesTriangleP1MeanZero T ≤
    stokesTriangleP1Pressure T from inf_le_left)

private theorem poissonPkInterpolant_eq_globalInterp (T : Triangulation D) {k : ℕ} (hk : 0 < k)
    (g : V → ℝ) :
    fn (poissonPkInterpolant T hk g).val =ᵐ[μ[D]]
      T.globalInterp (LagrangeElement.node k) (LagrangeElement.shape k) g := by
  refine (T.fn_ae_eq_polySpaceRep 2 (poissonPkInterpolant T hk g)).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (T.closure_eq_iUnion_closedK ▸ subset_closure hx)
  exact (poissonPkInterpolant_eqOn_cell T hk g i hi).trans
    (T.globalInterp_eq_of_mem_closedK _ _ (LagrangeElement.isConformingElement hk T) i g hi).symm

set_option maxHeartbeats 4700000 in
-- The physical velocity membership and its Sobolev components use different presentations.
/-- The homogeneous physical triangular quadratic velocity space approximates
a weak $H^3$ velocity to second order in the full $H^1$ norm. The constant uses
the minimum angle and the coercivity constant of the enclosure. -/
theorem exists_stokesTriangleP2Velocity_secondOrder_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
      {α θ : ℝ}, 0 < α → (∀ v ∈ stokesZeroBoundaryVelocity D,
        α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v) →
      0 < θ → θ ≤ Real.pi / 3 →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ (u : Fin 2 → H[3,D]) (f : Fin 2 → V → ℝ),
      energyVelocity u ∈ stokesZeroBoundaryVelocity D →
      (∀ a, fn (u a) =ᵐ[μ[D]] f a) →
      (∀ a, ContinuousOn (f a) (closure (D : Set V))) →
      (∀ a, EqOn (f a) 0 (frontier (D : Set V))) →
      ∃ v : stokesTriangleP2Velocity T hfront,
        ‖energyVelocity u - (v : StokesVelocity D)‖ ≤
          (C / Real.sin θ / Real.sqrt α) * T.meshSize ^ 2 *
            Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) := by
  let hk : 0 < (2 : ℕ) := by decide
  obtain ⟨C, hC, hrate⟩ := poissonPkInterpolation_gradNorm_le hk
  refine ⟨C, hC, ?_⟩
  intro D T hfront α θ hα hcoer hθ hθ' hangle u f hu hf hfc hf₀
  choose w hw hwrep using fun a =>
    LagrangeElement.exists_mem_polySpaceZero_globalInterp hk T 2
      ENNReal.ofNat_ne_top hfront (hf₀ a)
  let v : StokesVelocity D := WithLp.toLp 2 fun a => (w a : H[1,D])
  have hv : v ∈ stokesTriangleP2Velocity T hfront :=
    (mem_stokesTriangleP2Velocity_iff T hfront v).2 fun a => ⟨w a, hw a, rfl⟩
  refine ⟨⟨v, hv⟩, ?_⟩
  have heq (a : Fin 2) : (w a : H[1,D]) = (poissonPkInterpolant T hk (f a)).val :=
    SobolevMultiIndex.ext_of_fn_ae_eq
      ((hwrep a).trans (poissonPkInterpolant_eq_globalInterp T hk (f a)).symm)
  let e : StokesVelocity D := energyVelocity u - v
  let K := C / Real.sin θ * T.meshSize ^ 2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcomp (a : Fin 2) : gradNorm (e a) ≤ K * Real.sqrt (poissonTopDerivativeSq (u a)) := by
    change gradNorm (poissonHigherToH1 (u a) - (w a : H[1,D])) ≤ _
    rw [heq a]
    exact hrate T (u a) (f a) (hf a) (hfc a) θ hθ hθ' hangle
  have henergy : stokesVelocityForm D e e ≤ K ^ 2 * ∑ a, poissonTopDerivativeSq (u a) := by
    rw [stokesVelocityForm_apply, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    have hs := (sq_le_sq₀ (gradNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr (hcomp a)
    rwa [mul_pow, Real.sq_sqrt (poissonTopDerivativeSq_nonneg (u a))] at hs
  have he₀ := sub_mem hu (stokesTriangleP2Velocity_le_zeroBoundary T hfront hv)
  have hn := (hcoer e he₀).trans henergy
  have hsum : 0 ≤ ∑ a, poissonTopDerivativeSq (u a) :=
    Finset.sum_nonneg fun a _ => poissonTopDerivativeSq_nonneg (u a)
  have hnorm : ‖e‖ ≤ K * Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) / Real.sqrt α := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hsum, le_div_iff₀ hα]
    exact (mul_comm _ _).le.trans hn
  change ‖e‖ ≤ _
  convert hnorm using 1
  dsimp only [K]
  ring

set_option maxHeartbeats 3500000 in
-- The projection and the interpolation estimate use the same restricted volume space.
/-- The physical mean-zero triangular affine space approximates weak $H^2$
pressure to second order in $L^2$. The estimate uses Proposition 1.16 of
[elman2014finite] and introduces no angle dependence. -/
theorem exists_stokesTriangleP1MeanZero_secondOrder_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} [IsFiniteMeasure μ[D]] (T : Triangulation D)
      (p : H[2,D]) (g : V → ℝ),
      weakDeriv p 0 ∈ stokesMeanZeroPressure D →
      fn p =ᵐ[μ[D]] g → ContinuousOn g (closure (D : Set V)) →
      ∃ q : stokesTriangleP1MeanZero T,
        ‖weakDeriv p 0 - (q : StokesPressure D)‖ ≤
          C * T.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
  obtain ⟨C, hC, hrate⟩ := poissonP1Interpolation_L2_le
  refine ⟨C, hC, ?_⟩
  intro D _ T p g hp hg hc
  let S := stokesTriangleP1Pressure T
  let : FiniteDimensional ℝ S := finiteDimensional_stokesTriangleP1Pressure T
  let p₀ := weakDeriv p 0
  let q := S.starProjection p₀
  have hconst : stokesConstantPressure D ∈ S := stokesConstantPressure_mem_triangleP1 T
  have horth := S.starProjection_inner_eq_zero p₀ (stokesConstantPressure D) hconst
  have hq : q ∈ stokesMeanZeroPressure D := by
    change ⟪stokesConstantPressure D, q⟫_ℝ = 0
    rw [real_inner_comm, inner_sub_right] at horth
    have hp₀ : ⟪stokesConstantPressure D, p₀⟫_ℝ = 0 := hp
    change ⟪stokesConstantPressure D, p₀⟫_ℝ - ⟪stokesConstantPressure D, q⟫_ℝ = 0 at horth
    rwa [hp₀, zero_sub, neg_eq_zero] at horth
  let I := poissonP1Interpolant T g
  let pI := weakDeriv I.val 0
  have hI : pI ∈ S := ⟨I.val, I.property, rfl⟩
  refine ⟨⟨q, S.starProjection_apply_mem _, hq⟩, ?_⟩
  calc
    ‖p₀ - q‖ ≤ ‖p₀ - pI‖ := by
      dsimp only [q]
      rw [S.starProjection_minimal]
      exact ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ (⟨pI, hI⟩ : S)
    _ ≤ C * T.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
      have he := hrate T p g hg hc
      change ‖fnL ℝ basis 1 2 D volume (poissonH2ToH1 p - I.val)‖ ≤ _ at he
      rw [map_sub] at he
      exact he

end
end ElmanSilvesterWathen.Chapter03
