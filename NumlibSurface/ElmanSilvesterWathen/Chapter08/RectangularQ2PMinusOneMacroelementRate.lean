/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousMeshStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularQ2PMinusOneFixedReynolds

/-!
# Fixed-Reynolds Q₂–P₋₁ error on rectangular macroelements

The four-cell macroelement geometry supplies discrete pressure stability
on every sufficiently fine level. The physical error uses the longest
edge and the third and second weak derivative seminorms.
-/

open EuclideanSpace Filter MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V} [IsFiniteMeasure μ[Ω]]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
-- Elaborate the dual of the homogeneous mixed carrier.
set_option maxHeartbeats 4000000 in
-- Restrict the inverse to the pressure row of the mixed weak equations.
private theorem divergenceTest_of_scaledNewton_isInvertible
    (E : NavierStokesL4Embedding Ω) (ν : ℝ) (u : U)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν u).IsInvertible) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Q, ∃ v : X,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) v := by
  obtain ⟨J, hJ⟩ := hNewton
  let L := ‖(J.symm : (Pair X Q →L[ℝ] ℝ) →L[ℝ] Pair X Q)‖
  refine ⟨L, norm_nonneg _, fun q => ?_⟩
  let F : Pair X Q →L[ℝ] ℝ :=
    -((innerSL ℝ q).comp (WithLp.sndL 1 ℝ X Q))
  let z := J.symm F
  have hF : ‖F‖ ≤ ‖q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖-⟪q, w.snd⟫_ℝ‖ ≤ ‖q‖ * ‖w‖
    rw [norm_neg, WithLp.prod_norm_eq_of_L1]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg w.fst)) (norm_nonneg q))
  have hz : ‖z.fst‖ ≤ L * ‖q‖ := by
    calc
      _ ≤ ‖z‖ := by rw [WithLp.prod_norm_eq_of_L1]; exact le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ L * ‖F‖ := (J.symm : (Pair X Q →L[ℝ] ℝ) →L[ℝ] Pair X Q).le_opNorm F
      _ ≤ L * ‖q‖ := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
  refine ⟨z.fst, hz, ?_⟩
  let w : Pair X Q := WithLp.toLp 1 (0, q)
  have hvel : stokesMixedPairVelocity Ω X Q w = 0 := rfl
  have hconv : scaledMixedLiftForm Ω E X Q ν u z w = 0 := by
    simp only [scaledMixedLiftForm, smul_apply,
      ContinuousLinearMap.bilinearComp_apply, hvel, ContinuousLinearMap.map_zero, smul_zero]
  have hsolve : scaledNavierStokesMixedJacobian Ω E X Q ν u z = F :=
    (DFunLike.congr_fun hJ z).symm.trans (J.apply_symm_apply F)
  have hrow := DFunLike.congr_fun hsolve w
  rw [scaledNavierStokesMixedJacobian, add_apply, add_apply,
    hconv, add_zero, stokesDiscreteMixedForm_apply, stokesMixedForms_apply] at hrow
  change stokesVelocityForm Ω z.fst 0 - stokesPressureForm Ω q z.fst -
    stokesPressureForm Ω z.snd 0 = -⟪q, q⟫_ℝ at hrow
  rw [ContinuousLinearMap.map_zero, zero_sub, ContinuousLinearMap.map_zero, sub_zero,
    real_inner_self_eq_norm_sq] at hrow
  exact (neg_injective hrow).ge

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  [∀ n, Fintype (J n)] [∀ n, LinearOrder (J n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
  (R : ∀ n, PoissonRectangleSideRefinement (M n))

local notation "Xh(" n ")" => stokesRectangleQ2ZeroBoundarySpace (M n)
local notation "Qh(" n ")" => stokesRectPhysicalPMinusOneMeanZero (M n)

set_option synthInstance.maxHeartbeats 240000 in
-- The shifted family retains the original dependent velocity and pressure carriers.
set_option maxHeartbeats 8500000 in
-- Apply the rectangular error theorem to the stable tail of the mesh sequence.
/-- **Theorem 8.5** of [elman2014finite] for enclosed rectangular Q₂–P₋₁
at a fixed nonsingular Reynolds parameter. With the physical four-cell
macroelement incidence and interface nodes, the mesh supplies uniform
discrete inf–sup stability. The physical error is second order in the
longest edge, and the nearby discrete branch is locally unique. -/
theorem theorem_8_5_fixed_reynolds_rectangular_q2_pminusone_of_macroelements
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (nodes : ∀ n, StokesRectangleMacroelementNodes (A n))
    (refs : ∀ n j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun a => a + 1) (A n) j)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hno : PoissonRectangleNoPinchedVertices (M 0))
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (E : NavierStokesL4Embedding Ω) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
    (hu : H3to1 (WithLp.toLp 2 u) ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr univ) 0 ν ℓ
      (H3to1 (WithLp.toLp 2 u)) (weakDeriv p 0))
    (hE : IsCompactOperator E.toL4)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (H3to1 (WithLp.toLp 2 u))).IsInvertible) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ z : Pair (Xh(n)) (Qh(n)),
      IsDiscreteNavierStokes Ω E ℓ ν 0 z.fst (ν • z.snd) ∧
      stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (z.fst : U)) +
        ‖weakDeriv p 0 - ν • (z.snd : P)‖ ≤ C * (M n).meshSize ^ 2 *
          (Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) + Real.sqrt (poissonHessianSq p)) ∧
      ∃ ψ : ℝ → Pair (Xh(n)) (Qh(n)), ψ ν⁻¹ = z ∧ ContDiffAt ℝ 1 ψ ν⁻¹ ∧
        ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) ν⁻¹ ∧
        (∀ᶠ s in 𝓝 ν⁻¹,
          IsDiscreteNavierStokes Ω E ℓ s⁻¹ 0 (ψ s).fst (s⁻¹ • (ψ s).snd)) ∧
        ∀ᶠ q : ℝ × Pair (Xh(n)) (Qh(n)) in 𝓝 (ν⁻¹, z),
          IsDiscreteNavierStokes Ω E ℓ q.1⁻¹ 0 q.2.fst (q.1⁻¹ • q.2.snd) ↔
            ψ q.1 = q.2 := by
  have hΩ : Bornology.IsBounded (Ω : Set V) := (M 0).triangulation.isBounded
  obtain ⟨L, hL, hdiv⟩ := divergenceTest_of_scaledNewton_isInvertible E ν _ hNewton
  obtain ⟨β, hβ, hstable⟩ := stokesRectDiscontinuousMeshStability Ω hΩ hreg hρ hL hdiv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  have hinf (n : ℕ) (q : Qh(n + N)) :
      β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (Xh(n + N)).subtypeL‖ :=
    hstable (A (n + N)) (nodes (n + N)) (refs (n + N)) (ha (n + N))
      (hN (n + N) (Nat.le_add_left _ _)) q
  have hcover (n : ℕ) : frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    exact Subset.rfl
  obtain ⟨rad, hrad, hball⟩ := hΩ.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hP⟩ := exists_stokesZeroBoundaryVelocity_coercivity hrad.le hball
  have hcoer (v : X) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v := hP v v.property
  have hρ₀ := zero_le_one.trans hρ
  have hdu := tendsto_stokesRectangleQ2ZeroBoundary_infDist M R hΩ hcover hα hρ₀ hcoer ha hmesh
  have hdp := tendsto_stokesRectPhysicalPMinusOneMeanZero_infDist M hmesh
  let hI := (M 0).triangulation.interiorEdgesSubset_of_regularOpen hreg
  let u₂ (a : Fin 2) : H[2,Ω] := toLowerOrderL ℝ basis 2 Ω volume (by decide : 2 ≤ 3) (u a)
  choose f hf hfc using fun a =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch (M 0) (R 0) hI hno (u₂ a)
  let u₁ := H3to1 (WithLp.toLp 2 u)
  have hfz (a : Fin 2) : EqOn (f a) 0 (frontier (Ω : Set V)) := by
    have h0 : u₁ a ∈ SobolevEuclideanZero 2 1 2 Ω := hu a
    let tr₀ := (M 0).triangulation.traceFamily hI
    have ht : poissonBoundaryTrace tr₀
        ((M 0).essentialSides (poissonRectangleDirichletSides (M 0) (R 0))) (u₁ a) = 0 := by
      change Lp.monoMeasureL Measure.restrict_le_self (tr₀.traceL 2 ENNReal.ofNat_ne_top (u₁ a)) = 0
      rw [tr₀.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top h0, map_zero]
    exact poissonRectangle_eq_zero_on_frontier_of_trace (M 0) (R 0) hI (hcover 0)
      (u₁ a) (f a) (hf a) (hfc a) ht
  obtain ⟨C, hC, hrate⟩ := theorem_8_5_fixed_reynolds_rectangular_q2_pminusone_of_density
    (fun n => M (n + N)) (fun n => R (n + N)) E tr ℓ hν u p hu hp hexact hE hNewton
    (fun n => hcover (n + N)) (fun x => (hdu x).comp (tendsto_add_atTop_nat N))
    (fun q => (hdp q).comp (tendsto_add_atTop_nat N)) hα hβ hρ₀ hcoer hinf
    (fun n => ha (n + N)) f hf hfc hfz
  refine ⟨C, hC, ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact hrate

end
end ElmanSilvesterWathen.Chapter08
