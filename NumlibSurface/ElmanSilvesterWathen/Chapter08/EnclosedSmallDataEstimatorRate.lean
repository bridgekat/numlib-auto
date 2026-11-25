/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNewtonCoordinates
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedRectangularQ1P0Rate

/-! # Fine-mesh certification of the small-data estimator on the branch of Proposition 8.8 -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
section ContinuousBranch

variable {B : BoundaryData Ω} (tr : B.TraceFamily) (E : NavierStokesL4Embedding Ω)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Tf" => stokesBoundaryTrace Ω tr univ

set_option synthInstance.maxHeartbeats 250000 in
-- The pressure gauge and the velocity kernel carry the physical Sobolev instances.
set_option maxHeartbeats 5300000 in
-- Instantiate the existing solenoidal fixed point with the optimal force and convection bounds.
/-- Under the strict source small-data condition and continuous Stokes
B-stability, the physical enclosed problem has a unique weak solution with
normalised pressure. -/
theorem existsUnique_enclosed_weakNavierStokes_of_strictSmallData_of_BStability
    (hzero : (Tf).ker ≤ stokesZeroBoundaryVelocity Ω)
    (ℓ : U →L[ℝ] ℝ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (Tf).ker, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hβ : 0 < β) (hB : stokesBStability Ω (Tf).ker Q β)
    (hsmall : optimalConvectionConstant Ω Tf E * solenoidalForceNorm Ω Tf ℓ < ν ^ 2) :
    ∃! x : (Tf).ker × Q, IsWeakNavierStokesForLoad Ω E Tf 0 ν ℓ x.1 x.2 := by
  have hQ : IsClosed (Q : Set P) := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker
  have hdiv (v : (Tf).ker) : stokesDivergence Ω v ∈ Q :=
    (mem_stokesMeanZeroPressure Ω _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω tr v.property)
  have hinf := continuousStokesInfSup_of_stokesBStability Ω Tf hβ hB
  have hcancel (z : solenoidalVelocitySpace Ω Tf) (v : (Tf).ker) :
      navierStokesConvection Ω E z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (z : U)
      ⟨v, hzero v.property⟩ z.property.2
  obtain ⟨hF, hload⟩ := (solenoidalForceNorm_isLeast Ω Tf ℓ hα
    (fun v => hA ⟨v, v.property.1⟩)).1
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast Ω Tf E hα hA).1
  obtain ⟨u, p, hu, _, huniq⟩ := exists_weakNavierStokes_enclosed_of_smallData Ω Tf E
    hQ hdiv hinf hν hF hΓ hα hsmall ℓ hA hcancel hload hconv
  refine ⟨(u, p), hu, fun x hx => ?_⟩
  exact Prod.ext (huniq x.1 x.2 hx).1 (huniq x.1 x.2 hx).2

end ContinuousBranch

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  [∀ n, Fintype (J n)] [∀ n, LinearOrder (J n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
  (R : ∀ n, PoissonRectangleSideRefinement (M n))
  (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))

local notation "iEdge[" n "]" =>
  Triangulation.interiorEdgesSubset_of_regularOpen (PoissonRectangleQ1Mesh.triangulation (M n)) hreg
local notation "tr₀" =>
  Triangulation.traceFamily (PoissonRectangleQ1Mesh.triangulation (M 0)) iEdge[0]
local notation "T₀" => stokesBoundaryTrace Ω tr₀ univ
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Xh[" n "]" => stokesRectangleQ1VelocityTestSpace (M n) (R n) iEdge[n]
local notation "Qh[" n "]" => stokesRectanglePZeroMeanZero (M n)
local notation "S[" n "]" => poissonRectangleDirichletSides (M n) (R n)
local notation "cell[" n "," i "]" =>
  PoissonRectangle.cell (PoissonRectanglePartition.cells
    (PoissonRectangleQ1Mesh.toPoissonRectanglePartition (M n)) i)

set_option synthInstance.maxHeartbeats 320000 in
-- The normalized and physical Newton operators use different dual products.
set_option maxHeartbeats 11500000 in
-- Apply the fitted rate and the estimator on the same finite-dimensional branch.
/-- On the H²–H¹ branch supplied by Proposition 8.8, the corrected small-data
estimate of Proposition 8.9 holds on a sufficiently fine mesh tail. The
first-order gradient error and continuous Dirichlet coercivity certify the
Sobolev velocity-error radius. The scaled Newton hypothesis of the rate follows
from the strict small-data condition. -/
theorem proposition_8_9_smallData_with_oscillation_eventually
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (conn : ∀ n, StokesRectangleMacroelementConnectivity (G n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    (hno : PoissonRectangleNoPinchedVertices (M 0))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (E : NavierStokesL4Embedding Ω)
    (hzero : (T₀).ker ≤ X)
    (f : Fin 2 → P) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (T₀).ker, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hβ : 0 < β) (hB : stokesBStability Ω (T₀).ker Q β)
    (hsmall : optimalConvectionConstant Ω T₀ E *
      solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) < ν ^ 2)
    (u : Fin 2 → H[2,Ω]) (p : H[1,Ω]) (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E T₀ 0 ν (navierStokesLoad Ω f)
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0)) :
    let ℓ := navierStokesLoad Ω f
    let U₀ := stokesVelocityOfH2 Ω u
    let P₀ := weakDeriv p 0
    let ε := enclosedNavierStokesSmallDataResidualRadius tr₀ E ν α β ℓ
    let C := navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ
    ∃ K > 0, ∀ᶠ n in atTop, ∃ (uh : Xh[n]) (ph : Qh[n])
      (w : ∀ i, Fin 2 → H[2,cell[n,i]]) (r : ∀ i, H[1,cell[n,i]]),
      IsIdeallyStabilizedNavierStokes Ω E Xh[n] Qh[n] (A n) ν 0 ℓ uh ph ∧
      ‖U₀ - (uh : U)‖ ≤ ε ∧
      (∀ i j, stokesVelocityOfH2 cell[n,i] (w i) j =
        poissonRectangleRestrictH1 (M n) i ((uh : U) j)) ∧
      (∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual (M n) (ph : P) i) ∧
      stokesVelocityGradientNorm (U₀ - (uh : U)) + ‖P₀ - (ph : P)‖ ≤ C * K *
        Real.sqrt (max (ν ^ 2) 1 *
          (navierStokesRectangleImplicitEstimator (M n) (R n) S[n] hν f 0 w r) ^ 2 +
            navierStokesRectangularOscillationSq (M n) (R n) S[n] ν f 0 w r) := by
  let ℓ := navierStokesLoad Ω f
  let U₀ := stokesVelocityOfH2 Ω u
  let P₀ : Q := ⟨weakDeriv p 0, hp⟩
  let ε := enclosedNavierStokesSmallDataResidualRadius tr₀ E ν α β ℓ
  have hXeq : homogeneousVelocitySpace Ω T₀ = X :=
    le_antisymm hzero (stokesZeroBoundaryVelocity_le_ker_trace Ω tr₀ univ)
  let : CompleteSpace (homogeneousVelocitySpace Ω T₀) :=
    (T₀).isClosed_ker.completeSpace_coe
  have hclosedQ : IsClosed (Q : Set P) := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker
  let : CompleteSpace Q := hclosedQ.completeSpace_coe
  obtain ⟨_, hJ, _⟩ := enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability
    Ω E tr₀ hzero ℓ hν hα hA hβ hB hsmall (p := P₀) hexact
  have hscaled := scaledNavierStokesMixedJacobian_isInvertible_of_weak Ω E T₀ Q hν.ne' U₀ hJ
  rw [hXeq] at hscaled
  obtain ⟨K₀, _, hrate⟩ := proposition_8_8_enclosed_rectangular_q1p0 M R hreg
    A G conn refs hno hρ ha hmesh E ℓ hν u p hp hexact hscaled
  obtain ⟨hε, K, hK, hest⟩ := proposition_8_9_smallData_with_oscillation tr₀ E hzero hreg
    (zero_le_one.trans hρ) hν hα hA hβ hB f hsmall (p := P₀) hexact
  let D := Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p
  have hvanish : Tendsto (fun n => K₀ * (M n).meshSize * D) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := K₀)).mul hmesh).mul (tendsto_const_nhds (x := D))
  have hαs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsmallMesh := hvanish.eventually_le_const (mul_pos hαs hε)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hrate, hsmallMesh] with n hrateN hMeshN
  obtain ⟨y, hsol, herror⟩ := hrateN
  let uh : Xh[n] := y.fst
  let ph : Qh[n] := ν • y.snd
  have hcover : frontier (Ω : Set V) ⊆ (M n).essentialSides S[n] := by
    suffices frontier (Ω : Set V) = (M n).essentialSides S[n] from this.le
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hXh := (enclosedNavierStokes_concretePair_conforming (M n) (R n) iEdge[n] hcover tr₀).1
  let e : (T₀).ker := ⟨U₀ - (uh : U), (T₀).ker.sub_mem hexact.1 (hXh uh.property)⟩
  have hPoincare : Real.sqrt α * ‖U₀ - (uh : U)‖ ≤
      stokesVelocityGradientNorm (U₀ - (uh : U)) := by
    have h := Real.sqrt_le_sqrt (hA e)
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _), stokesVelocityForm_apply] at h
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
    exact h
  have hnear : ‖U₀ - (uh : U)‖ ≤ ε := by
    apply le_of_mul_le_mul_left _ hαs
    calc
      _ ≤ stokesVelocityGradientNorm (U₀ - (uh : U)) := hPoincare
      _ ≤ stokesVelocityGradientNorm (U₀ - (uh : U)) + ‖(P₀ : P) - (ph : P)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ K₀ * (M n).meshSize * D := herror
      _ ≤ Real.sqrt α * ε := hMeshN
  obtain ⟨w, r, hw, hr, herr⟩ := hest (M n) (R n) (A n) (ha n) uh ph hsol hnear
  exact ⟨uh, ph, w, r, hsol, hnear, hw, hr, herr⟩

end
end ElmanSilvesterWathen.Chapter08
