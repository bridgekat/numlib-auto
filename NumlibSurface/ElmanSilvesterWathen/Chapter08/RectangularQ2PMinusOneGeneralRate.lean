/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousGeneralGrid
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNewtonDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularQ2PMinusOneFixedReynolds

/-! # Fixed-Reynolds Q₂–P₋₁ error on fitted rectangular grids -/

open EuclideanSpace Filter MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V} [IsFiniteMeasure μ[Ω]]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))

local notation "Xh(" n ")" => stokesRectangleQ2ZeroBoundarySpace (M n)
local notation "Qh(" n ")" => stokesRectPhysicalPMinusOneMeanZero (M n)

set_option synthInstance.maxHeartbeats 240000 in
-- The fitted mesh family retains its dependent physical velocity and pressure carriers.
set_option maxHeartbeats 8500000 in
-- The uniform fitted-grid stability constant is supplied to the approximation theorem.
/-- **Theorem 8.5** for the enclosed Q₂–P₋₁ pair on fitted whole-side
rectangular meshes at a fixed nonsingular Reynolds parameter. The
physical second-order estimate and locally unique discrete branch hold
under the common aspect-ratio bound and mesh refinement. -/
theorem theorem_8_5_fixed_reynolds_rectangular_q2_pminusone_of_fitted_grids
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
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
  obtain ⟨L, hL, hdiv⟩ :=
    exists_stokesDivergenceTest_of_scaledNewton_isInvertible E ν _ hNewton
  obtain ⟨β, hβ, hstable⟩ := stokesRectDiscontinuousGeneralGridStability Ω hΩ hreg hρ hL hdiv
  have hinf (n : ℕ) (q : Qh(n)) :
      β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (Xh(n)).subtypeL‖ :=
    hstable (M n) (R n) (ha n) q
  have hcover (n : ℕ) : frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    exact Subset.rfl
  exact theorem_8_5_fixed_reynolds_rectangular_q2_pminusone M R E tr ℓ hν u p hu hp
    hexact hE hNewton hcover ((M 0).triangulation.interiorEdgesSubset_of_regularOpen hreg)
    hno hmesh hβ (zero_le_one.trans hρ) hinf ha

end
end ElmanSilvesterWathen.Chapter08
