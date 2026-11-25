/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedRectangularQ1P0Rate
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularNavierStokesEmbedding

/-! # Proposition 8.8 with the physical convection embedding induced by the mesh -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)]
  [∀ n, Fintype (J n)] [∀ n, LinearOrder (J n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
  (R : ∀ n, PoissonRectangleSideRefinement (M n))
  (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))

local notation "iEdge[" n "]" =>
  Triangulation.interiorEdgesSubset_of_regularOpen (PoissonRectangleQ1Mesh.triangulation (M n)) hreg
local notation "tr₀" =>
  Triangulation.traceFamily (PoissonRectangleQ1Mesh.triangulation (M 0)) iEdge[0]
local notation "Xh[" n "]" => stokesRectangleQ1VelocityTestSpace (M n) (R n) iEdge[n]
local notation "Qh[" n "]" => stokesRectanglePZeroMeanZero (M n)

variable [IsFiniteMeasure μ[Ω]] [∀ n, Nonempty (I n)]

local notation "E₀" => NavierStokesL4Embedding.ofRectangularPartition
  (PoissonRectangleQ1Mesh.toPoissonRectanglePartition (M 0))

set_option synthInstance.maxHeartbeats 220000 in
-- Infer the physical convection and mixed Sobolev instances.
set_option maxHeartbeats 5000000 in
-- Instantiate the rate estimate with the embedding and carriers of the fitted meshes.
/-- **Proposition 8.8** of [elman2014finite] at a fixed nonsingular Reynolds
number, with the physical convection embedding supplied by the first
fitted rectangular mesh. The assembled enclosed Q₁–P₀ method uses the
macroelement pressure jump of (8.57) and satisfies (8.58). -/
theorem proposition_8_8_enclosed_rectangular_q1p0_of_mesh_embedding
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (conn : ∀ n, StokesRectangleMacroelementConnectivity (G n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    (hno : PoissonRectangleNoPinchedVertices (M 0))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : H[Ω])
    (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E₀ (stokesBoundaryTrace Ω tr₀ univ) 0 ν ℓ
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0))
    (hNewton :
      (scaledNavierStokesMixedJacobian Ω E₀ X Q ν (stokesVelocityOfH2 Ω u)).IsInvertible) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ (uh : Xh[n]) (ph : Qh[n]),
      IsIdeallyStabilizedNavierStokes Ω E₀ Xh[n] Qh[n] (A n) ν 0 ℓ uh ph ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - uh.val) +
        ‖weakDeriv p 0 - (ph : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  obtain ⟨C, hC, hrate⟩ := proposition_8_8_enclosed_rectangular_q1p0
    M R hreg A G conn refs hno hρ ha hmesh E₀ ℓ hν u p hp hexact hNewton
  refine ⟨C, hC, hrate.mono ?_⟩
  intro n hn
  obtain ⟨y, hsol, herr⟩ := hn
  exact ⟨y.fst, ν • y.snd, hsol, herr⟩

end
end ElmanSilvesterWathen.Chapter08
