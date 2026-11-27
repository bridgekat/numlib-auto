/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotFaceIncidence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesCartesianBrickFaces

/-! # Physical traction jumps on Cartesian grids constructed from knots -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {nx ny nz : ℕ} (knot : Fin 3 → ℕ → ℝ)
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "E" => StokesBrickFaceIncidence nx ny nz
local notation "nc" => stokesBrickFineTensorCount nx ny nz
local notation "Ω" => StokesBrickKnotGeometry.domain knot nx ny nz
variable (h : ∀ k, StrictMonoOn (knot k) (Iic (stokesBrickFineTensorCount nx ny nz k)))
variable (hn : ∀ k, 0 < stokesBrickFineTensorCount nx ny nz k)

local notation "M" => stokesBrickMeshOfKnots knot h hn
local notation "G" => stokesBrickTensorGridOfKnots knot h hn
local notation "K[" i "]" => AffineCellPartition.cell (PoissonBrickMesh.partition M) i
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "P" => navierStokesBrickPartition M

include h hn in
private theorem endpoints_lt (a : Fin 3) : knot a 0 < knot a (nc a) :=
  h a (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl) (hn a)

include h hn in
/-- Smooth restrictions are dense in the physical knot box's Sobolev space. -/
theorem navierStokesKnotBrick_hasSmoothDensity : SobolevEuclidean.HasSmoothDensity 3 2 Ω := by
  let lo (a : Fin 3) := knot a 0
  let hi (a : Fin 3) := knot a (nc a)
  have hne : (axisBox lo hi : Set V).Nonempty := by
    let x : V := WithLp.toLp 2 (fun a => (lo a + hi a) / 2)
    refine ⟨x, mem_axisBox.2 fun a => ?_⟩
    change lo a < (lo a + hi a) / 2 ∧ (lo a + hi a) / 2 < hi a
    have ha : lo a < hi a := endpoints_lt knot h hn a
    exact ⟨by linarith, by linarith⟩
  exact Convex.hasSmoothDensity (axisBox_isBounded lo hi) (convex_axisBox lo hi) hne (by norm_num)

/-- The Cartesian knot box has its physical scalar $H^1$ to $L^4$ embedding. -/
def navierStokesKnotBrickEmbedding : NavierStokesL4Embedding Ω :=
  NavierStokesL4Embedding.ofExtensionThree
    ((isSobolevExtensionDomainAll_axisBox (fun a => knot a 0) (fun a => knot a (nc a))
      (endpoints_lt knot h hn)).isSobolevExtensionDomain 2)

/-- The Cartesian cell charts of the constructed conforming knot mesh. -/
def navierStokesKnotBrickCell (i : J) : StokesBrickCartesianCell M i :=
  (G).cartesianCell i rfl

/-- The actual physical incidence involution provides the residual's oriented
face pairing. Exterior faces are the fixed incidences of this involution. -/
def navierStokesKnotBrickFacePairing :
    NavierStokesCartesianBrickFacePairing (navierStokesKnotBrickCell knot h hn) where
  partner :=
    ⟨StokesBrickFaceIncidence.partner, StokesBrickFaceIncidence.partner,
      StokesBrickFaceIncidence.partner_involutive, StokesBrickFaceIncidence.partner_involutive⟩
  involutive := StokesBrickFaceIncidence.partner_involutive
  measure_eq e := ((G).incidenceFaceMeasure_partner e).symm

set_option maxHeartbeats 4000000 in
-- The physical box and each cell use independently assembled Sobolev and trace spaces.
/-- **Equation (8.63)** of [elman2014finite] on an arbitrary physical
Cartesian grid constructed from strictly ordered knots. Adjacent cells
carry the two halves of the physical traction jump. Each exterior face
carries its one outward traction and the prescribed natural load acts
through the ambient weak equation. -/
theorem equation_8_63_cartesian_knots
    {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω (navierStokesKnotBrickEmbedding knot h hn) D gD ν
      (navierStokesLoad Ω f + ℓN) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      (((M).nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (wT : ∀ i, Fin 3 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (wT i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (pT i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω (navierStokesKnotBrickEmbedding knot h hn) uh (u - uh) v =
          navierStokesCartesianBrickFaceResidual (navierStokesKnotBrickCell knot h hn)
            (navierStokesKnotBrickFacePairing knot h hn) ν f wT pT v q + ℓN v :=
  equation_8_63_cartesian_brick_faces (navierStokesKnotBrickCell knot h hn)
    (navierStokesKnotBrickFacePairing knot h hn) (navierStokesKnotBrick_hasSmoothDensity knot h hn)
    (navierStokesKnotBrickEmbedding knot h hn) f D ℓN hu uh ph hw hp

end

end ElmanSilvesterWathen.Chapter08
