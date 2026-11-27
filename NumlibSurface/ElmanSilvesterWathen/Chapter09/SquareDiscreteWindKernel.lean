/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter09.DiscreteWindKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityNodalVelocity

/-! # A physical square Taylor–Hood wind with nonzero exact divergence -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter10 Chapter11 EuclideanSpace MeasureTheory
  Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

section Cavity

variable {L Hc : ℝ} (hL : 0 < L) (hH : 0 < Hc)
local notation "G" => rectangularCavity L Hc
local notation "S₁" => SobolevEuclidean 2 1 2 G
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "U₂" => StokesVelocity G
local notation "P₂" => StokesPressure G

variable {I : Type*} [Finite I]
variable (M : PoissonRectangleQ1Mesh (rectangularCavity L Hc) I)
  (R : PoissonRectangleSideRefinement M)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype cavityQ2FreeNodeFintype

include hL hH R
set_option maxHeartbeats 3700000 in
-- On one component the exact divergence is an injective directional derivative.
/-- When the free scalar velocity nodes outnumber the pressure vertices,
the actual no-slip Taylor–Hood velocity space contains a field that is
divergence-free against every discrete pressure test and has nonzero exact
weak divergence. The field can be supported in a single velocity component. -/
theorem cavityTaylorHood_exists_pressureTested_not_exactDivergence
    (hcard : Fintype.card (CavityQ2FreeNode M) > Fintype.card M.Vertex) (i : Fin 2) :
    ∃ u : stokesRectangleQ2VelocitySpace M,
      (∀ q : stokesRectangleQ1PressureSpace M, stokesPressureForm G q u = 0) ∧
      stokesDivergence G u ≠ 0 ∧ ∀ j : Fin 2, j ≠ i → (u : U₂) j = 0 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let S := rectangularQ2FreeScalarSpace M (cavityQ2FreeNodes M)
  let Q := stokesRectangleQ1PressureSpace M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  let J : S →ₗ[ℝ] U₂ := (WithLp.linearEquiv 2 ℝ (Fin 2 → S₁)).symm.toLinearMap.comp
    ((LinearMap.single ℝ (fun _ : Fin 2 => S₁) i).comp S.subtype)
  let A : S →ₗ[ℝ] (M.Vertex → ℝ) :=
    LinearMap.pi fun j => (stokesPressureForm G (ψ j)).toLinearMap.comp J
  have hJ (s : S) (j : Fin 2) : J s j = if j = i then (s : S₁) else 0 := by
    change (Pi.single i (s : S₁) : Fin 2 → S₁) j = _
    exact Pi.single_apply i s.val j
  have hJmem (s : S) : J s ∈ stokesRectangleQ2VelocitySpace M := by
    rw [← cavityQ2ComponentSpace_eq_velocity hL hH M R]
    change ∀ j : Fin 2, J s j ∈ S
    intro j
    by_cases hj : j = i
    · simpa only [hJ, ite_eq_left hj] using s.property
    · simp only [hJ, ite_eq_right hj]
      exact S.zero_mem
  have hnot : ¬Function.Injective A := by
    intro h
    have hfin := A.finrank_le_finrank_of_injective h
    rw [Module.finrank_eq_card_basis (rectangularQ2FreeScalarBasis M (cavityQ2FreeNodes M)),
      Module.finrank_pi] at hfin
    exact (not_le_of_gt hcard) hfin
  have hex : ∃ s : S, s ≠ 0 ∧ A s = 0 := by
    by_contra ho
    apply hnot
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    exact ho ⟨x - y, hne, by rw [map_sub, hxy, sub_self]⟩
  obtain ⟨s, hs, hsA⟩ := hex
  refine ⟨⟨J s, hJmem s⟩, ?_, ?_, ?_⟩
  · let B : Q →ₗ[ℝ] ℝ := ((stokesPressureForm G).flip (J s)).toLinearMap.comp Q.subtype
    have hB : B = 0 := by
      apply ψ.ext
      intro j
      change stokesPressureForm G (ψ j) (J s) = 0
      exact congrFun hsA j
    intro q
    change B q = 0
    rw [hB, LinearMap.zero_apply]
  · intro h
    have hd : stokesDivergence G (J s) = weakDeriv (s : S₁) (MultiIndexLE.single i) := by
      rw [stokesDivergence_apply, Finset.sum_eq_single i]
      · simp [hJ]
      · intro j _ hj
        rw [hJ, ite_eq_right hj, ← weakDerivL_apply, map_zero]
      · simp
    rw [hd] at h
    have hmem := ((hJmem s) i).2
    rw [hJ, ite_eq_left rfl] at hmem
    have ht := (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hmem
    exact hs (Subtype.ext (enclosedScalar_eq_zero_of_partial_eq_zero T
      (rectangularCavity_hasSmoothDensity hL hH) i (s : S₁) ht h))
  · intro j hj
    simp only [hJ, ite_eq_right hj]

end Cavity

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 4 4
local notation "E" => Fin 4 × Fin 4
local notation "h₁" => (zero_lt_one : (0 : ℝ) < 1)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype cavityQ2FreeNodeFintype

private theorem square4_domain : poissonUniformSquareDomain 3 1 = G := by
  apply Opens.ext
  norm_num [poissonUniformSquareDomain, rectangularCavity, EuclideanSpace.rect, and_assoc]

private def square4_parentMesh : PoissonRectangleQ1Mesh G E :=
  square4_domain ▸ (poissonUniformSquareMesh 3 h₁).mesh

private def square4_partition : PoissonRectanglePartition G E :=
  square4_parentMesh.toPoissonRectanglePartition

private theorem square4_faceToFace : square4_partition.FaceToFace :=
  square4_parentMesh.meet

private def square4_mesh : PoissonRectangleQ1Mesh G E :=
  square4_partition.diagonalMesh square4_faceToFace

private theorem square4_cells (e : E) : square4_mesh.cells e = poissonUniformSquareCell h₁ e := by
  have transport {D O : Opens V} (h : D = O) (M : PoissonRectangleQ1Mesh D E) :
      (h ▸ M : PoissonRectangleQ1Mesh O E).cells e = M.cells e := by
    subst O
    rfl
  change square4_parentMesh.cells e = _
  rw [square4_parentMesh, transport]
  exact (poissonUniformSquareMesh 3 h₁).cells_eq e

private theorem square4_vertex (e : E) (j : Fin 4) :
    (square4_mesh.cells e).vertex j =
      WithLp.toLp 2
        ![(((e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) : ℕ) : ℝ),
          (((e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) : ℕ) : ℝ)] := by
  rw [square4_cells]
  ext a
  change ((poissonUniformSquareCell h₁ e).linearPart
    (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) +
      (poissonUniformSquareCell h₁ e).center) a = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases j <;> fin_cases a <;>
    norm_num [poissonUniformSquareCell, poissonReferenceTensorNode,
      Approximation.TensorLagrange.node, poissonSquareCorner, quadrilateralVertexIndex, q1Axis] <;>
    ring

private theorem square4_pressure_card_le : Fintype.card square4_mesh.Vertex ≤ 25 := by
  let point (i : Fin 5 × Fin 5) : V := WithLp.toLp 2 ![(i.1 : ℕ), (i.2 : ℕ)]
  have hpoint (x : square4_mesh.Vertex) : ∃ i : Fin 5 × Fin 5, point i = x.val := by
    obtain ⟨⟨e, j⟩, hj⟩ := x.property
    let a := (poissonSquareCorner j).1
    let b := (poissonSquareCorner j).2
    have he₁ := e.1.isLt
    have he₂ := e.2.isLt
    have ha := a.isLt
    have hb := b.isLt
    let i : Fin 5 × Fin 5 := (⟨e.1.val + a.val, by omega⟩, ⟨e.2.val + b.val, by omega⟩)
    refine ⟨i, ?_⟩
    change (square4_mesh.cells e).vertex j = x.val at hj
    exact (square4_vertex e j).symm.trans hj
  choose loc hloc using hpoint
  have hinj : Function.Injective loc := by
    intro a b h
    exact Subtype.ext ((hloc a).symm.trans ((congrArg point h).trans (hloc b)))
  exact (Fintype.card_le_of_injective loc hinj).trans_eq (by norm_num)

private theorem square4_tensorNode (e : E) (j : Fin 2 → Fin 3) :
    (square4_mesh.cells e).tensorNode G₂ j = WithLp.toLp 2
      ![(e.1.val : ℝ) + (j 0).val / 2, (e.2.val : ℝ) + (j 1).val / 2] := by
  rw [square4_cells]
  ext a
  rw [PoissonRectangle.tensorNode, PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases a <;>
    norm_num [poissonUniformSquareCell, poissonReferenceTensorNode,
      Approximation.TensorLagrange.node, PoissonRectangleNodalGrid.evenlySpaced] <;>
    ring

private theorem latticeCoordinate (n : ℕ) :
    (((n + 1) / 2 : ℕ) : ℝ) + (((n + 1) % 2 : ℕ) : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by
  have h : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := by omega
  have hr : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) + (((n + 1) % 2 : ℕ) : ℝ) =
      (n : ℝ) + 1 := by exact_mod_cast h
  linarith only [hr]

private theorem square4_velocity_card_ge : 49 ≤ Fintype.card (CavityQ2FreeNode square4_mesh) := by
  let point (i : Fin 7 × Fin 7) : V := WithLp.toLp 2
    ![((i.1.val : ℝ) + 1) / 2, ((i.2.val : ℝ) + 1) / 2]
  have hinj : Function.Injective point := by
    intro x y h
    have hcoord (j : Fin 2) := congrArg (fun v : V => v j) h
    have h₀ : ((x.1.val : ℝ) + 1) / 2 = ((y.1.val : ℝ) + 1) / 2 := hcoord 0
    have h₁' : ((x.2.val : ℝ) + 1) / 2 = ((y.2.val : ℝ) + 1) / 2 := hcoord 1
    exact Prod.ext (Fin.ext (by exact_mod_cast (show (x.1.val : ℝ) = y.1.val by linarith)))
      (Fin.ext (by exact_mod_cast (show (x.2.val : ℝ) = y.2.val by linarith)))
  have hnode (i : Fin 7 × Fin 7) : point i ∈ square4_mesh.tensorNodeSet G₂ := by
    have ha := i.1.isLt
    have hb := i.2.isLt
    let e : E := (⟨(i.1.val + 1) / 2, by omega⟩, ⟨(i.2.val + 1) / 2, by omega⟩)
    let j : Fin 2 → Fin 3 := ![⟨(i.1.val + 1) % 2, by omega⟩, ⟨(i.2.val + 1) % 2, by omega⟩]
    refine ⟨(e, j), ?_⟩
    change (square4_mesh.cells e).tensorNode G₂ j = point i
    rw [square4_tensorNode]
    have h₀ := latticeCoordinate i.1.val
    have h₁' := latticeCoordinate i.2.val
    change WithLp.toLp 2 ![
      (((i.1.val + 1) / 2 : ℕ) : ℝ) + (((i.1.val + 1) % 2 : ℕ) : ℝ) / 2,
      (((i.2.val + 1) / 2 : ℕ) : ℝ) + (((i.2.val + 1) % 2 : ℕ) : ℝ) / 2] = point i
    rw [h₀, h₁']
  have hinterior (i : Fin 7 × Fin 7) : point i ∈ (G : Set V) := by
    have ha : (i.1.val : ℝ) < 7 := by exact_mod_cast i.1.isLt
    have hb : (i.2.val : ℝ) < 7 := by exact_mod_cast i.2.isLt
    change ((i.1.val : ℝ) + 1) / 2 ∈ Ioo 0 4 ∧ ((i.2.val : ℝ) + 1) / 2 ∈ Ioo 0 4
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  have hin (i : Fin 7 × Fin 7) : point i ∈ interior (G : Set V) := by
    rw [(rectangularCavity 4 4).isOpen.interior_eq]
    exact hinterior i
  let nodes (i : Fin 7 × Fin 7) : CavityQ2FreeNode square4_mesh :=
    ⟨⟨point i, hnode i⟩, fun hi => hi.2 (hin i)⟩
  have h : Function.Injective nodes := fun _ _ hi =>
    hinj (congrArg (fun v : CavityQ2FreeNode square4_mesh => v.val.val) hi)
  simpa using Fintype.card_le_of_injective nodes h

set_option maxHeartbeats 1800000 in
-- Compare the actual pressure-vertex count with the interior tensor nodes.
/-- On the physical four-by-four square grid of unit cells, the no-slip
Taylor–Hood pair has a velocity with zero pairing against all bilinear
pressures and nonzero weak divergence in the horizontal direction. No
conservative enclosed PCD wind represents the same physical velocity. -/
theorem squareTaylorHood_exists_pressureTested_not_exactDivergence :
    ∃ M : PoissonRectangleQ1Mesh G E, (∀ e, M.cells e = poissonUniformSquareCell h₁ e) ∧
      ∃ u : stokesRectangleQ2VelocitySpace M,
        (∀ q : stokesRectangleQ1PressureSpace M, stokesPressureForm G q u = 0) ∧
        stokesDivergence G u ≠ 0 ∧ (u : StokesVelocity G) 1 = 0 ∧
        ¬∃ W : EnclosedPCDWind (rectangularCavityBoundaryData
          (L := 4) (H := 4) (by norm_num) (by norm_num)),
          ∀ i, fn ((u : StokesVelocity G) i) =ᵐ[volume.restrict (G : Set V)]
            fun x => W.field x i := by
  let R := square4_partition.diagonalSideRefinement square4_faceToFace
  have hcard : Fintype.card (CavityQ2FreeNode square4_mesh) > Fintype.card square4_mesh.Vertex :=
    square4_pressure_card_le.trans_lt ((show 25 < 49 by decide).trans_le square4_velocity_card_ge)
  obtain ⟨u, hp, hd, h⟩ := cavityTaylorHood_exists_pressureTested_not_exactDivergence
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4) square4_mesh R hcard 0
  refine ⟨square4_mesh, square4_cells, u, hp, hd, h 1 (by decide), ?_⟩
  rintro ⟨W, hW⟩
  exact hd (discreteWind_exactDivergence_zero_of_enclosedPCD W u hW)

end

end ElmanSilvesterWathen.Chapter09
