/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQuadrilateralHomothety
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralSeamTransfer

/-! # Midpoint seam tests at independent physical length scales -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "m[" D "]" => volume.restrict (D : Set V)


section ScaledTrapezoids

open PoissonRectangleNodalGrid

local notation "Slope" => Icc (-(1 / 2) : ℝ) (1 / 2)
local notation "Mesh[" ht "," hs "," c "]" =>
  PoissonConvexQuadrilateralMesh.homothetic (trapezoidPairMesh ht) hs c

private theorem transportedNode {U : Opens V} {I : Type*} [Finite I]
    (P : PoissonConvexQuadrilateralMesh U I) {s : ℝ} (hs : 0 < s) (c : V)
    {k : ℕ} (g : PoissonRectangleNodalGrid k) (hr : ∀ l, g.axis l.rev = -g.axis l)
    (i : I) (r : Fin 2 → Fin (k + 1)) :
    PoissonConvexQuadrilateralMesh.homotheticNodeEquiv P hs c g hr
        ((P.assembly g hr).nodeIndex i r) =
      ((PoissonConvexQuadrilateralMesh.homothetic P hs c).assembly g hr).nodeIndex i r := by
  apply Subtype.ext
  change c + s • quadrilateralElementMap (P.vertex i) (poissonReferenceTensorNode g.axis r) =
    quadrilateralElementMap (fun j => c + s • P.vertex i j)
      (poissonReferenceTensorNode g.axis r)
  exact (quadrilateralElementMap_similarity c s _ _).symm

variable {t : ℝ} (ht : t ∈ Slope) {s : ℝ} (hs : 0 < s) (c : V)

private def scaledBasis :
    StokesQuadrilateralMacroelementBasis trapezoidPairPressureLabel
      trapezoidPairVelocityIncidence Mesh[ht, hs, c] := by
  let M := trapezoidPairMesh ht
  let B := trapezoidPairBasis ht
  let p := PoissonConvexQuadrilateralMesh.homotheticNodeEquiv M hs c
    (evenlySpaced (k := 1) (by decide)) (evenlySpaced_axis_rev (by decide))
  let v := PoissonConvexQuadrilateralMesh.homotheticNodeEquiv M hs c
    (evenlySpaced (k := 2) (by decide)) (evenlySpaced_axis_rev (by decide))
  refine StokesQuadrilateralMacroelementBasis.ofNodes Mesh[ht, hs, c]
    (B.pressureNode.trans p) (B.velocityNode.trans v.toEmbedding) ?_ ?_
  · intro i r
    change _ = p (B.pressureNode (trapezoidPairPressureLabel i r))
    rw [← B.pressureIncidence]
    exact (transportedNode M hs c _ _ i r).symm
  · intro i k r
    change v (B.velocityNode k) = _ ↔ _
    have he : v (M.q2Assembly.nodeIndex i r) = (Mesh[ht, hs, c]).q2Assembly.nodeIndex i r :=
      transportedNode M hs c _ _ i r
    rw [← he]
    exact v.injective.eq_iff.trans (B.velocityIncidence i k r)

private theorem scaledBasis_inside (k : Fin 3) :
    ((scaledBasis ht hs c).velocityNode k : V) ∈
      (stokesQuadrilateralHomotheticDomain (trapezoidPairDomain t) hs c : Set V) := by
  let M := trapezoidPairMesh ht
  let z := trapezoidPairFreeNodes ht k
  have hz : (z : V) ∈ (trapezoidPairDomain t : Set V) := by
    obtain ⟨⟨i, r⟩, he⟩ := z.property.1
    have hc : (z : V) ∈ closure (trapezoidPairDomain t : Set V) := by
      rw [← he]
      exact closure_mono (M.partition.cell_le i) (M.q2Assembly.node_mem i r)
    by_contra hn
    exact z.property.2 ⟨hc, by rwa [(trapezoidPairDomain t).isOpen.interior_eq]⟩
  exact ⟨z, hz, rfl⟩

private def seamNode (j : Fin 2) : Fin 2 → Fin 3 := if j = 0 then ![2, 1] else ![0, 1]

set_option maxHeartbeats 1800000 in
-- Compare the actual tensor rows after transporting their ordered chart nodes.
private theorem scaledBasis_flux (j : Fin 2) :
    let M := Mesh[ht, hs, c]
    let U := stokesQuadrilateralHomotheticDomain (trapezoidPairDomain t) hs c
    (∫ x in (M.partition.cell j : Set V),
      stokesDivergence U ((scaledBasis ht hs c).velocityBasis (0, 2)) x) =
      if j = 0 then s * (2 / 3 : ℝ) else -(s * (2 / 3)) := by
  dsimp only
  let M := Mesh[ht, hs, c]
  let B := scaledBasis ht hs c
  let B₀ := trapezoidPairBasis ht
  have hinc : trapezoidPairVelocityIncidence j 2 (seamNode j) := by fin_cases j <;> rfl
  have hn := (B.velocityIncidence j 2 (seamNode j)).mpr hinc
  have hn₀ := (B₀.velocityIncidence j 2 (seamNode j)).mpr hinc
  obtain ⟨w, z, hQ, hz⟩ := exists_stokesMacroelement_twoPointLegendreRule
  have hbase := trapezoidPair_sharedMidpoint_flux ht j
  rw [B₀.velocityBasis_eq, hn₀,
    stokesBilinearCell_integratedDivergence_single (trapezoidPairMesh ht) hQ hz] at hbase
  rw [B.velocityBasis_eq, hn, stokesBilinearCell_integratedDivergence_single M hQ hz]
  change -(∑ i, stokesBilinearQ2Q1DivergenceGauss
    (fun a => c + s • (trapezoidPairMesh ht).vertex j a) 0 w z i (seamNode j)) = _
  simp_rw [stokesBilinearQ2Q1DivergenceGauss_similarity w z hz c hs
    ((trapezoidPairMesh ht).strictConvex j)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, ← mul_neg, hbase]
  split <;> ring

private theorem scaledBasis_energy :
    let U := stokesQuadrilateralHomotheticDomain (trapezoidPairDomain t) hs c
    let u := (scaledBasis ht hs c).velocityBasis (0, 2)
    let u₀ := (trapezoidPairBasis ht).velocityBasis (0, 2)
    stokesVelocityForm U u u = stokesVelocityForm (trapezoidPairDomain t) u₀ u₀ := by
  dsimp only
  let M := Mesh[ht, hs, c]
  let U := stokesQuadrilateralHomotheticDomain (trapezoidPairDomain t) hs c
  let _ : IsFiniteMeasure m[trapezoidPairDomain t] := trapezoidPair_finiteMeasure ht
  let _ : IsFiniteMeasure m[U] :=
    isFiniteMeasure_restrict.mpr (M.partition.bounded.measure_lt_top (μ := volume)).ne
  exact (stokesQuadrilateralMacroelement_basisForms_similarity trapezoidPairPressureLabel
    trapezoidPairVelocityIncidence (trapezoidPairBasis ht) (scaledBasis ht hs c)
    hs c (fun _ _ => rfl)).2.2.2 (0, 2) (0, 2)

private theorem midpoint_energy_uniform :
    ∃ B > 0, ∀ (t : ℝ) (ht : t ∈ Slope),
      let v := (trapezoidPairBasis ht).velocityBasis (0, 2)
      stokesVelocityForm (trapezoidPairDomain t) v v ≤ B := by
  let J := ↥Slope
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let M (j : J) := trapezoidPairMesh j.property
  let B (j : J) := trapezoidPairBasis j.property
  have hgeom (e : Fin 2) : ContinuousOn (fun j : J => (M j).vertex e) univ :=
    ((continuous_pi_iff.mp trapezoidPairVertex_continuous e).comp
      continuous_subtype_val).continuousOn
  have h := stokesBilinearMacroelement_continuousOn_velocityEnergy isCompact_univ M
    (fun j => (B j).velocityNode) trapezoidPairVelocityIncidence hgeom
    (fun j => (B j).velocityIncidence) 2 2
  let a (j : J) := stokesVelocityForm (trapezoidPairDomain j.val)
    ((B j).velocityBasis (0, 2)) ((B j).velocityBasis (0, 2))
  have he (j : J) : a j = Elliptic.dirichletForm (trapezoidPairDomain j.val)
      (stokesQuadrilateralQ2NodalVelocity (M j) ((B j).velocityNode 2))
      (stokesQuadrilateralQ2NodalVelocity (M j) ((B j).velocityNode 2)) := by
    dsimp only [a]
    rw [(B j).velocityBasis_eq, stokesVelocityForm_single, ite_eq_left rfl]
  have ha : Continuous a := continuousOn_univ.mp (h.congr fun j _ => he j)
  obtain ⟨K, hK⟩ := (isCompact_range ha).bddAbove
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  exact (hK ⟨⟨t, ht⟩, rfl⟩).trans (le_max_left _ _)

private def fittedScaledSeam {U : Opens V} {I : Type*} [Finite I]
    {M : PoissonConvexQuadrilateralMesh U I}
    (F : StokesQuadrilateralPatchEmbedding M Mesh[ht,hs,c]) :
    StokesFittedQuadrilateralSeam M := by
  let Basis := scaledBasis ht hs c
  let u := Basis.velocityBasis (0, 2)
  let v : stokesQuadrilateralQ2VelocitySpace Mesh[ht,hs,c] :=
    ⟨u, stokesQuadrilateralVelocityBasis_le_Q2 Basis (scaledBasis_inside ht hs c) u.property⟩
  exact ⟨_, Mesh[ht,hs,c], F, v, s * (2 / 3), by positivity, scaledBasis_flux ht hs c⟩

set_option maxHeartbeats 1200000 in
-- Instantiate the mapped midpoint on each independent physical seam.
/-- Every positive homothetic trapezoid pair with matching ambient charts
supplies an actual fitted seam, with flux proportional to its own length
scale and one energy cap independent of the scale and slope. -/
theorem stokesTrapezoidPair_uniform_homothetic_seam :
    ∃ B > 0, ∀ (t : ℝ) (ht : t ∈ Slope) (s : ℝ) (hs : 0 < s) (c : V)
      {U : Opens V} {I : Type*} [Finite I] {M : PoissonConvexQuadrilateralMesh U I}
      (F : StokesQuadrilateralPatchEmbedding M Mesh[ht,hs,c]),
      ∃ seam : StokesFittedQuadrilateralSeam M,
        seam.embedding.fine = F.fine ∧ seam.flux = s * (2 / 3 : ℝ) ∧
          stokesVelocityForm seam.domain seam.test seam.test ≤ B := by
  obtain ⟨B, hB, hb⟩ := midpoint_energy_uniform
  refine ⟨B, hB, fun t ht s hs c U I _ M F => ?_⟩
  refine ⟨fittedScaledSeam ht hs c F, rfl, rfl, ?_⟩
  exact (scaledBasis_energy ht hs c).trans_le (hb t ht)

local notation "Image[" t "," hs "," c "]" =>
  stokesQuadrilateralHomotheticDomain (trapezoidPairDomain t) hs c

private theorem homotheticFiniteVolume {t : ℝ} (ht : t ∈ Slope) {s : ℝ} (hs : 0 < s)
    (c : V) : IsFiniteMeasure m[Image[t,hs,c]] :=
  isFiniteMeasure_restrict.mpr ((Mesh[ht,hs,c]).partition.bounded.measure_lt_top
    (μ := volume)).ne

set_option maxHeartbeats 1650000 in
-- Match the actual pressure and velocity spaces with the transported bases.
/-- Every scaled two-cell fitted trapezoid patch has the same uniform
enclosed mean-zero pressure test constant. The very same physical patch
supplies a seam with length-proportional flux and a uniform energy cap
when its two ordered charts match an ambient fitted mesh. -/
theorem stokesTrapezoidPair_uniform_homothetic_pressureAndSeam :
    ∃ β > 0, ∃ B > 0,
      ∀ (t : ℝ) (ht : t ∈ Slope) (s : ℝ) (hs : 0 < s) (c : V),
        (let _ : IsFiniteMeasure m[Image[t,hs,c]] := homotheticFiniteVolume ht hs c
         ∀ p : ↥(stokesQuadrilateralQ1PressureSpace Mesh[ht,hs,c] ⊓
            stokesMeanZeroPressure Image[t,hs,c]),
          ∃ v : stokesQuadrilateralQ2VelocitySpace Mesh[ht,hs,c],
            stokesVelocityGradientNorm (v : StokesVelocity Image[t,hs,c]) ≤ ‖p‖ ∧
            β * ‖p‖ ^ 2 ≤ stokesPressureForm Image[t,hs,c]
              (p : StokesPressure Image[t,hs,c]) v) ∧
        ∀ {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonConvexQuadrilateralMesh Ω I}
          (F : StokesQuadrilateralPatchEmbedding M Mesh[ht,hs,c]),
          ∃ seam : StokesFittedQuadrilateralSeam M,
            seam.domain = Image[t,hs,c] ∧ seam.embedding.fine = F.fine ∧
              seam.flux = s * (2 / 3 : ℝ) ∧
              stokesVelocityForm seam.domain seam.test seam.test ≤ B := by
  obtain ⟨β, hβ, htest⟩ := trapezoidPair_concrete_uniform_localDivergenceTest
  obtain ⟨B, hB, henergy⟩ := midpoint_energy_uniform
  refine ⟨β, hβ, B, hB, fun t ht s hs c => ⟨?_, ?_⟩⟩
  · intro hfinite p
    let _ : IsFiniteMeasure m[Image[t,hs,c]] := hfinite
    let _ : IsFiniteMeasure m[trapezoidPairDomain t] := trapezoidPair_finiteMeasure ht
    let basis := scaledBasis ht hs c
    let q : ↥(basis.pressureSpace ⊓ stokesMeanZeroPressure Image[t,hs,c]) :=
      ⟨p, stokesQuadrilateralQ1PressureSpace_le_basis basis p.property.1, p.property.2⟩
    obtain ⟨v, hv, hp⟩ := stokesQuadrilateralMacroelement_localDivergenceTest_of_similarity
      (trapezoidPairBasis ht) basis hs c (fun _ _ => rfl) (htest t ht) q
    exact ⟨⟨v, stokesQuadrilateralVelocityBasis_le_Q2 basis (scaledBasis_inside ht hs c)
      v.property⟩, hv, hp⟩
  · intro Ω I hI M F
    refine ⟨fittedScaledSeam ht hs c F, rfl, rfl, rfl, ?_⟩
    exact (scaledBasis_energy ht hs c).trans_le (henergy t ht)

end ScaledTrapezoids

end
end ElmanSilvesterWathen.Chapter03
