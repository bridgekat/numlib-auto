/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section02

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical traces on the Poiseuille square

This module accompanies Chapter 3 of [elman2014finite]. The Poiseuille square has physical
arclength, outward unit normals, and the Gauss–Green formula of the translated rectangle.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "G" => rectangularCavity 2 2

private def squareShift : V ≃ᵃⁱ[ℝ] V :=
  AffineIsometryEquiv.vaddConst ℝ (planeVector 1 1)

private theorem squareShift_apply (x : V) (i : Fin 2) : squareShift x i = x i + 1 := by
  fin_cases i <;> simp [squareShift, PiLp.add_apply]

private theorem preimage_squareShift : squareShift ⁻¹' (G : Set V) = (S : Set V) := by
  ext x
  change (squareShift x 0 ∈ Ioo (0 : ℝ) 2 ∧ squareShift x 1 ∈ Ioo (0 : ℝ) 2) ↔
    (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)
  simp only [squareShift_apply, mem_Ioo]
  constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem preimage_squareShift_symm : squareShift.symm ⁻¹' (S : Set V) = (G : Set V) := by
  rw [← preimage_squareShift, preimage_preimage]
  simp

private theorem squareShift_normal (x : V) :
    rectangularCavityNormal 2 2 (squareShift x) = squareStokesNormal x := by
  rw [rectangularCavityNormal_eq_square (by norm_num : 0 < (2 : ℝ)) (by norm_num)]
  congr 1
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rectangularCavityNormalize, squareShift_apply]

private theorem squareShift_arclength :
    squareStokesArclength.map squareShift = rectangularCavityArclength 2 2 := by
  rw [rectangularCavityArclength_two_eq_map_square]
  congr 1
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [squareShift_apply]

private theorem squareShift_measurePreserving : MeasurePreserving squareShift :=
  measurePreserving_add_right (volume : Measure V) (planeVector 1 1)

set_option maxHeartbeats 1200000 in
-- The change of variables connects the square and physical rectangle measures.
private theorem square_integral_div_eq (F : V → V)
    (hF : ContinuousOn F (closure (S : Set V))) (hD : ContDiffOnClosure ℝ 1 F (S : Set V)) :
    ∫ x in (S : Set V), EuclideanSpace.div F x =
      ∫ x, ⟪F x, squareStokesNormal x⟫_ℝ ∂squareStokesArclength := by
  let B := rectangularCavityBoundaryData (by norm_num : 0 < (2 : ℝ)) (by norm_num : 0 < (2 : ℝ))
  let F' (y : V) := F (squareShift.symm y)
  have hd : ContDiffOnClosure ℝ 1 F' (G : Set V) := by
    have h := ContDiffOnClosure.comp_affineIsometryEquiv
      squareStokesDomain.isOpen hD squareShift.symm
    rwa [preimage_squareShift_symm] at h
  have hcl : closure (G : Set V) = squareShift.symm ⁻¹' closure (S : Set V) := by
    rw [← preimage_squareShift_symm]
    exact (squareShift.symm.toHomeomorph.preimage_closure _).symm
  have hc : ContinuousOn F' (closure (G : Set V)) :=
    hF.comp squareShift.symm.continuous.continuousOn (fun y hy => by
      rw [hcl] at hy
      exact hy)
  have hEmb : MeasurableEmbedding squareShift := squareShift.toHomeomorph.measurableEmbedding
  have hG := B.integral_div_eq F' hc hd
  change (∫ y in (G : Set V), EuclideanSpace.div F' y) =
    ∫ y, ⟪F' y, rectangularCavityNormal 2 2 y⟫_ℝ ∂rectangularCavityArclength 2 2 at hG
  rw [← squareShift_measurePreserving.setIntegral_preimage_emb
    hEmb, preimage_squareShift, ← squareShift_arclength, hEmb.integral_map] at hG
  have hit : (∫ x in (S : Set V), EuclideanSpace.div F' (squareShift x)) =
      ∫ x in (S : Set V), EuclideanSpace.div F x := by
    apply setIntegral_congr_fun squareStokesDomain.isOpen.measurableSet
    intro x hx
    have ha := (hD.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (squareStokesDomain.isOpen.mem_nhds hx)
    have he : DifferentiableAt ℝ F (squareShift.symm (squareShift x)) := by simpa using ha
    have hd' := EuclideanSpace.div_comp_affineIsometryEquiv squareShift he
    have hid (v : V) : squareShift.linearIsometryEquiv v = v := rfl
    simpa only [hid, squareShift.symm_apply_apply, F'] using hd'
  rwa [hit, show (fun x => ⟪F' (squareShift x), rectangularCavityNormal 2 2 (squareShift x)⟫_ℝ) =
    fun x => ⟪F x, squareStokesNormal x⟫_ℝ by
      funext x
      rw [squareShift_normal]
      simp [F']] at hG

/-- The Poiseuille square has physical arclength, outward unit normals,
and the Gauss–Green formula of the translated rectangle. -/
def squareStokesBoundaryData : BoundaryData S where
  σ := squareStokesArclength
  ν := squareStokesNormal
  isBounded := by
    have he : (S : Set V) = (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V) := by
      ext x
      rw [EuclideanSpace.mem_rect]
      change (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ↔ _
      simp only [mem_Ioo]
      tauto
    rw [he]
    exact Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  isFiniteMeasure := squareStokesSurface.finite
  measure_compl_frontier := ae_iff.mp squareStokesSurface.ae_frontier
  aestronglyMeasurable_ν := squareStokesSurface.normal_measurable
  ae_norm_ν := squareStokesSurface.ae_unit_normal
  integral_div_eq := square_integral_div_eq

/-- The Gauss–Green measure and normal give exactly the earlier classical surface. -/
theorem squareStokesBoundaryData_surface :
    StokesSurface.ofBoundaryData squareStokesBoundaryData = squareStokesSurface := rfl

private theorem squareStokes_conormal (x : V) (hx : x ∈ frontier (S : Set V)) :
    ⟪x, squareStokesNormal x⟫_ℝ = 1 := by
  have hcoord (i : Fin 2) : x i ∈ Icc (-1 : ℝ) 1 := by
    have hcl : closure (S : Set V) ⊆ (EuclideanSpace.proj i) ⁻¹' Icc (-1 : ℝ) 1 :=
      closure_minimal (fun z hz => by
        change z 0 ∈ Ioo (-1 : ℝ) 1 ∧ z 1 ∈ Ioo (-1 : ℝ) 1 at hz
        fin_cases i
        · exact Ioo_subset_Icc_self hz.1
        · exact Ioo_subset_Icc_self hz.2) (isClosed_Icc.preimage (EuclideanSpace.proj i).continuous)
    exact hcl hx.1
  have hnot : x ∉ (S : Set V) := by
    rw [frontier, squareStokesDomain.isOpen.interior_eq] at hx
    exact hx.2
  have hside : x 1 = 1 ∨ x 1 = -1 ∨ x 0 = 1 ∨ x 0 = -1 := by
    by_contra! h
    apply hnot
    exact ⟨⟨lt_of_le_of_ne (hcoord 0).1 h.2.2.2.symm, lt_of_le_of_ne (hcoord 0).2 h.2.2.1⟩,
      ⟨lt_of_le_of_ne (hcoord 1).1 h.2.1.symm, lt_of_le_of_ne (hcoord 1).2 h.1⟩⟩
  unfold squareStokesNormal
  split_ifs with hy₁ hy₀ hx₁ <;>
    simp_all [EuclideanSpace.inner_single_right]

private theorem squareStokes_transversal : squareStokesBoundaryData.HasTransversalField := by
  obtain ⟨r, hr⟩ := squareStokesBoundaryData.isBounded.closure.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x • x, χ.contDiff.smul contDiff_id, χ.hasCompactSupport.smul_right, ?_⟩
  filter_upwards [squareStokesBoundaryData.ae_mem_frontier] with x hx
  have hχ : χ x = 1 := χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by linarith [le_max_left r 0]) (hr hx.1))
  change 1 ≤ ⟪χ x • x, squareStokesNormal x⟫_ℝ
  rw [hχ, one_smul, squareStokes_conormal x hx]

/-- The physical square trace family supplies the boundary conditions of
the Poiseuille mixed outflow problem. -/
def squareStokesTraceFamily : squareStokesBoundaryData.TraceFamily := by
  have hConvex : Convex ℝ (S : Set V) :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hn : (S : Set V).Nonempty := by
    refine ⟨0, ?_⟩
    change (0 : ℝ) ∈ Ioo (-1) 1 ∧ (0 : ℝ) ∈ Ioo (-1) 1
    norm_num [mem_Ioo]
  exact squareStokesBoundaryData.traceFamily squareStokes_transversal
    (fun _ _ hp => Convex.hasSmoothDensity squareStokesBoundaryData.isBounded hConvex hn hp)
    (fun _ _ hp => Convex.hasUniformSmoothDensity squareStokesBoundaryData.isBounded hConvex hn hp)

/-- Translation of the physical rectangle gives the Sobolev extension
domain for the Poiseuille square. -/
theorem squareStokes_isSobolevExtensionDomainAll : IsSobolevExtensionDomainAll 2 S :=
  (rectangularCavity_isSobolevExtensionDomainAll (by norm_num : 0 < (2 : ℝ))
    (by norm_num)).of_preimage_affine (ContinuousLinearEquiv.refl ℝ V) (planeVector 1 1)
      preimage_squareShift.symm

end
end ElmanSilvesterWathen.Chapter03
