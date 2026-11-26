/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesRectangleEquilibration
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleInterfaceHat
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideMomentProjection

/-! # An equilibrated reconstruction on fitted rectangles with essential sides -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "T[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- The prescribed outward traction on a natural side and zero on the other incidences. -/
def stokesRectangleExteriorTraction (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (e : I × Fin 4) (k : Fin 2) : Lp ℝ 2 λ[e] := by
  classical
  exact if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then n e k else 0

private def sideConstant (e : I × Fin 4) (c : ℝ) : Lp ℝ 2 λ[e] :=
  letI : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure
    (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
  Lp.const 2 λ[e] c

private theorem sideConstant_ae (e : I × Fin 4) (c : ℝ) :
    (sideConstant M e c : V → ℝ) =ᵐ[λ[e]] fun _ => c := by
  let : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure
    (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
  exact Lp.coeFn_const _ _ _

private theorem sideConstant_integral (e : I × Fin 4) (c : ℝ) :
    (∫ x, sideConstant M e c x ∂λ[e]) = (λ[e]).real univ * c := by
  rw [integral_congr_ae (sideConstant_ae M e c), integral_const, smul_eq_mul]

/-- Give each selected essential side the constant traction whose integral cancels
the cell resultant. Interior incidences carry zero traction. -/
def stokesRectangleEssentialSideTraction (a₀ : I → Fin 4)
    (f : Fin 2 → StokesPressure Ω) (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (e : I × Fin 4) (k : Fin 2) : Lp ℝ 2 λ[e] :=
  if e.2 = a₀ e.1 then
    sideConstant M e (-(stokesRectangleCellResultant M f
      (stokesRectangleExteriorTraction M R D n) e.1 k) / (λ[e]).real univ)
  else stokesRectangleExteriorTraction M R D n e k

set_option maxHeartbeats 3500000 in
-- Both sides of an interior edge have the same physical measure with dependent L² carriers.
/-- When each selected side is essential, the reconstructed tractions have the
prescribed exterior values, opposite interior values, and zero cell resultants. -/
theorem stokesRectangleEssentialSideTraction_spec
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (a₀ : I → Fin 4) (ha : ∀ i, (i, a₀ i) ∈ D)
    (f : Fin 2 → StokesPressure Ω) (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) :
    let g := stokesRectangleEssentialSideTraction M R D a₀ f n
    (∀ e (he : ¬ poissonRectangleIsBoundarySide M R e) k,
      (g (poissonRectanglePartner M R e he) k : V → ℝ) =ᵐ[λ[e]] fun x => -g e k x) ∧
    (∀ e, poissonRectangleIsBoundarySide M R e → e ∉ D → ∀ k, g e k = n e k) ∧
    stokesRectangleCellForceBalance M f g := by
  classical
  let g := stokesRectangleEssentialSideTraction M R D a₀ f n
  let s := stokesRectangleExteriorTraction M R D n
  have hanchor (e : I × Fin 4) (he : e.2 = a₀ e.1) : e ∈ D := by
    rcases e with ⟨i, a⟩
    change a = a₀ i at he
    subst a
    exact ha i
  have hzero (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
      g e k = 0 := by
    have hae : e.2 ≠ a₀ e.1 := fun h => he (hD e (hanchor e h))
    simp only [g, stokesRectangleEssentialSideTraction, ite_eq_right hae,
      stokesRectangleExteriorTraction, he, false_and, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · intro e he k
    change (g (poissonRectanglePartner M R e he) k : V → ℝ) =ᵐ[λ[e]] fun x => -g e k x
    rw [hzero e he k, hzero _ (poissonRectanglePartner_not_boundary M R e he) k]
    let e' := poissonRectanglePartner M R e he
    let G : V → ℝ := (0 : Lp ℝ 2 λ[e'])
    have hμ : λ[e'] = λ[e] := by
      change edgeMeasure (poissonRectangleSideEndpoints M e').1
        (poissonRectangleSideEndpoints M e').2 = edgeMeasure
          (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
      rw [(poissonRectanglePartner_endpoints M R e he).1]
    have hG : G =ᵐ[λ[e']] (fun _ => 0) := Lp.coeFn_zero ℝ 2 λ[e']
    rw [hμ] at hG
    have hzero' : (fun x => -(0 : Lp ℝ 2 λ[e]) x) =ᵐ[λ[e]] (fun _ => 0) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 λ[e]] with x hx
      change (0 : Lp ℝ 2 λ[e]) x = 0 at hx
      rw [hx, neg_zero]
    exact hG.trans hzero'.symm
  · intro e he hd k
    have hae : e.2 ≠ a₀ e.1 := fun h => hd (hanchor e h)
    simp [stokesRectangleEssentialSideTraction, hae, stokesRectangleExteriorTraction, he, hd]
  · intro i k
    let r := stokesRectangleCellResultant M f s i k
    have hs₀ : s (i, a₀ i) k = 0 := by
      simp [s, stokesRectangleExteriorTraction, ha i]
    have hinc (a : Fin 4) :
        (∫ x, g (i, a) k x ∂λ[(i, a)]) =
          (∫ x, s (i, a) k x ∂λ[(i, a)]) + if a = a₀ i then -r else 0 := by
      by_cases h : a = a₀ i
      · subst a
        have hside : g (i, a₀ i) k = sideConstant M (i, a₀ i) (-r / (λ[(i, a₀ i)]).real univ) :=
          ite_eq_left rfl
        have hz : (∫ x, (0 : Lp ℝ 2 λ[(i, a₀ i)]) x ∂λ[(i, a₀ i)]) = 0 :=
          (integral_congr_ae (Lp.coeFn_zero ℝ 2 λ[(i, a₀ i)])).trans (integral_zero V ℝ)
        rw [hside, sideConstant_integral, hs₀, hz, ite_eq_left rfl, zero_add]
        exact mul_div_cancel₀ _ (poissonRectangleSideMeasure_real_pos M (i, a₀ i)).ne'
      · have hside : g (i, a) k = s (i, a) k := ite_eq_right h
        rw [hside, ite_eq_right h, add_zero]
    change stokesRectangleCellResultant M f g i k = 0
    unfold stokesRectangleCellResultant
    simp_rw [hinc, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, ← add_assoc]
    exact add_neg_cancel r


private theorem volume_resultant_eq_center_moment (i : I) (f : StokesPressure T[i])
    (c : ℝ) (hc : (f : V → ℝ) =ᵐ[volume.restrict (T[i] : Set V)] fun _ => c) :
    (∫ x in (T[i] : Set V), f x) =
      (9 / 4) * ∫ x in (T[i] : Set V), f x * poissonRectangleBubble (M.cells i) none x := by
  have hm : (fun x => f x * poissonRectangleBubble (M.cells i) none x) =ᵐ[
      volume.restrict (T[i] : Set V)] fun x => c * poissonRectangleBubble (M.cells i) none x :=
    hc.mul EventuallyEq.rfl
  rw [integral_congr_ae hc, integral_congr_ae hm, integral_const, smul_eq_mul,
    poissonRectangle_measureReal_cell, integral_const_mul, poissonRectangleBubble_center_integral]
  ring

private theorem side_resultant_eq_midpoint_moment (e : I × Fin 4) (g : Lp ℝ 2 λ[e])
    (c : ℝ) (hc : (g : V → ℝ) =ᵐ[λ[e]] fun _ => c) :
    (∫ x, g x ∂λ[e]) = (3 / 2) * rectangleMidpointResidualMoment (M.cells e.1) e.2 g := by
  have hm : (fun x => g x * poissonRectangleBubble (M.cells e.1) (some e.2) x) =ᵐ[λ[e]]
      fun x => c * poissonRectangleBubble (M.cells e.1) (some e.2) x :=
    hc.mul EventuallyEq.rfl
  have hs : (λ[e]).real univ = poissonRectangleSideLength (M.cells e.1) e.2 := by
    rw [poissonRectangleSideMeasure_real_univ_eq]
    change ‖(M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) -
      (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)‖ = _
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos (M.cells e.1) e.2)]
  have hmid : (∫ x, poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]) =
      (2 / 3) * poissonRectangleSideLength (M.cells e.1) e.2 :=
    poissonRectangleSide_midpoint_integral (M.cells e.1) e.2
  change (∫ x, g x ∂λ[e]) =
    (3 / 2) * ∫ x, g x * poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]
  rw [integral_congr_ae hc, integral_congr_ae hm, integral_const, smul_eq_mul, hs,
    integral_const_mul, hmid]
  ring

/-- For constant body force and constant traction on each side, the center
and midpoint moments recover the exact resultant used in equilibration. -/
theorem stokesRectangleCellResultant_eq_moments
    (f : Fin 2 → StokesPressure Ω) (g : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (i : I) (k : Fin 2) (c : ℝ) (s : Fin 4 → ℝ)
    (hf : (stokesRectangleRestrictPressure M i (f k) : V → ℝ) =ᵐ[
      volume.restrict (T[i] : Set V)] fun _ => c)
    (hg : ∀ a : Fin 4, (g (i, a) k : V → ℝ) =ᵐ[λ[(i, a)]] fun _ => s a) :
    stokesRectangleCellResultant M f g i k =
      (9 / 4) * (∫ x in (T[i] : Set V),
        stokesRectangleRestrictPressure M i (f k) x * poissonRectangleBubble (M.cells i) none x) +
      (3 / 2) * ∑ a : Fin 4, rectangleMidpointResidualMoment (M.cells i) a (g (i, a) k) := by
  rw [stokesRectangleCellResultant, volume_resultant_eq_center_moment M i _ c hf, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => side_resultant_eq_midpoint_moment M (i, a) _ (s a) (hg a)

/-- The constant reconstructed traction on the chosen essential side is
computed directly from the exact center and midpoint moments whenever the
volume and natural data are constant on their respective cells and sides. -/
theorem stokesRectangleEssentialSideTraction_anchor_eq_moments (a₀ : I → Fin 4)
    (f : Fin 2 → StokesPressure Ω) (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (i : I) (k : Fin 2) (c : ℝ) (s : Fin 4 → ℝ)
    (hf : (stokesRectangleRestrictPressure M i (f k) : V → ℝ) =ᵐ[
      volume.restrict (T[i] : Set V)] fun _ => c)
    (hs : ∀ a : Fin 4, (stokesRectangleExteriorTraction M R D n (i, a) k : V → ℝ)
      =ᵐ[λ[(i, a)]] fun _ => s a) :
    (stokesRectangleEssentialSideTraction M R D a₀ f n (i, a₀ i) k : V → ℝ)
      =ᵐ[λ[(i, a₀ i)]] fun _ =>
        -((9 / 4) * (∫ x in (T[i] : Set V),
          stokesRectangleRestrictPressure M i (f k) x * poissonRectangleBubble (M.cells i) none x) +
          (3 / 2) * ∑ a : Fin 4, rectangleMidpointResidualMoment (M.cells i) a
            (stokesRectangleExteriorTraction M R D n (i, a) k)) / (λ[(i, a₀ i)]).real univ := by
  simp only [stokesRectangleEssentialSideTraction, ite_true]
  rw [← stokesRectangleCellResultant_eq_moments M f (stokesRectangleExteriorTraction M R D n)
    i k c s hf hs]
  exact sideConstant_ae M _ _

variable [Fintype I]

/-- One whole essential side per cell suffices to construct the equilibrated
stress for any square-integrable body force and prescribed natural traction.
This applies to a fitted row of rectangles along an essential wall. -/
theorem stokesRectangleEquilibratedStress_exists_of_essentialSide
    (hI : M.triangulation.InteriorEdgesSubset)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (a₀ : I → Fin 4) (ha : ∀ i, (i, a₀ i) ∈ D)
    (f : Fin 2 → StokesPressure Ω) (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (w : StokesVelocity Ω) (ph : StokesPressure Ω) :
    ∃ z : ∀ i, Fin 2 → H[T[i]],
      (∀ i k, (∫ x in (T[i] : Set V), fn (z i k) x) = 0) ∧
      stokesEquilibratedStress (stokesRectangleStressPartition M)
        (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI) (M.essentialSides D)).ker
        (stokesRectangleMixedMomentumLoad R D f n)
        (fun i k j => stokesDiscreteBrokenStress (stokesRectangleStressPartition M) w ph i k j +
          weakDeriv (z i k) (MultiIndexLE.single j)) := by
  let g := stokesRectangleEssentialSideTraction M R D a₀ f n
  obtain ⟨hg, hn, hb⟩ := stokesRectangleEssentialSideTraction_spec M R D hD a₀ ha f n
  obtain ⟨z, hz, _, hS⟩ := stokesRectangleEquilibratedStress_exists M R D hI hD f g n
    hg hn hb w ph
  exact ⟨z, hz, hS⟩


set_option maxHeartbeats 4500000 in
-- Specialize the mixed pressure space and the dependent rectangular corrections.
/-- **Remark 3.20** of [elman2014finite] on a fitted mesh with an essential
side on each cell. The explicit equilibration gives exact local Poisson
corrections whose physical energies certify the mixed error. -/
theorem remark_3_20_fitted_essentialSide
    (hI : M.triangulation.InteriorEdgesSubset)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (a₀ : I → Fin 4) (ha : ∀ i, (i, a₀ i) ∈ D)
    (f : Fin 2 → StokesPressure Ω) (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ} (hγ : 0 < γ) :
    let X := (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI) (M.essentialSides D)).ker
    stokesGradientBStability Ω X Q γ →
    u - w ∈ X → p - ph ∈ Q →
    (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
      stokesRectangleMixedMomentumLoad R D f n v) →
    stokesDivergence Ω u = 0 →
    ∃ z : ∀ i, Fin 2 → H[T[i]],
      (∀ i k, (∫ x in (T[i] : Set V), fn (z i k) x) = 0) ∧
      (∀ i k (v : H[T[i]]), (∑ j : Fin 2,
        ⟪stokesDiscreteBrokenStress (stokesRectangleStressPartition M) w ph i k j +
          weakDeriv (z i k) (MultiIndexLE.single j), weakDeriv v (MultiIndexLE.single j)⟫_ℝ) =
        stokesRectangleCellMomentumLoad M R f
          (stokesRectangleEssentialSideTraction M R D a₀ f n) i k v) ∧
      Real.sqrt (stokesVelocityGradientNorm (u - w) ^ 2 + ‖p - ph‖ ^ 2) ≤
        Real.sqrt ((∑ i, ∑ k, gradNorm (z i k) ^ 2) + ‖stokesDivergence Ω w‖ ^ 2) / γ := by
  intro X hstab he hp hMom hDiv
  let g := stokesRectangleEssentialSideTraction M R D a₀ f n
  obtain ⟨hg, hn, hb⟩ := stokesRectangleEssentialSideTraction_spec M R D hD a₀ ha f n
  obtain ⟨z, hz, hcell, hS⟩ := stokesRectangleEquilibratedStress_exists M R D hI hD f g n
    hg hn hb w ph
  refine ⟨z, hz, hcell, ?_⟩
  have h := remark_3_20 (stokesRectangleStressPartition M) X Q
    (stokesRectangleMixedMomentumLoad R D f n) _ hS u w p ph hMom hDiv he hp hγ hstab
  rwa [stokesEquilibratedIndicator_eq_of_gradientCorrection] at h

end

end ElmanSilvesterWathen.Chapter03
