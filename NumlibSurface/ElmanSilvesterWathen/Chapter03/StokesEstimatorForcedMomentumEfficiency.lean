/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedMoments

/-!
# Cell momentum efficiency with volume force

The global lift of the positive center bubble tests one cell's volume
residual. Its trace vanishes on every side. The resulting moment bounds
the full volume residual up to the center-moment oscillation. The same
residual controls the change of the solved local correction when the full
volume load is added.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

set_option maxHeartbeats 6200000 in
-- The center lift must be identified on the global mixed trace and every cell carrier.
/-- An aspect-scaled cell momentum error and center-moment oscillation
bound the scaled full volume residual. The physical center test is
supported on the selected cell and its positive bubble measures the
constant part of the residual. -/
theorem stokesRectangle_forcedMomentum_cell_efficiency
    {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
    (R : PoissonRectangleSideRefinement M)
    (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
    (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4))
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
    (hσs : ∀ e : I × Fin 4,
      (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
    (f : Fin 2 → StokesPressure Ω)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hMom : ∀ v : (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI)
      (M.essentialSides D)).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
        stokesRectangleMixedMomentumLoad R D f n v)
    (i : I) (k : Fin 2) :
    let T := M.cells i
    let r := stokesRectangleForcedMomentum M f wT pT k i
    T.size * ‖r‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T.aspect *
      (gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) +
        ‖stokesRectangleRestrictPressure M i (p - ph)‖) +
      T.size * ‖r - rectangleCenterWeightedProjection T r‖ := by
  classical
  obtain ⟨b, F, hF, hb, hfront, hi, hother⟩ := exists_poissonRectangleCenterBubbleLift M i
  let tg := M.triangulation.traceFamily hI
  let Γ := M.essentialSides D
  have hΓ : Γ ⊆ frontier (Ω : Set V) :=
    poissonRectangleEssentialSides_subset_frontier M R D hD
  have hDir : poissonBoundaryTrace tg Γ b = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hfull := tg.traceL_ae_eq 2 ENNReal.ofNat_ne_top b F hb hF
    refine (poissonBoundaryTrace_ae_eq tg Γ b).trans (Filter.EventuallyEq.trans
      (ae_restrict_of_ae hfull) ?_)
    exact (ae_restrict_mem (M.measurableSet_essentialSides D)).mono
      (fun _ hx => hfront (hΓ hx))
  let v : StokesVelocity Ω := PiLp.single 2 k b
  have hv : stokesBoundaryTrace Ω tg Γ v = 0 := by
    apply PiLp.ext
    intro j
    rw [stokesBoundaryTrace_apply]
    change poissonBoundaryTrace tg Γ (v j) = 0
    by_cases hj : j = k
    · subst j
      simpa only [v, PiLp.single_eq_same] using hDir
    · simp only [v, PiLp.single_eq_of_ne 2 hj, map_zero]
  let z (j : I) := poissonRectangleRestrictH1 M j b
  have hfn (j : I) : fn (z j) =ᵐ[μ[(M.cells j).cell]] F :=
    (fn_restrictL (M.cell_le j) b).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le j) hb)
  have hz (j : I) (hj : j ≠ i) : z j = 0 := by
    apply ext_of_fn_ae_eq
    have hF0 : F =ᵐ[μ[(M.cells j).cell]] 0 :=
      (ae_restrict_mem (M.cells j).cell.isOpen.measurableSet).mono
        (fun _ hx => hother j hj (subset_closure hx))
    exact (hfn j).trans (hF0.trans (fn_zero (E := V) (F := ℝ)).symm)
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n k
  have hside (g : I × Fin 4) :
      ⟪s g, poissonRectangleSideTraceL M R g b⟫_ℝ = 0 := by
    have pre := (poissonRectangleSideTraceL_ae_eq M R g b).trans
      (poissonRectangleSideTrace_of_representative M R g b hF hb)
    have hp₀ : F =ᵐ[poissonRectangleSideMeasure M g] 0 := by
      refine (ae_mem_segment _ _).mono fun x hx => ?_
      have hxg : x ∈ (M.cells g.1).edge g.2 := hx
      have hcl := (M.cells g.1).edge_subset_closure_cell g.2 hxg
      by_cases he : g.1 = i
      · rcases g with ⟨j, a⟩
        change j = i at he
        subst j
        refine (hi hcl).trans ?_
        rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hxg
        obtain ⟨t, _, rfl⟩ := hxg
        simp [poissonRectangleBubble_on_side]
      · exact hother g.1 he hcl
    rw [L2.inner_eq_integral_mul]
    exact integral_eq_zero_of_ae ((pre.trans hp₀).mono fun x hx => by
      change s g x * poissonRectangleSideTraceL M R g b x = 0
      rw [hx, Pi.zero_apply, mul_zero])
  let e (j : I) := stokesRectangleRestrictVelocity M j (u - w)
  let q (j : I) := stokesRectangleRestrictPressure M j (p - ph)
  let L (j : I) := stokesVelocityForm (M.cells j).cell (e j) (PiLp.single 2 k (z j)) -
    stokesPressureForm (M.cells j).cell (q j) (PiLp.single 2 k (z j))
  let r (j : I) := stokesRectangleForcedMomentum M f wT pT k j
  have hrow := stokesRectangleMixedMomentum_single_eq_cell_sums R B tr hI D hD hσ hσs
    f n u w p ph wT pT hw hp hMom b k hv
  change (∑ j, L j) = (∑ j, ⟪r j, weakDeriv (z j) 0⟫_ℝ) -
    ∑ g : I × Fin 4, ⟪s g, poissonRectangleSideTraceL M R g b⟫_ℝ at hrow
  simp only [hside, Finset.sum_const_zero, sub_zero] at hrow
  have hsumL : (∑ j, L j) = L i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      have hb₀ : (PiLp.single 2 k (z j) : StokesVelocity (M.cells j).cell) = 0 := by
        rw [hz j hj]
        apply PiLp.ext
        intro a
        by_cases h : a = k
        · subst a
          rw [PiLp.single_eq_same]
          rfl
        · rw [PiLp.single_eq_of_ne 2 h]
          rfl
      simp only [L, hb₀, map_zero, sub_zero]
    · simp
  have hsumV : (∑ j, ⟪r j, weakDeriv (z j) 0⟫_ℝ) = ⟪r i, weakDeriv (z i) 0⟫_ℝ := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      rw [hz j hj]
      change ⟪r j, (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2
        (M.cells j).cell volume 0) 0⟫_ℝ = 0
      rw [map_zero, inner_zero_right]
    · simp
  rw [hsumL, hsumV] at hrow
  have hzi : fn (z i) =ᵐ[μ[(M.cells i).cell]] poissonRectangleBubble (M.cells i) none :=
    (hfn i).trans ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
      (fun _ hx => hi (subset_closure hx)))
  have htest :
      L i = ∫ x in ((M.cells i).cell : Set V),
        r i x * poissonRectangleBubble (M.cells i) none x := by
    rw [hrow, L2.inner_eq_integral_mul]
    exact integral_congr_ae (EventuallyEq.rfl.mul (by simpa only [weakDeriv_zero] using hzi))
  apply rectangle_volumeResidual_le_of_centerMoment_bound (M.cells i) (r i) (z i)
    (add_nonneg (gradNorm_nonneg _) (norm_nonneg _)) hzi
  rw [← htest]
  exact stokesCellMomentum_single_abs_le _ _ _ _

set_option maxHeartbeats 3200000 in
-- The full and zero-volume corrections lie in the same physical bubble space.
/-- Adding the full momentum volume load increases the correction
gradient by at most an aspect-controlled multiple of the scaled cell
residual norm. Both corrections use the same prescribed stress data. -/
theorem stokesRectangleMomentumCorrection_gradNorm_le_zero_add_volume
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
    {C : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ (T : PoissonRectangle) (A : Finset (Fin 4))
        (v : poissonRectangleBubbleSpace T A),
      ‖(poissonRectangleBubbleCoordinates T A).symm v‖ ≤
        C * Real.sqrt T.aspect * gradNorm (v : H[T.cell]))
    (r : ∀ i, StokesPressure (M.cells i).cell)
    (s : ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e)) (i : I) :
    let T := M.cells i
    gradNorm (stokesRectangleMomentumCorrection M R D r s i : H[T.cell]) ≤
      gradNorm (stokesRectangleMomentumCorrection M R D 0 s i : H[T.cell]) +
        5 * C * Real.sqrt T.aspect * (T.size * ‖r i‖) := by
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let z := stokesRectangleMomentumCorrection M R D r s i
  let z₀ := stokesRectangleMomentumCorrection M R D 0 s i
  let d := z - z₀
  have hd :
      gradNorm (d : H[T.cell]) ^ 2 = ⟪r i, weakDeriv (d : H[T.cell]) 0⟫_ℝ := by
    rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
    change Elliptic.dirichletForm T.cell ((z : H[T.cell]) - (z₀ : H[T.cell])) d = _
    rw [map_sub, sub_apply, stokesRectangleMomentumCorrection_spec,
      stokesRectangleMomentumCorrection_spec]
    simp only [Pi.zero_apply, Elliptic.load_apply_inner, inner_zero_left]
    ring
  let K := 5 * C * Real.sqrt T.aspect * (T.size * ‖r i‖)
  have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hV : ‖weakDeriv (d : H[T.cell]) 0‖ ≤
      T.size * (5 * (C * Real.sqrt T.aspect * gradNorm (d : H[T.cell]))) :=
    (poissonRectangleBubbleSpace_weakDeriv_zero_norm_le T A d).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcoord T A d) (by norm_num)) hsize)
  have hs : gradNorm (d : H[T.cell]) ^ 2 ≤ K * gradNorm (d : H[T.cell]) := calc
    _ = ⟪r i, weakDeriv (d : H[T.cell]) 0⟫_ℝ := hd
    _ ≤ ‖r i‖ * ‖weakDeriv (d : H[T.cell]) 0‖ := real_inner_le_norm _ _
    _ ≤ ‖r i‖ * (T.size * (5 * (C * Real.sqrt T.aspect * gradNorm (d : H[T.cell])))) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ = _ := by dsimp only [K]; ring
  have hdK : gradNorm (d : H[T.cell]) ≤ K := by
    rcases (gradNorm_nonneg (d : H[T.cell])).eq_or_lt with hz | hz
    · rw [← hz]
      exact hK
    · apply (mul_le_mul_iff_right₀ hz).mp
      simpa only [pow_two, mul_comm K (gradNorm (d : H[T.cell]))] using hs
  change gradNorm (z : H[T.cell]) ≤ gradNorm (z₀ : H[T.cell]) + K
  rw [show (z : H[T.cell]) = (z₀ : H[T.cell]) + (d : H[T.cell]) by
    change (z : H[T.cell]) = (z₀ : H[T.cell]) + ((z : H[T.cell]) - (z₀ : H[T.cell]))
    abel]
  exact (gradNorm_add_le _ _).trans (add_le_add_right hdK _)

end
end ElmanSilvesterWathen.Chapter03
