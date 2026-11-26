/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramEstimatorEfficiency

/-!
# Shape-uniform control from the localized parallelogram moment equations

The center and midpoint weak residual rows on a whole-side patch control
the actual solved physical bubble correction. The midpoint balance sums
the incident cells, with a common midpoint moment for both orientations.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T

/-- The physical momentum error paired against a single-component cell test. -/
def stokesParallelogramMomentumErrorTest {T : Opens V} (e : StokesVelocity T) (p : StokesPressure T)
    (k : Fin 2) (b : H[T]) : ℝ :=
  stokesVelocityForm T e (PiLp.single 2 k b) - stokesPressureForm T p (PiLp.single 2 k b)

set_option maxHeartbeats 9200000 in
-- The physical errors, generators, and volume measures depend on the cell index.
/-- Uniform local efficiency of one solved momentum component on a finite
patch of affine parallelograms. The hypotheses are the localized weak
balance on the physical centers and on each active side's midpoint.
The side incidence gives the multiplicity of the common stress moment.
The remaining volume error is the center-moment oscillation. -/
theorem stokesParallelogramPatch_momentumEfficiency_of_rows (β : ℝ) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {I : Type*} {v : I → Fin 4 → V}
      (hv : ∀ j, IsCyclicStrictConvexQuadrilateral (v j))
      (hp : ∀ j, v j 0 + v j 2 = v j 1 + v j 3)
      (T : I) (P : Finset I), T ∈ P →
      (∀ j ∈ P, ‖((parallelogramLinearPart (hv j)).symm : V →L[ℝ] V)‖ *
        ‖(parallelogramLinearPart (hv j) : V →L[ℝ] V)‖ ≤ β) →
      ∀ (A : Finset (Fin 4)) (Iₐ : Fin 4 → Finset I) (a₀ : Fin 4 → I → Fin 4),
      (∀ a ∈ A, (Iₐ a).Nonempty ∧ Iₐ a ⊆ P) →
      ∀ {B : BoundaryData (quadrilateralOpenCell (v T))} (tr : B.TraceFamily),
      B.σ = (∑ a : Fin 4, EuclideanSpace.edgeMeasure (v T a) (v T (a + 1))) →
      ∀ (s : Lp ℝ 2 B.σ) (k : Fin 2)
        (e : ∀ j, StokesVelocity (quadrilateralOpenCell (v j)))
        (p r : ∀ j, StokesPressure (quadrilateralOpenCell (v j))),
      let K := fun j => quadrilateralOpenCell (v j)
      let b := fun j a => poissonParallelogramBubbleH1 (hv j) a
      let E := fun j => gradNorm (e j k) + ‖p j‖
      let h := fun j => max ‖v j 1 - v j 0‖ ‖v j 3 - v j 0‖
      (∀ j ∈ P, Elliptic.load (K j) (r j) (b j none) =
        stokesParallelogramMomentumErrorTest (e j) (p j) k (b j none)) →
      (∀ a ∈ A, ((Iₐ a).card : ℝ) * stokesParallelogramMidpointMoment (hv T) a s =
        ∑ j ∈ Iₐ a, (Elliptic.load (K j) (r j) (b j (some (a₀ a j))) -
          stokesParallelogramMomentumErrorTest (e j) (p j) k (b j (some (a₀ a j))))) →
      gradNorm (stokesParallelogramMomentumCorrection (hv T) A (hp T) tr (r T) s : H[K T]) ≤
        C * ∑ j ∈ P, (E j + h j * ‖r j - poissonParallelogramCenterProjection (hv j) (r j)‖) := by
  obtain ⟨C₀, hC₀, hsolve⟩ := exists_poissonParallelogramBubbleExpansion_gradNorm_le_rows
  obtain ⟨C₁, hC₁, hgeom⟩ := exists_parallelogram_normalized_chart_norms_le
  let R := (27 / 4) * β + 1
  let U := 2 * C₁ * R
  let V₀ := 3 * (C₁ * β)
  let W := 5 * (U + (U + V₀))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  refine ⟨C₀ * (C₁ * β) * W + 1, by positivity, ?_⟩
  intro I v hv hp T P hT hβP A Iₐ a₀ hI B tr hσ s k e p r K b E h hcen hside
  classical
  let d (j : I) := Real.sqrt |LinearMap.det (parallelogramLinearPart (hv j) : V →ₗ[ℝ] V)|
  let O (j : I) := h j * ‖r j - poissonParallelogramCenterProjection (hv j) (r j)‖
  let L (j : I) := E j + O j
  let X := ∑ j ∈ P, L j
  have hE (j : I) : 0 ≤ E j := add_nonneg (gradNorm_nonneg _) (norm_nonneg _)
  have hh (j : I) : 0 ≤ h j := (norm_nonneg _).trans (le_max_left _ _)
  have hO (j : I) : 0 ≤ O j := mul_nonneg (hh j) (norm_nonneg _)
  have hL (j : I) : 0 ≤ L j := add_nonneg (hE j) (hO j)
  have hX : 0 ≤ X := Finset.sum_nonneg fun j _ => hL j
  have hl (j : I) (hj : j ∈ P) : L j ≤ X := Finset.single_le_sum (fun j _ => hL j) hj
  have hgrad (j : I) (hj : j ∈ P) (a : Option (Fin 4)) : gradNorm (b j a) ≤ V₀ := by
    refine (poissonParallelogramBubble_gradNorm_le_three (hv j) (hp j) a).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hgeom (hv j)).2.1.trans (mul_le_mul_of_nonneg_left (hβP j hj) hC₁.le)) (by norm_num)
  have hweak (j : I) (hj : j ∈ P) (a : Option (Fin 4)) :
      |stokesParallelogramMomentumErrorTest (e j) (p j) k (b j a)| ≤ V₀ * L j := by
    have hm := stokesCellMomentum_single_abs_le (e j) (p j) (b j a) k
    exact hm.trans ((mul_le_mul (le_add_of_nonneg_right (hO j)) (hgrad j hj a)
      (gradNorm_nonneg _) (hL j)).trans_eq (mul_comm _ _))
  have hres (j : I) (hj : j ∈ P) : (h j) * ‖r j‖ ≤ R * L j := by
    have hmoment : |∫ x in (K j : Set V), r j x * poissonParallelogramBubble (hv j) none x| ≤
        E j * gradNorm (b j none) := by
      have hload := Elliptic.load_apply (K j) (r j) (b j none)
      have heq : (∫ x in (K j : Set V), r j x * fn (b j none) x) =
          ∫ x in (K j : Set V), r j x * poissonParallelogramBubble (hv j) none x :=
        integral_congr_ae (EventuallyEq.rfl.mul (fn_poissonParallelogramBubbleH1 (hv j) none))
      have hr := hcen j hj
      rw [hload, heq] at hr
      rw [hr]
      exact stokesCellMomentum_single_abs_le _ _ _ _
    refine (poissonParallelogram_centerResidual_le_of_moment_bound
      (hv j) (hp j) (r j) (hE j) hmoment).trans ?_
    have hcoeff : (27 / 4 : ℝ) *
        (‖((parallelogramLinearPart (hv j)).symm : V →L[ℝ] V)‖ *
          ‖(parallelogramLinearPart (hv j) : V →L[ℝ] V)‖) ≤ (27 / 4) * β :=
      mul_le_mul_of_nonneg_left (hβP j hj) (by norm_num)
    change _ * E j + O j ≤ R * L j
    have h₁ := mul_le_mul_of_nonneg_right hcoeff (hE j)
    have h₂ : 0 ≤ (27 / 4) * β * O j := by positivity
    dsimp only [R, L]
    linarith only [h₁, h₂, hE j]
  have hload (j : I) (hj : j ∈ P) (a : Option (Fin 4)) :
      |Elliptic.load (K j) (r j) (b j a)| ≤ U * L j := by
    have hd : d j ≤ C₁ * h j := (hgeom (hv j)).2.2.trans
      (mul_le_mul_of_nonneg_left (parallelogramLinearPart_norm_le_max_edge (hv j) (hp j)) hC₁.le)
    rw [Elliptic.load_apply_inner]
    calc
      _ ≤ ‖r j‖ * ‖weakDeriv (b j a) 0‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖r j‖ * (2 * (C₁ * h j)) := mul_le_mul_of_nonneg_left
        ((poissonParallelogramBubble_volumeNorm_le (hv j) (hp j) a).trans
          (mul_le_mul_of_nonneg_left hd zero_le_two)) (norm_nonneg _)
      _ = (2 * C₁) * (h j * ‖r j‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hres j hj) (by positivity)).trans_eq (by
        dsimp only [U]
        ring)
  have hm (a : Fin 4) (ha : a ∈ A) :
      |stokesParallelogramMidpointMoment (hv T) a s| ≤ (U + V₀) * X := by
    let m := stokesParallelogramMidpointMoment (hv T) a s
    have hn : 1 ≤ ((Iₐ a).card : ℝ) := by exact_mod_cast (hI a ha).1.card_pos
    calc
      |m| ≤ ((Iₐ a).card : ℝ) * |m| := le_mul_of_one_le_left (abs_nonneg _) hn
      _ = |((Iₐ a).card : ℝ) * m| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((Iₐ a).card : ℝ))]
      _ ≤ ∑ j ∈ Iₐ a, (U + V₀) * L j := by
        rw [hside a ha]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' := (hI a ha).2 hj
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add (hload j hj' _) (hweak j hj' _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (hI a ha).2 (fun j _ _ => hL j)) (add_nonneg hU hV)
  let z := stokesParallelogramMomentumCorrection (hv T) A (hp T) tr (r T) s
  let co := (poissonParallelogramBubbleCoordinates (hv T) A (hp T)).symm z
  let m (a : Option ↥A) := Elliptic.load (K T) (r T) (b T (a.map Subtype.val)) -
    a.elim 0 (fun j => stokesParallelogramMidpointMoment (hv T) j.val s)
  have hz : poissonParallelogramBubbleExpansion (hv T) A co = (z : H[K T]) :=
    congrArg Subtype.val
      ((poissonParallelogramBubbleCoordinates (hv T) A (hp T)).apply_symm_apply z)
  have hu (a : Option ↥A) : |m a| ≤ (U + (U + V₀)) * X := by
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add
      ((hload T hT _).trans (mul_le_mul_of_nonneg_left (hl T hT) hU)) ?_)
    cases a with
    | none => simp only [Option.elim, abs_zero]; positivity
    | some a => exact hm a a.property
  have hsum : (∑ a, |m a|) ≤ W * X := by
    have hc : (Fintype.card (Option ↥A) : ℝ) ≤ 5 := by
      exact_mod_cast (show Fintype.card (Option ↥A) ≤ 5 by
        simpa [Fintype.card_option, Fintype.card_coe] using Nat.succ_le_succ A.card_le_univ)
    calc
      _ ≤ ∑ _a : Option ↥A, (U + (U + V₀)) * X := Finset.sum_le_sum fun a _ => hu a
      _ = (Fintype.card (Option ↥A) : ℝ) * ((U + (U + V₀)) * X) := by simp [nsmul_eq_mul]
      _ ≤ 5 * ((U + (U + V₀)) * X) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by dsimp only [W]; ring
  have hreg := (hgeom (hv T)).1.trans (mul_le_mul_of_nonneg_left (hβP T hT) hC₁.le)
  have hsol := hsolve (hv T) (hp T) A co m (fun a => by
    rw [hz]
    exact stokesParallelogramMomentumCorrection_generator_row (hv T) A (hp T) tr hσ (r T) s a)
  rw [hz] at hsol
  change gradNorm (z : H[K T]) ≤ _
  refine hsol.trans ?_
  let A₀ := parallelogramLinearPart (hv T)
  let N := ‖(A₀ : V →L[ℝ] V)‖ * (d T)⁻¹
  change C₀ * ‖(A₀ : V →L[ℝ] V)‖ * (d T)⁻¹ * (∑ a, |m a|) ≤ (C₀ * (C₁ * β) * W + 1) * X
  calc
    _ = C₀ * (N * (∑ a, |m a|)) := by dsimp only [N]; ring
    _ ≤ C₀ * ((C₁ * β) * (W * X)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hreg hsum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hC₀.le
    _ = (C₀ * (C₁ * β) * W) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hX

set_option maxHeartbeats 4400000 in
-- The cell shape and boundary trace measures are indexed by the patch.
/-- The solved velocity corrections and the physical divergence residual
satisfy local efficiency on a parallelogram patch admitting the exact
localized weak center and midpoint balances. The constant is independent
of the patch size and depends only on the chart condition bound. -/
theorem theorem_3_18_localEfficiency_parallelogram_patch_of_rows (β : ℝ) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {I : Type*} {v : I → Fin 4 → V}
      (hv : ∀ j, IsCyclicStrictConvexQuadrilateral (v j))
      (hp : ∀ j, v j 0 + v j 2 = v j 1 + v j 3)
      (T : I) (P : Finset I), T ∈ P →
      (∀ j ∈ P, ‖((parallelogramLinearPart (hv j)).symm : V →L[ℝ] V)‖ *
        ‖(parallelogramLinearPart (hv j) : V →L[ℝ] V)‖ ≤ β) →
      ∀ (A : Finset (Fin 4)) (Iₐ : Fin 4 → Finset I) (a₀ : Fin 4 → I → Fin 4),
      (∀ a ∈ A, (Iₐ a).Nonempty ∧ Iₐ a ⊆ P) →
      ∀ {B : BoundaryData (quadrilateralOpenCell (v T))} (tr : B.TraceFamily),
      B.σ = (∑ a : Fin 4, EuclideanSpace.edgeMeasure (v T a) (v T (a + 1))) →
      ∀ (s : Fin 2 → Lp ℝ 2 B.σ)
        (e : ∀ j, StokesVelocity (quadrilateralOpenCell (v j)))
        (p : ∀ j, StokesPressure (quadrilateralOpenCell (v j)))
        (r : Fin 2 → ∀ j, StokesPressure (quadrilateralOpenCell (v j)))
        (d : StokesPressure (quadrilateralOpenCell (v T))),
      let K := fun j => quadrilateralOpenCell (v j)
      let b := fun j a => poissonParallelogramBubbleH1 (hv j) a
      let h := fun j => max ‖v j 1 - v j 0‖ ‖v j 3 - v j 0‖
      stokesDivergence (K T) (e T) = -d →
      (∀ k j, j ∈ P → Elliptic.load (K j) (r k j) (b j none) =
        stokesParallelogramMomentumErrorTest (e j) (p j) k (b j none)) →
      (∀ k a, a ∈ A → ((Iₐ a).card : ℝ) * stokesParallelogramMidpointMoment (hv T) a (s k) =
        ∑ j ∈ Iₐ a, (Elliptic.load (K j) (r k j) (b j (some (a₀ a j))) -
          stokesParallelogramMomentumErrorTest (e j) (p j) k (b j (some (a₀ a j))))) →
      Real.sqrt ((∑ k : Fin 2, gradNorm
        (stokesParallelogramMomentumCorrection (hv T) A (hp T) tr (r k T) (s k) : H[K T]) ^ 2) +
          ‖d‖ ^ 2) ≤ C * ∑ k : Fin 2, ∑ j ∈ P,
          (gradNorm (e j k) + ‖p j‖ +
            h j * ‖r k j - poissonParallelogramCenterProjection (hv j) (r k j)‖) := by
  obtain ⟨C₀, hC₀, hcell⟩ := stokesParallelogramPatch_momentumEfficiency_of_rows β hβ
  refine ⟨2 * C₀ + 2, by positivity, ?_⟩
  intro I v hv hp T P hT hβP A Iₐ a₀ hI B tr hσ s e p r d K b h hd hcen hside
  let L (k : Fin 2) (j : I) := gradNorm (e j k) + ‖p j‖ +
    h j * ‖r k j - poissonParallelogramCenterProjection (hv j) (r k j)‖
  let F (k : Fin 2) := ∑ j ∈ P, L k j
  let X := ∑ k : Fin 2, F k
  let z (k : Fin 2) := gradNorm
    (stokesParallelogramMomentumCorrection (hv T) A (hp T) tr (r k T) (s k) : H[K T])
  have hL (k : Fin 2) (j : I) : 0 ≤ L k j := by
    have hsize : 0 ≤ h j := (norm_nonneg _).trans (le_max_left _ _)
    exact add_nonneg (add_nonneg (gradNorm_nonneg _) (norm_nonneg _))
      (mul_nonneg hsize (norm_nonneg _))
  have hF (k : Fin 2) : 0 ≤ F k := Finset.sum_nonneg fun _ _ => hL k _
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => hF _
  have hFX (k : Fin 2) : F k ≤ X :=
    Finset.single_le_sum (f := F) (fun k _ => hF k) (Finset.mem_univ k)
  have hz (k : Fin 2) : z k ≤ C₀ * X :=
    (hcell hv hp T P hT hβP A Iₐ a₀ hI tr hσ (s k) k e p (r k) (hcen k) (hside k)).trans
      (mul_le_mul_of_nonneg_left (hFX k) hC₀.le)
  have hgrad (k : Fin 2) : gradNorm (e T k) ≤ X := by
    have hl : L k T ≤ F k := Finset.single_le_sum (fun j _ => hL k j) hT
    have hsize : 0 ≤ h T := (norm_nonneg _).trans (le_max_left _ _)
    exact ((le_add_of_nonneg_right (norm_nonneg (p T))).trans
      (le_add_of_nonneg_right (mul_nonneg hsize (norm_nonneg _)))).trans (hl.trans (hFX k))
  have hdiv : ‖d‖ ≤ 2 * X := calc
    ‖d‖ = ‖stokesDivergence (K T) (e T)‖ := by rw [hd, norm_neg]
    _ ≤ ∑ k : Fin 2, gradNorm (e T k) := by
      rw [stokesDivergence_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
        norm_weakDeriv_single_le_gradNorm (e T k) k)
    _ ≤ ∑ _ : Fin 2, X := Finset.sum_le_sum fun k _ => hgrad k
    _ = _ := by simp [two_mul]
  change Real.sqrt ((∑ k : Fin 2, z k ^ 2) + ‖d‖ ^ 2) ≤ (2 * C₀ + 2) * X
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)),
    Fin.sum_univ_two]
  calc
    _ ≤ (C₀ * X) ^ 2 + (C₀ * X) ^ 2 + (2 * X) ^ 2 :=
      add_le_add (add_le_add (pow_le_pow_left₀ (gradNorm_nonneg _) (hz 0) 2)
        (pow_le_pow_left₀ (gradNorm_nonneg _) (hz 1) 2))
        (pow_le_pow_left₀ (norm_nonneg _) hdiv 2)
    _ ≤ _ := by nlinarith only [sq_nonneg (C₀ * X), mul_nonneg (mul_nonneg hC₀.le hX) hX]

end

end ElmanSilvesterWathen.Chapter03
