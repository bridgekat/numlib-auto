/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Ring.Inverse
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterKrylov
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterOseenScaling

/-!
# Perturbation of the scaled outer PCD Krylov bound

Both the exact momentum inverse and the completed pressure inverse enter
the right pressure operator. The small parameter controls these two
effects in fixed Stokes coordinates.
-/

namespace ElmanSilvesterWathen.Chapter09

open Krylov Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "E[" n "]" => EuclideanSpace ℝ n

private theorem normIdentity_le (l : Type*) [Fintype l] [DecidableEq l] :
    ‖(1 : Matrix l l ℝ)‖ ≤ 1 := by
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ zero_le_one
  intro x
  rw [toEuclideanLin_one_apply, one_mul]

private theorem normalizedVelocityInverse {F₀ F : Matrix n n ℝ} (hF₀ : F₀.PosDef)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ) :
    let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
    IsUnit F ∧ ‖G‖ ≤ 2 ∧ ‖G - 1‖ ≤ 2 * δ := by
  intro G
  let U := CFC.sqrt F₀
  let J := U⁻¹ * F * U⁻¹
  let E := J - 1
  have hE : ‖E‖ ≤ δ := h
  have ht : ‖-E‖ < 1 := by rw [norm_neg]; linarith
  have hJ : 1 - -E = J := by dsimp only [E]; abel
  have hu : IsUnit J := hJ ▸ isUnit_one_sub_of_norm_lt_one ht
  have hF : IsUnit F := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
  obtain ⟨hU, _, _⟩ := pcdOuterSqrt_spec hF₀
  have hGi : G = J⁻¹ := by
    change U * F⁻¹ * U = (U⁻¹ * F * U⁻¹)⁻¹
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv U ((isUnit_iff_isUnit_det _).mp hU), Matrix.mul_assoc]
  have hbase := NormedRing.norm_inverse_one_sub_le_of_norm_one_le (normIdentity_le n) ht
  have hdiff := NormedRing.norm_inverse_one_sub_sub_one_le ht
  rw [hJ, ← nonsing_inv_eq_ringInverse, ← hGi, norm_neg] at hbase hdiff
  have hden : 0 < 1 - ‖E‖ := by linarith
  refine ⟨hF, hbase.trans ((div_le_iff₀ hden).mpr (by linarith)), hdiff.trans ?_⟩
  apply (div_le_iff₀ hden).mpr
  have hδ₀ : 0 ≤ δ := (norm_nonneg E).trans hE
  nlinarith only [hE, hδ, mul_nonneg hδ₀ (show 0 ≤ 1 - 2 * ‖E‖ by linarith)]

/-- A stiffness-normalized velocity perturbation of size at most one half
bounds the normalized inverse by two. -/
theorem pcdOuterNormalizedVelocityInverse_norm_le {F₀ F : Matrix n n ℝ}
    (hF₀ : F₀.PosDef) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ) :
    ‖CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀‖ ≤ 2 :=
  (normalizedVelocityInverse hF₀ hδ h).2.1

private theorem pressureBlockDifference (D : Matrix m n ℝ) (G : Matrix n n ℝ)
    (R : Matrix m m ℝ) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hD : ‖D‖ ≤ √2) (hG : ‖G - 1‖ ≤ 2 * δ) (hR : ‖R - 1‖ ≤ δ) :
    ‖D * G * Dᵀ * R - D * Dᵀ‖ ≤ 8 * δ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hR
  have hDt : ‖Dᵀ‖ ≤ √2 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hR' : ‖R‖ ≤ 3 / 2 := by
    calc
      ‖R‖ = ‖R - 1 + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R - 1‖ + ‖(1 : Matrix m m ℝ)‖ := norm_add_le _ _
      _ ≤ _ := by linarith [normIdentity_le m]
  have hs : D * G * Dᵀ * R - D * Dᵀ =
      D * (G - 1) * Dᵀ * R + D * Dᵀ * (R - 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_add_sub_cancel]
  have h₁ : ‖D * (G - 1) * Dᵀ * R‖ ≤ √2 * (2 * δ) * √2 * (3 / 2) := by
    calc
      _ ≤ ‖D * (G - 1) * Dᵀ‖ * ‖R‖ := l2_opNorm_mul _ _
      _ ≤ (‖D * (G - 1)‖ * ‖Dᵀ‖) * ‖R‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖G - 1‖ * ‖Dᵀ‖) * ‖R‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ _ := by gcongr
  have h₂ : ‖D * Dᵀ * (R - 1)‖ ≤ √2 * √2 * δ := by
    calc
      _ ≤ ‖D * Dᵀ‖ * ‖R - 1‖ := l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖Dᵀ‖) * ‖R - 1‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ _ := by gcongr
  rw [hs]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  calc
    _ = (√2 * √2) * (4 * δ) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

omit [DecidableEq n] in
private theorem pressureHalfStepPerturbation (D : Matrix m n ℝ) (H : Matrix m m ℝ)
    {θ δ : ℝ}
    (hstep : ∀ p : E[m], ‖p - (1 / 2 : ℝ) • (D * Dᵀ).toEuclideanLin p‖ ≤ θ * ‖p‖)
    (hH : ‖H - D * Dᵀ‖ ≤ 8 * δ) (p : E[m]) :
    ‖p - (1 / 2 : ℝ) • H.toEuclideanLin p‖ ≤ (θ + 4 * δ) * ‖p‖ := by
  have hp : p - (1 / 2 : ℝ) • H.toEuclideanLin p =
      (p - (1 / 2 : ℝ) • (D * Dᵀ).toEuclideanLin p) -
        (1 / 2 : ℝ) • (H - D * Dᵀ).toEuclideanLin p := by
    rw [map_sub, LinearMap.sub_apply, smul_sub]
    abel
  rw [hp]
  have hdiff := (norm_toEuclideanLin_apply_le (H - D * Dᵀ) p).trans
    (mul_le_mul_of_nonneg_right hH (norm_nonneg p))
  calc
    _ ≤ θ * ‖p‖ + ‖(1 / 2 : ℝ) • (H - D * Dᵀ).toEuclideanLin p‖ :=
      (norm_sub_le _ _).trans (add_le_add (hstep p) le_rfl)
    _ ≤ (θ + 4 * δ) * ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [hdiff]

private theorem pressureUnitOfHalfStep (H : Matrix m m ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < 1)
    (hh : ∀ p : E[m], ‖p - (1 / 2 : ℝ) • H.toEuclideanLin p‖ ≤ q * ‖p‖) :
    IsUnit H := by
  have hn : ‖1 - (1 / 2 : ℝ) • H‖ ≤ q := by
    apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ hq₀
    intro p
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply]
    exact hh p
  have hu := isUnit_one_sub_of_norm_lt_one (hn.trans_lt hq)
  rw [sub_sub_cancel] at hu
  rw [Algebra.smul_def] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- Fixed viscous and mass weights describe the true right-preconditioned
Schur and saddle solves. The full residual is the physical saddle
residual transformed in those weights. -/
def PCDOseenOuterGMRESBound (F₀ F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (P₀ P : Matrix m m ℝ) (a δ : ℝ) : Prop :=
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterResidualScaling F₀ P₀
  let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
  let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
  let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
  let H := D * G * Dᵀ * R
  let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
  let q := Real.sqrt (1 - a / 2) + 4 * δ
  IsUnit F ∧ IsUnit P ∧ IsUnit H ∧ IsUnit K ∧ IsUnit M ∧ IsUnit W ∧
    q ≤ (1 + Real.sqrt (1 - a / 2)) / 2 ∧ q < 1 ∧ ‖H - D * Dᵀ‖ ≤ 8 * δ ∧
    (∀ b x₀ x j, IsMinResidualIterate H.toEuclideanLin b x₀ j x →
      ‖b - H.toEuclideanLin x‖ ≤ q ^ j * ‖b - H.toEuclideanLin x₀‖) ∧
    ∀ b x₀ x j, IsMinResidualIterate L (W.toEuclideanLin b)
      ((W * M).toEuclideanLin x₀) (j + 1) ((W * M).toEuclideanLin x) →
      ‖W.toEuclideanLin (b - K.toEuclideanLin x)‖ ≤
        (2 * √2 + 3) * q ^ j * ‖W.toEuclideanLin (b - K.toEuclideanLin x₀)‖

set_option maxHeartbeats 4800000 in
-- Use the true block triangular operator to transfer both residual bounds.
/-- A perturbation of the two exact right factors by at most the same
small parameter preserves contractivity of the half step and bounds
outer GMRES for both systems. -/
theorem pcdOseenOuterGMRESBound_of_rayleigh {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (hP : IsUnit P) (B : Matrix m n ℝ)
    {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : δ ≤ (1 - Real.sqrt (1 - a / 2)) / 8)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P₀ *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P₀ *ᵥ p)))
    (hE : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ)
    (hR : ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ δ) :
    PCDOseenOuterGMRESBound F₀ F B P₀ P a δ := by
  unfold PCDOseenOuterGMRESBound
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterResidualScaling F₀ P₀
  let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
  let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
  let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
  let H := D * G * Dᵀ * R
  let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
  let θ := Real.sqrt (1 - a / 2)
  let q := θ + 4 * δ
  change IsUnit F ∧ IsUnit P ∧ IsUnit H ∧ IsUnit K ∧ IsUnit M ∧ IsUnit W ∧ q ≤ (1 + θ) / 2 ∧ q < 1 ∧
    ‖H - D * Dᵀ‖ ≤ 8 * δ ∧ _ ∧ _
  have hθ₀ : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ : θ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hδ' : δ ≤ 1 / 2 := by linarith
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hE
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have hqHalf : q ≤ (1 + θ) / 2 := by
    dsimp only [q]
    change δ ≤ (1 - θ) / 8 at hδ
    linarith
  have hq : q < 1 := hqHalf.trans_lt (by linarith)
  obtain ⟨hF, hG, hGdiff⟩ := normalizedVelocityInverse hF₀ hδ' hE
  have hGram := pcdOuter_normalizedSchurBounds hF₀ hP₀ B hB
  obtain ⟨hstep₀, hD⟩ := pcdOuter_gram_contract_bounds D ha₁ hGram
  have hDn : ‖D‖ ≤ √2 :=
    l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (Real.sqrt_nonneg _) (fun x => hD x)
  have hdiff : ‖H - D * Dᵀ‖ ≤ 8 * δ := pressureBlockDifference D G R hδ' hDn hGdiff hR
  have hstep := pressureHalfStepPerturbation D H hstep₀ hdiff
  have hH := pressureUnitOfHalfStep H hq₀ hq hstep
  have hM : IsUnit M := isUnit_fromBlocks_zero₂₁.mpr ⟨hF, hP.neg⟩
  have hW : IsUnit W := pcdOuterResidualScaling_isUnit hF₀ hP₀
  have hScale : W * (K * M⁻¹) * W⁻¹ = fromBlocks 1 0 (D * G) H :=
    pcdOuterOseen_right_scaled hF₀ hP₀ hF hP B
  have hK : IsUnit K := by
    have hh : IsUnit (W * (K * M⁻¹) * W⁻¹) :=
      hScale.symm ▸ isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, hH⟩
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hh))
  have hLower : ∀ u : E[n], ‖(D * G).toEuclideanLin u‖ ≤ (2 * √2) * ‖u‖ := by
    intro u
    refine (norm_toEuclideanLin_apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    exact (l2_opNorm_mul D G).trans
      ((mul_le_mul hDn hG (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hscaleLin : L = (fromBlocks 1 0 (D * G) H).toEuclideanLin :=
    congrArg toEuclideanLin hScale
  refine ⟨hF, hP, hH, hK, hM, hW, hqHalf, hq, hdiff, ?_, ?_⟩
  · intro b x₀ x j hx
    exact pcdOuter_scaledSchur_gmres_of_contract H hq₀ hstep hx
  · intro b x₀ x j hx
    change IsMinResidualIterate L _ _ _ _ at hx
    have hr := pcdOuter_scaledTriangular_gmres_of_contract (D * G) H
      (by positivity : 0 ≤ 2 * √2) hq₀ hq.le hLower hstep (hscaleLin ▸ hx)
    rw [← hscaleLin, pcdOuterScaledRightResidual hM hW b x,
      pcdOuterScaledRightResidual hM hW b x₀] at hr
    exact hr

end
end ElmanSilvesterWathen.Chapter09
