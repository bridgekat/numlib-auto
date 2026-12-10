/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.ReducedSchur

/-!
# Continuity of the weighted augmentation and convergence of homotopy
-/

open Set Filter Complementarity Complementarity.InteriorPoint ContinuousLinearMap
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z
local notation "Y" => WithLp 2 (V × W)
local notation "U" => ι → ℝ

/-- The negatives of the two diagonal coefficients from §11.7.4
of [facchinei2003finite]. -/
noncomputable def smoothedDiagonalWeights (μ : ℝ) (p : P) : U × U :=
  (fun i => 1 - p.1 i / Real.sqrt (p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ),
    fun i => 1 - p.2.1 i / Real.sqrt (p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ))

private noncomputable def mixedOutputEquiv : W ≃ₗ[ℝ] U × Z :=
  (WithLp.linearEquiv 2 ℝ (V × Z)).trans
    ((WithLp.linearEquiv 2 ℝ U).prodCongr (LinearEquiv.refl ℝ Z))

/-- The complementary principal invertibility and reduced mixed P₀
assumptions of Lemma 11.7.4. -/
def HasMixedPZeroReducedSchur (D : P →L[ℝ] W) (r s : U) : Prop :=
  let A := (mixedOutputEquiv (ι := ι) (Z := Z)).toLinearMap.comp (firstBlock D.toLinearMap)
  let B := (mixedOutputEquiv (ι := ι) (Z := Z)).toLinearMap.comp (secondBlock D.toLinearMap)
  let C := (mixedOutputEquiv (ι := ι) (Z := Z)).toLinearMap.comp (freeBlock D.toLinearMap)
  ∃ T : (complementaryZeroIndices r s → ℝ) ≃ₗ[ℝ] (complementaryZeroIndices r s → ℝ),
    T.toLinearMap = complementaryPrincipal A B r s ∧
    IsMixedPZero
      ((reducedComplementarySchur A B r s T).comp
        (A.comp (extendComplementaryCoords (complementaryRetainedIndices r s))))
      ((reducedComplementarySchur A B r s T).comp
        (B.comp (extendComplementaryCoords (complementaryRetainedIndices r s))))
      ((reducedComplementarySchur A B r s T).comp C)

private noncomputable def coordinateBlock (i : ι) (x : Bool) : P →L[ℝ] V := by
  classical
  let L := if x then fst ℝ V (V × Z) else (fst ℝ V Z).comp (snd ℝ V (V × Z))
  exact (toSpanSingleton ℝ (PiLp.single 2 i (1 : ℝ))).comp ((EuclideanSpace.proj i).comp L)

private noncomputable def diagonalAugmentation (r s : U) (D : P →L[ℝ] W) : P →L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
    ((∑ i, ((-r i) • coordinateBlock (Z := Z) i true +
      (-s i) • coordinateBlock (Z := Z) i false)).prod D)

private theorem diagonalAugmentation_apply (r s : U) (D : P →L[ℝ] W) (d : P) :
    diagonalAugmentation r s D d =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => -r i * d.1 i + -s i * d.2.1 i), D d) := by
  classical
  unfold diagonalAugmentation
  change WithLp.toLp 2 (_, D d) = _
  congr 1
  apply Prod.ext
  · ext j
    simp [coordinateBlock, Pi.single_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_add_distrib, mul_ite, smul_eq_mul]
  · rfl

private theorem continuous_diagonalAugmentation :
    Continuous (fun x : U × U × (P →L[ℝ] W) => diagonalAugmentation x.1 x.2.1 x.2.2) := by
  unfold diagonalAugmentation
  have h₁ (i : ι) : Continuous (fun x : U × U × (P →L[ℝ] W) => -x.1 i) :=
    ((continuous_apply i).comp continuous_fst).neg
  have h₂ (i : ι) : Continuous (fun x : U × U × (P →L[ℝ] W) => -x.2.1 i) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).neg
  have hsum : Continuous (fun x : U × U × (P →L[ℝ] W) =>
      ∑ i, ((-x.1 i) • coordinateBlock (Z := Z) i true +
        (-x.2.1 i) • coordinateBlock (Z := Z) i false)) :=
    continuous_finsetSum _ (fun i _ => ((h₁ i).smul continuous_const).add
      ((h₂ i).smul continuous_const))
  have hD : Continuous (fun x : U × U × (P →L[ℝ] W) => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hp (A : P →L[ℝ] V) (B : P →L[ℝ] W) :
      A.prod B = (inl ℝ V W).comp A + (inr ℝ V W).comp B := by
    ext d <;> simp
  simp only [hp]
  exact ((hsum.const_clm_comp _).add (hD.const_clm_comp _)).const_clm_comp _

private theorem fderiv_eq_diagonalAugmentation {H : P → W} {p : P} {μ : ℝ}
    (hμ : 0 < μ) (hH : DifferentiableAt ℝ H p) :
    fderiv ℝ (smoothedMixedResidual H μ) p =
      diagonalAugmentation (smoothedDiagonalWeights μ p).1 (smoothedDiagonalWeights μ p).2
        (fderiv ℝ H p) := by
  rw [(hasFDerivAt_smoothedMixedResidual hμ hH.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  intro d
  rw [diagonalAugmentation_apply]
  change WithLp.toLp 2 (smoothedMixedDerivative μ p d, fderiv ℝ H p d) = _
  congr 1
  apply Prod.ext
  · ext i
    rw [smoothedMixedDerivative_apply]
    change _ = -(1 - p.1 i / _) * d.1 i + -(1 - p.2.1 i / _) * d.2.1 i
    ring
  · rfl

private theorem isomorphism_of_reducedSchur [FiniteDimensional ℝ Z] (D : P →L[ℝ] W)
    (r s : U) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hpos : ∀ i, 0 < r i + s i)
    (hS : HasMixedPZeroReducedSchur D r s) :
    ∃ A : P ≃L[ℝ] Y, diagonalAugmentation r s D = A.toContinuousLinearMap := by
  obtain ⟨T, hT, hP⟩ := hS
  have hSchur := lemma_11_7_4 _ _ _ r s hr hs hpos T hT hP
  let J := diagonalAugmentation r s D
  have hinj : Function.Injective J := by
    change Function.Injective J.toLinearMap
    rw [← LinearMap.ker_eq_bot (f := J.toLinearMap), LinearMap.ker_eq_bot']
    intro d hd
    have hrow (i : ι) : r i * d.1 i + s i * d.2.1 i = 0 := by
      have he := congrArg (fun u : Y => u.fst i) hd
      change (diagonalAugmentation r s D d).fst i = 0 at he
      rw [diagonalAugmentation_apply] at he
      change -r i * d.1 i + -s i * d.2.1 i = 0 at he
      linear_combination -he
    have hD : D d = 0 := by
      have h := congrArg (fun u : Y => u.snd) hd
      change (diagonalAugmentation r s D d).snd = 0 at h
      rwa [diagonalAugmentation_apply] at h
    have he : (WithLp.ofLp d.1, WithLp.ofLp d.2.1, d.2.2) = (0, 0, 0) := by
      apply hSchur
      apply Prod.ext
      · funext i
        simpa only [mixedAugmentation, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
          add_zero] using hrow i
      · have hf : D (d.1, 0) + D (0, d.2.1, 0) + D (0, 0, d.2.2) = 0 := by
          rw [← map_add, ← map_add]
          simpa only [Prod.mk_add_mk, add_zero, zero_add] using hD
        change mixedOutputEquiv (D (d.1, 0)) + mixedOutputEquiv (D (0, d.2.1, 0)) +
          mixedOutputEquiv (D (0, 0, d.2.2)) = mixedOutputEquiv (D (0, 0)) +
          mixedOutputEquiv (D (0, 0, 0)) + mixedOutputEquiv (D (0, 0, 0))
        change _ = mixedOutputEquiv (D (0 : P)) + mixedOutputEquiv (D (0 : P)) +
          mixedOutputEquiv (D (0 : P))
        rw [← map_add, ← map_add, hf]
        simp only [map_zero, add_zero]
    exact Prod.ext ((WithLp.equiv 2 U).injective (congrArg Prod.fst he))
      (Prod.ext ((WithLp.equiv 2 U).injective (congrArg (fun q : U × U × Z => q.2.1) he))
        (congrArg (fun q : U × U × Z => q.2.2) he))
  let e : P ≃ₗ[ℝ] Y := ((LinearEquiv.refl ℝ V).prodCongr
    (WithLp.linearEquiv 2 ℝ (V × Z)).symm).trans (WithLp.linearEquiv 2 ℝ (V × W)).symm
  let A := ((LinearEquiv.ofInjectiveEndo (e.symm.toLinearMap.comp J.toLinearMap)
    (e.symm.injective.comp hinj)).trans e).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  apply ContinuousLinearMap.ext
  intro d
  change J d = e (e.symm (J d))
  exact (e.apply_symm_apply _).symm

omit [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] in
private theorem smoothedDiagonalWeights_mem {μ : ℝ} (hμ : 0 < μ) (p : P) :
    smoothedDiagonalWeights μ p ∈
      (pi univ (fun _ : ι => Icc (0 : ℝ) 2)) ×ˢ (pi univ (fun _ : ι => Icc (0 : ℝ) 2)) := by
  apply And.intro <;> apply Set.mem_pi.mpr <;> intro i _
  all_goals
    have ha := lemma_11_7_1_e hμ (p.1 i) (p.2.1 i)
    dsimp only at ha
    rw [smoothedFischerBurmeister_deriv_first hμ] at ha
    have hsym : (fun b => smoothedFischerBurmeister μ (p.1 i) b) =
        (fun b => smoothedFischerBurmeister μ b (p.1 i)) := by
      funext b
      unfold smoothedFischerBurmeister
      rw [add_comm (p.1 i ^ 2) (b ^ 2)]
      ring
    rw [hsym, smoothedFischerBurmeister_deriv_first hμ, add_comm (p.2.1 i ^ 2) (p.1 i ^ 2)] at ha
    have h₁ := ha.1.1
    have h₂ := ha.1.2
    have h₃ := ha.2.1.1
    have h₄ := ha.2.1.2
    unfold smoothedDiagonalWeights
    constructor <;> dsimp only <;> linarith only [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 1800000 in
-- A cluster subsequence of the diagonal pairs has a regular limiting augmentation.
/-- Theorem 11.7.6(a) of [facchinei2003finite]. The complementary
principal and mixed P₀ tests at every limiting diagonal pair force
an accumulation point of an infinite run to solve the implicit
complementarity problem. Ambient continuous differentiability at
that point covers the unrestricted Newton trial segments. -/
theorem theorem_11_7_6_a [FiniteDimensional ℝ Z] {s : HomotopyParameters} {H : P → W}
    {p : ℕ → P} {μ τ : ℕ → ℝ} (hAlg : algorithm_11_7_2 s H p μ τ none)
    {q : P} (hH : ContDiffAt ℝ 1 H q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hp : Tendsto (p ∘ φ) atTop (𝓝 q))
    (hS : ∀ r w : U, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun k => smoothedDiagonalWeights (μ (φ (ψ k))) (p (φ (ψ k))))
        atTop (𝓝 (r, w)) → HasMixedPZeroReducedSchur (fderiv ℝ H q) r w) :
    q ∈ domain ι Z ∧ (∀ i, q.1 i * q.2.1 i = 0) ∧ H q = 0 := by
  have hAlg' := hAlg
  obtain ⟨hinit, hμ₀, hstep⟩ := hAlg'
  have hcap (k : ℕ) : μ k ∈ Ioc (0 : ℝ) s.μ₀ ∧
      ‖smoothedMixedResidual H (μ k) (p k)‖ ^ 2 ≤ ‖H (p 0)‖ ^ 2 + s.η * μ k := by
    induction k with
    | zero =>
      rw [hμ₀]
      refine ⟨⟨s.μ₀_pos, le_rfl⟩, ?_⟩
      unfold homotopyInitialData at hinit
      rw [smoothedMixedResidual, WithLp.prod_norm_sq_eq_of_L2]
      change ‖smoothedComplementarityResidual s.μ₀ (p 0)‖ ^ 2 + ‖H (p 0)‖ ^ 2 ≤ _
      linarith only [hinit]
    | succ k ih =>
      have he := homotopyStep_residual ih.1.1 (hstep k)
      exact ⟨⟨he.2.2.1.1, he.2.2.1.2.le.trans ih.1.2⟩, he.2.2.2⟩
  let K := pi univ (fun _ : ι => Icc (0 : ℝ) 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨⟨r, w⟩, _, ψ, hψ, hdiag⟩ := (hK.prod hK).tendsto_subseq
    (fun k => smoothedDiagonalWeights_mem (hcap (φ k)).1.1 (p (φ k)))
  let ξ := φ ∘ ψ
  have hξ : StrictMono ξ := hφ.comp hψ
  have hpt : Tendsto (p ∘ ξ) atTop (𝓝 q) := hp.comp hψ.tendsto_atTop
  have hw (i : ι) : 0 ≤ r i ∧ 0 ≤ w i ∧ 0 < r i + w i := by
    have hr := ((continuous_apply i).tendsto r).comp hdiag.fst_nhds
    have hw := ((continuous_apply i).tendsto w).comp hdiag.snd_nhds
    have hn := homotopy_diagonal_limit_sign
      (a := fun k => (p (ξ k)).1 i) (b := fun k => (p (ξ k)).2.1 i)
      (μ := μ ∘ ξ) (fun k => (hcap (ξ k)).1.1)
      (by simpa only [smoothedDiagonalWeights, ξ, Function.comp_apply, neg_sub] using hr.neg)
      (by simpa only [smoothedDiagonalWeights, ξ, Function.comp_apply, neg_sub] using hw.neg)
    simpa only [neg_neg] using hn
  obtain ⟨A, hA⟩ := isomorphism_of_reducedSchur (fderiv ℝ H q) r w
    (fun i => (hw i).1) (fun i => (hw i).2.1) (fun i => (hw i).2.2) (hS r w ψ hψ hdiag)
  have hD := (hH.continuousAt_fderiv one_ne_zero).tendsto.comp hpt
  have hJ : Tendsto (fun k =>
      fderiv ℝ (smoothedMixedResidual H (μ (ξ k))) (p (ξ k))) atTop
      (𝓝 A.toContinuousLinearMap) := by
    have hW := hdiag.fst_nhds.prodMk_nhds (hdiag.snd_nhds.prodMk_nhds hD)
    have hL := ((continuous_diagonalAugmentation (ι := ι) (Z := Z)).tendsto
      (r, w, fderiv ℝ H q)).comp hW
    rw [hA] at hL
    apply hL.congr'
    have he : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ H p :=
      (hH.eventually (by norm_num)).mono (fun _ hx => hx.differentiableAt_one)
    filter_upwards [hpt.eventually he] with k hk
    exact (fderiv_eq_diagonalAugmentation (hcap (ξ k)).1.1 hk).symm
  apply theorem_11_7_6_a_of_boundedNewtonDirections hAlg hH hξ hpt
  let R := ‖A.symm.toContinuousLinearMap‖ + 1
  let B := ‖H (p 0)‖ ^ 2 + s.η * s.μ₀ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hB : 0 < B := by
    have hη := s.η_pos
    have hμ := s.μ₀_pos
    dsimp only [B]
    positivity
  refine ⟨2 * R * B, mul_pos (mul_pos two_pos hR) hB, ?_⟩
  have ht : 0 < 1 / (2 * R) := div_pos one_pos (mul_pos two_pos hR)
  have hn : Tendsto (fun k => ‖fderiv ℝ (smoothedMixedResidual H (μ (ξ k))) (p (ξ k)) -
      A.toContinuousLinearMap‖) atTop (𝓝 0) := by
    have hcon : Continuous (fun L : P →L[ℝ] Y => ‖L‖) := @continuous_norm (P →L[ℝ] Y) _
    have h := (hcon.tendsto (A.toContinuousLinearMap - A.toContinuousLinearMap)).comp
      (hJ.sub (tendsto_const_nhds (x := A.toContinuousLinearMap)))
    simpa only [Function.comp_def, sub_self, ContinuousLinearMap.opNorm_zero] using h
  filter_upwards [hn.eventually (gt_mem_nhds ht)] with k hk d hd
  let L := fderiv ℝ (smoothedMixedResidual H (μ (ξ k))) (p (ξ k))
  change ‖L - A.toContinuousLinearMap‖ < 1 / (2 * R) at hk
  have hLd : L d = -smoothedMixedResidual H (μ (ξ k)) (p (ξ k)) :=
    eq_neg_of_add_eq_zero_right hd
  have hres : ‖L d‖ ≤ B := by
    rw [hLd, norm_neg]
    have he := (hcap (ξ k)).2
    have hu := mul_le_mul_of_nonneg_left (hcap (ξ k)).1.2 s.η_pos.le
    dsimp only [B]
    nlinarith only [he, hu, norm_nonneg (smoothedMixedResidual H (μ (ξ k)) (p (ξ k))),
      sq_nonneg (‖smoothedMixedResidual H (μ (ξ k)) (p (ξ k))‖ - 1)]
  have hAinv : ‖d‖ ≤ R * ‖A d‖ := by
    have h := A.symm.toContinuousLinearMap.le_opNorm (A d)
    change ‖A.symm (A d)‖ ≤ _ at h
    rw [A.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hAd : ‖A d‖ ≤ ‖L d‖ + ‖(L - A.toContinuousLinearMap) d‖ := by
    have h := norm_sub_le (L d) ((L - A.toContinuousLinearMap) d)
    simpa only [sub_apply, sub_sub_cancel, ContinuousLinearEquiv.coe_coe] using h
  have he : ‖(L - A.toContinuousLinearMap) d‖ ≤ (1 / (2 * R)) * ‖d‖ :=
    ((L - A.toContinuousLinearMap).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  have htot := hAinv.trans (mul_le_mul_of_nonneg_left
    (hAd.trans (add_le_add hres he)) hR.le)
  have hR' : R * (B + (1 / (2 * R)) * ‖d‖) = R * B + ‖d‖ / 2 := by
    field_simp [hR.ne']
  rw [hR'] at htot
  linarith only [htot]

end FacchineiPang.Chapter11
