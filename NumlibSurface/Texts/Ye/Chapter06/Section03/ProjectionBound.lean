/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.Projections

/-!
# Ye, Section 6.3.1: Quantitative exact termination for the positive-scale branch

This module proves Lemma 6.19 of [ye1997interior]. Let $(x^*, \tau^*, y^*, s^*)$ be a strictly
self-complementary solution of (HSDP) with $\tau^* > 0$ and minimal positive magnitude $\xi_h^*$,
and let $T$ be a generalized inverse of the optimal primal block $A_P$. If the current iterate is in
the central neighborhood with parameter $\eta$ and
$$\theta^k \le \frac{(1-\eta)(\xi_h^*)^2}{(n+1)^2\,(1 + \sqrt n\,\|T A_Z\|)}, \qquad (6.20)$$
then both projections (PP1) and (DP1) are attained and strictly positive on their supports, and they
give exact optimal solutions of the original LP.

## Main definitions

* Equation (6.20), `Ye.homogeneousProjectionTolerance`: the sufficient gap cutoff.

## Main results

* Equations (6.23) and (6.26), `Ye.homogeneousTermination_projection_bound`: the bounds on the
  projected displacements.
* Lemma 6.19, `Ye.lemma_6_19`: exact termination below the cutoff.

## Deviations from the source

* **Equations (6.23), (6.26) and Lemma 6.19** (generalization). The source uses
  $\hat A_B^{-1}\hat A_Z$ for a square basis of the optimal block; any generalized inverse $T$ of
  $A_P$ may be used. See `Ye.lemma_6_19`.
-/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private abbrev euclid {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

omit [DecidableEq n] in
private theorem block_norm_le (I : Finset n) {v : I → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hv : ∀ j, |v j| ≤ D) :
    ‖euclid v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * D := by
  have hcard : Fintype.card I ≤ Fintype.card n :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpi : ‖v‖ ≤ D := (pi_norm_le_iff_of_nonneg hD).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hv j
  have hnorm := PiLp.norm_toLp_two_le_sqrt_card_mul_norm_toLp_top v
  rw [PiLp.norm_toLp] at hnorm
  exact hnorm.trans (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hcard)) hpi
    (norm_nonneg _) (Real.sqrt_nonneg _))

private theorem norm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    ‖euclid (A *ᵥ v)‖ ≤ ‖A‖ * ‖euclid v‖ := by
  classical
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp] using
    Matrix.norm_toEuclideanLin_apply_le A (euclid v)

private theorem inverse_on_range {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (T : Matrix κ ι ℝ) (hT : B * T * B = B) {d : ι → ℝ}
    (hd : ∃ v, B *ᵥ v = d) : B *ᵥ (T *ᵥ d) = d := by
  obtain ⟨v, rfl⟩ := hd
  rw [mulVec_mulVec, mulVec_mulVec, hT]

omit [Fintype n] [DecidableEq n] in
private theorem norm_one_sub_of_sum_le (I : Finset n) {w : I → ℝ} {M : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hcard : (Fintype.card I : ℝ) ≤ M - 1)
    (hM : 1 ≤ M) (hsum : (∑ j, w j) ≤ M - 1) :
    ‖euclid ((1 : I → ℝ) - w)‖ ≤ M := by
  let S := ∑ j, w j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hw j
  have h_each (j : I) : w j ≤ S :=
    Finset.single_le_sum (f := w) (fun k _ ↦ hw k) (Finset.mem_univ j)
  have hsq : (∑ j, w j ^ 2) ≤ S ^ 2 := by
    calc
      (∑ j, w j ^ 2) ≤ ∑ j, w j * S :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (h_each j) (hw j)
      _ = S ^ 2 := by rw [← Finset.sum_mul, sq]
  have he : ‖euclid ((1 : I → ℝ) - w)‖ ^ 2 ≤ (Fintype.card I : ℝ) + S ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs, sq_abs]
    calc
      (∑ j, (1 - w j) ^ 2) ≤ ∑ j, (1 + w j ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith only [hw j]
      _ ≤ _ := by simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] using add_le_add_right hsq (Fintype.card I : ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hM)).mp
  have hS' : S ≤ M - 1 := hsum
  exact he.trans (by
    have hSq := pow_le_pow_left₀ hS hS' 2
    nlinarith only [hcard, hSq, hM])

/-- The projected displacements are bounded by the norms of the explicit
competitors from equations (6.21) and (6.24). Here the original feasible
reference blocks are already divided by the optimal homogenizing coordinate. -/
private theorem projection_bound_of_competitors {P : LinearProgram m n}
    {a : HomogeneousSelfDualPoint m n} (I : Finset n)
    (hA : P.A *ᵥ a.x = (a.tau - a.theta) • P.b + a.theta • (P.A *ᵥ 1))
    (hAt : P.Aᵀ *ᵥ a.y + a.s = (a.tau - a.theta) • P.c + a.theta • (1 : n → ℝ))
    (xR : I → ℝ) (yR : m → ℝ) (sR : ↥(Iᶜ) → ℝ)
    (hxR : lpColumnBlock P.A I *ᵥ xR = P.b)
    (hyR : (lpColumnBlock P.A I)ᵀ *ᵥ yR = (fun j : I ↦ P.c j))
    (hsR : (lpColumnBlock P.A Iᶜ)ᵀ *ᵥ yR + sR = (fun j : ↥(Iᶜ) ↦ P.c j))
    (T : Matrix I m ℝ) (hT : lpColumnBlock P.A I * T * lpColumnBlock P.A I =
      lpColumnBlock P.A I)
    {M D : ℝ} (hθ : 0 ≤ a.theta) (hD : 0 ≤ D)
    (hDM : a.theta * M ≤ D)
    (hxM : ‖euclid (xR - 1)‖ ≤ M) (hsM : ‖euclid (sR - 1)‖ ≤ M)
    (hxopp : ∀ j : ↥(Iᶜ), |a.x j - a.theta| ≤ D)
    (hsopp : ∀ j : I, |a.s j - a.theta| ≤ D) :
    ∀ p : HomogeneousTerminationProjection (m := m) I,
    IsHomogeneousTerminationProjection P a I a.tau p →
    let L := 1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
    ‖euclid (p.primalBlock - (fun j : I ↦ a.x j))‖ ≤ L * D ∧
    ‖euclid ((fun j : ↥(Iᶜ) ↦ p.slack P a.tau j) - (fun j : ↥(Iᶜ) ↦ a.s j))‖ ≤ L * D := by
  classical
  intro p hp L
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let aP : I → ℝ := fun j ↦ a.x j
  let aZ : ↥(Iᶜ) → ℝ := fun j ↦ a.x j
  let sP : I → ℝ := fun j ↦ a.s j
  let sZ : ↥(Iᶜ) → ℝ := fun j ↦ a.s j
  let cP : I → ℝ := fun j ↦ P.c j
  let cZ : ↥(Iᶜ) → ℝ := fun j ↦ P.c j
  let dZ := aZ - a.theta • (1 : ↥(Iᶜ) → ℝ)
  let eP := sP - a.theta • (1 : I → ℝ)
  change B *ᵥ xR = P.b at hxR
  change Bᵀ *ᵥ yR = cP at hyR
  change Cᵀ *ᵥ yR + sR = cZ at hsR
  have hB : B *ᵥ aP + C *ᵥ aZ =
      (a.tau - a.theta) • P.b + a.theta • (B *ᵥ 1 + C *ᵥ 1) := by
    calc
      _ = P.A *ᵥ a.x := lpColumnBlock_mulVec_add_compl P.A I a.x
      _ = _ := by
        rw [hA]
        congr 2
        exact (lpColumnBlock_mulVec_add_compl P.A I (1 : n → ℝ)).symm
  have hBt : Bᵀ *ᵥ a.y + sP =
      (a.tau - a.theta) • cP + a.theta • 1 := by
    funext j
    rw [Pi.add_apply, lpColumnBlock_transpose_mulVec]
    change (P.Aᵀ *ᵥ a.y) j + a.s j = (a.tau - a.theta) * P.c j + a.theta * 1
    exact congrFun hAt (j : n)
  have hCt : Cᵀ *ᵥ a.y + sZ =
      (a.tau - a.theta) • cZ + a.theta • 1 := by
    funext j
    rw [Pi.add_apply, lpColumnBlock_transpose_mulVec]
    change (P.Aᵀ *ᵥ a.y) j + a.s j = (a.tau - a.theta) * P.c j + a.theta * 1
    exact congrFun hAt (j : n)
  have hcd : C *ᵥ dZ = B *ᵥ ((a.tau - a.theta) • xR + a.theta • 1 - aP) := by
    unfold dZ
    simp only [mulVec_add, mulVec_sub, mulVec_smul, hxR]
    rw [smul_add] at hB
    calc
      _ = (B *ᵥ aP + C *ᵥ aZ) - B *ᵥ aP - a.theta • (C *ᵥ 1) := by abel
      _ = _ := by rw [hB]; abel
  have hbe : eP = Bᵀ *ᵥ ((a.tau - a.theta) • yR - a.y) := by
    unfold eP
    rw [mulVec_sub, mulVec_smul, hyR]
    calc
      _ = (Bᵀ *ᵥ a.y + sP) - Bᵀ *ᵥ a.y - a.theta • 1 := by abel
      _ = _ := by rw [hBt]; abel
  have hTC : B *ᵥ ((T * C) *ᵥ dZ) = C *ᵥ dZ := by
    rw [← mulVec_mulVec]
    exact inverse_on_range B T hT ⟨_, hcd.symm⟩
  have hTt : Bᵀ * Tᵀ * Bᵀ = Bᵀ := by
    have he := congrArg Matrix.transpose hT
    simpa only [transpose_mul, Matrix.mul_assoc] using he
  have hTe : Bᵀ *ᵥ (Tᵀ *ᵥ eP) = eP :=
    inverse_on_range Bᵀ Tᵀ hTt ⟨_, hbe.symm⟩
  let dx := (T * C) *ᵥ dZ + a.theta • (xR - 1)
  let yc := a.y + Tᵀ *ᵥ eP + a.theta • yR
  have hxc : B *ᵥ (aP + dx) = a.tau • P.b := by
    unfold dx
    simp only [mulVec_add, mulVec_sub, mulVec_smul, hTC, hxR]
    change B *ᵥ aP + (C *ᵥ dZ + a.theta • (P.b - B *ᵥ 1)) = _
    unfold dZ
    rw [mulVec_sub, mulVec_smul, smul_sub]
    rw [smul_add, sub_smul] at hB
    calc
      _ = (B *ᵥ aP + C *ᵥ aZ) - a.theta • (C *ᵥ 1) +
          (a.theta • P.b - a.theta • (B *ᵥ 1)) := by abel
      _ = _ := by rw [hB]; abel
  have hyc : Bᵀ *ᵥ yc = a.tau • cP := by
    unfold yc
    simp only [mulVec_add, mulVec_smul, hTe, hyR]
    unfold eP
    rw [sub_smul] at hBt
    calc
      _ = (Bᵀ *ᵥ a.y + sP) - a.theta • 1 + a.theta • cP := by abel
      _ = _ := by rw [hBt]; abel
  have hsc : a.tau • cZ - Cᵀ *ᵥ yc - sZ =
      a.theta • (sR - 1) - (T * C)ᵀ *ᵥ eP := by
    unfold yc
    simp only [mulVec_add, mulVec_smul, transpose_mul, ← mulVec_mulVec]
    have hyRZ : Cᵀ *ᵥ yR = cZ - sR := eq_sub_of_add_eq hsR
    rw [hyRZ, smul_sub, smul_sub]
    rw [sub_smul] at hCt
    calc
      _ = a.tau • cZ - (Cᵀ *ᵥ a.y + sZ) - Cᵀ *ᵥ (Tᵀ *ᵥ eP) -
        (a.theta • cZ - a.theta • sR) := by abel
      _ = _ := by rw [hCt]; abel
  have hdZ : ‖euclid dZ‖ ≤ Real.sqrt (Fintype.card n : ℝ) * D :=
    block_norm_le Iᶜ hD fun j ↦ by simpa only [dZ, aZ, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] using hxopp j
  have heP : ‖euclid eP‖ ≤ Real.sqrt (Fintype.card n : ℝ) * D :=
    block_norm_le I hD fun j ↦ by simpa only [eP, sP, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] using hsopp j
  have hnormt : ‖(T * C)ᵀ‖ = ‖T * C‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hdx : ‖euclid dx‖ ≤ L * D := by
    change ‖WithLp.toLp 2 ((T * C) *ᵥ dZ + a.theta • (xR - 1))‖ ≤ _
    rw [WithLp.toLp_add, WithLp.toLp_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hθ]
    calc
      _ ≤ ‖T * C‖ * (Real.sqrt (Fintype.card n : ℝ) * D) + D := by
        exact add_le_add ((norm_mulVec_le (T * C) dZ).trans
          (mul_le_mul_of_nonneg_left hdZ (norm_nonneg _)))
          ((mul_le_mul_of_nonneg_left hxM hθ).trans hDM)
      _ = L * D := by dsimp only [L, C]; ring
  have hds : ‖euclid (a.tau • cZ - Cᵀ *ᵥ yc - sZ)‖ ≤ L * D := by
    unfold euclid
    rw [hsc, WithLp.toLp_sub, WithLp.toLp_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hθ]
    calc
      _ ≤ D + ‖T * C‖ * (Real.sqrt (Fintype.card n : ℝ) * D) := by
        refine add_le_add ((mul_le_mul_of_nonneg_left hsM hθ).trans hDM) ?_
        apply (norm_mulVec_le (T * C)ᵀ eP).trans
        rw [hnormt]
        exact mul_le_mul_of_nonneg_left heP (norm_nonneg _)
      _ = L * D := by dsimp only [L, C]; ring
  have hsub : aP + dx - aP = dx := by abel
  refine ⟨?_, (hp.slack_norm_le hyc).trans hds⟩
  have he := hp.primal_norm_le hxc
  change ‖euclid (p.primalBlock - aP)‖ ≤ ‖euclid (aP + dx - aP)‖ at he
  rw [hsub] at he
  exact he.trans hdx


omit [DecidableEq n] in
private theorem normalized_block_offset_bound {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z)
    (htau : 0 < z.tau) (I : Finset n) {v : n → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hsum : (∑ j, v j) + z.tau ≤ (Fintype.card n : ℝ) + 1) :
    ‖euclid ((fun j : I ↦ (z.tau⁻¹ • v) j) - 1)‖ ≤
      ((Fintype.card n : ℝ) + 1) / homogeneousTerminationSize z := by
  classical
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let M := N / ξ
  let w : I → ℝ := fun j ↦ (z.tau⁻¹ • v) j
  obtain ⟨hξ, hξ₁, hξ_le⟩ := hz.size_bounds
  have hξτ : ξ ≤ z.tau := by
    have hk : z.kappa = 0 := (mul_eq_zero.mp (hz.augmented_properties.2 (.inr ()))).resolve_left
      htau.ne'
    simpa only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack, Sum.elim_inr,
      hk, add_zero] using hξ_le (.inr ())
  have hN : 0 ≤ N := by positivity
  have hNM : N ≤ M := (le_div_iff₀ hξ).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hξ₁ hN)
  have hM : 1 ≤ M := le_trans (by
      dsimp only [N]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]) hNM
  have hcard : (Fintype.card I : ℝ) ≤ M - 1 := by
    have hcard : Fintype.card I ≤ Fintype.card n :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have he : (Fintype.card I : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
    dsimp only [N] at hNM
    linarith only [he, hNM]
  have hw (j : I) : 0 ≤ w j := mul_nonneg (inv_nonneg.mpr htau.le) (hv j)
  have hsum' : (∑ j, w j) ≤ M - 1 := by
    have hτM : N / z.tau ≤ M :=
      div_le_div_of_nonneg_left hN hξ hξτ
    have hblock : (∑ j : I, v j) ≤ ∑ j, v j := by
      rw [Finset.sum_coe_sort]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ hv j
    calc
      (∑ j, w j) = (∑ j : I, v j) / z.tau := by
        simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
      _ ≤ (N - z.tau) / z.tau :=
        div_le_div_of_nonneg_right (hblock.trans (by linarith only [hsum])) htau.le
      _ ≤ M - 1 := by rwa [sub_div, div_self htau.ne', sub_le_sub_iff_right]
  have he : w - 1 = -(1 - w) := by abel
  change ‖WithLp.toLp 2 (w - 1)‖ ≤ M
  rw [he, WithLp.toLp_neg, norm_neg]
  exact norm_one_sub_of_sum_le I hw hcard hM hsum'

private theorem reference_blocks {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z)
    (htau : 0 < z.tau) (I : Finset n) (hI : (↑I : Set n) = {j | 0 < z.x j}) :
    let xR := z.tau⁻¹ • z.x
    let yR := z.tau⁻¹ • z.y
    let sR := z.tau⁻¹ • z.s
    lpColumnBlock P.A I *ᵥ (fun j : I ↦ xR j) = P.b ∧
      (lpColumnBlock P.A I)ᵀ *ᵥ yR = (fun j : I ↦ P.c j) ∧
      (lpColumnBlock P.A Iᶜ)ᵀ *ᵥ yR + (fun j : ↥(Iᶜ) ↦ sR j) =
        (fun j : ↥(Iᶜ) ↦ P.c j) := by
  intro xR yR sR
  have hx_ref : xR ∈ P.primalFeasible := (homogeneousSelfDual_recover hz.1 hz.2.1 htau).1.1
  have hy_ref : (yR, sR) ∈ P.dualFeasible := (homogeneousSelfDual_recover hz.1 hz.2.1 htau).2.1
  have hpos (i : n) : i ∈ I ↔ 0 < z.x i := Set.ext_iff.mp hI i
  have hzP (j : I) : z.s j = 0 :=
    (mul_eq_zero.mp (hz.augmented_properties.2 (.inl j.val))).resolve_left
      ((hpos j).mp j.2).ne'
  have hzZ (j : ↥(Iᶜ)) : z.x j = 0 :=
    le_antisymm (le_of_not_gt ((hpos j).not.mp (Finset.mem_compl.mp j.2))) (hz.1.2.1 j)
  have hB : lpColumnBlock P.A I *ᵥ (fun j : I ↦ xR j) = P.b := by
    have he := lpColumnBlock_mulVec_add_compl P.A I xR
    have hzero : (fun j : ↥(Iᶜ) ↦ xR j) = 0 := by
      funext j
      simp only [xR, Pi.smul_apply, hzZ j, smul_zero, Pi.zero_apply]
    rwa [hzero, mulVec_zero, add_zero, hx_ref.1] at he
  have hBt : (lpColumnBlock P.A I)ᵀ *ᵥ yR = (fun j : I ↦ P.c j) := by
    rw [lpColumnBlock_transpose_mulVec]
    funext j
    have he := congrFun hy_ref.1 (j : n)
    simpa only [Pi.add_apply, sR, Pi.smul_apply, hzP j, smul_zero, add_zero] using he
  have hCt : (lpColumnBlock P.A Iᶜ)ᵀ *ᵥ yR + (fun j : ↥(Iᶜ) ↦ sR j) =
      (fun j : ↥(Iᶜ) ↦ P.c j) := by
    rw [lpColumnBlock_transpose_mulVec]
    exact funext fun j ↦ congrFun hy_ref.1 (j : n)
  exact ⟨hB, hBt, hCt⟩

variable [Nonempty n]

/-- **Equations (6.23) and (6.26)** of [ye1997interior]. Under the hypotheses of Lemma 6.19 with a
generalized inverse $T$ of the optimal primal block, the displacements of the two projections are
bounded by the norms of explicit correction vectors built from $T$.

**Generalization.** The source uses the inverse of a square basis of the optimal block. A
generalized inverse suffices; for a rectangular full-rank block, the inverse of a maximal square
minor gives the source's factor. -/
theorem homogeneousTermination_projection_bound {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z) (htau : 0 < z.tau)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < z.x j})
    (T : Matrix I m ℝ) (hT : lpColumnBlock P.A I * T * lpColumnBlock P.A I =
      lpColumnBlock P.A I)
    (p : HomogeneousTerminationProjection (m := m) I)
    (hp : IsHomogeneousTerminationProjection P a I a.tau p) :
    let D := ((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z
    let L := 1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
    ‖euclid (p.primalBlock - (fun j : I ↦ a.x j))‖ ≤ L * D ∧
    ‖euclid ((fun j : ↥(Iᶜ) ↦ p.slack P a.tau j) - (fun j : ↥(Iᶜ) ↦ a.s j))‖ ≤ L * D := by
  classical
  intro D L
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let yR := z.tau⁻¹ • z.y
  obtain ⟨hB, hBt, hCt⟩ := reference_blocks hz htau I hI
  have hpos (i : n) : i ∈ I ↔ 0 < z.x i := Set.ext_iff.mp hI i
  have hzZ (j : ↥(Iᶜ)) : z.x j = 0 :=
    le_antisymm (le_of_not_gt ((hpos j).not.mp (Finset.mem_compl.mp j.2))) (hz.1.2.1 j)
  have hsum := hz.augmented_properties.1
  simp only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Finset.sum_add_distrib] at hsum
  have hxsum : (∑ j, z.x j) + z.tau ≤ N := by
    have hs₀ : 0 ≤ ∑ j, z.s j := Finset.sum_nonneg (fun j _ ↦ hz.1.2.2.2.1 j)
    linarith only [hsum, hs₀, hz.1.2.2.2.2]
  have hssum : (∑ j, z.s j) + z.tau ≤ N := by
    have hx₀ : 0 ≤ ∑ j, z.x j := Finset.sum_nonneg (fun j _ ↦ hz.1.2.1 j)
    linarith only [hsum, hx₀, hz.1.2.2.2.2]
  have hxM := normalized_block_offset_bound hz htau I (fun j ↦ hz.1.2.1 j) hxsum
  have hsM := normalized_block_offset_bound hz htau Iᶜ (fun j ↦ hz.1.2.2.2.1 j) hssum
  have hθ := (homogeneousTermination_augmented_product_bounds hη ha).1
  obtain ⟨hξ, hξ₁, _⟩ := hz.size_bounds
  have hDθ : a.theta ≤ D := by
    apply (le_div_iff₀ hξ).mpr
    have hξN : ξ ≤ N := hξ₁.trans (by
      dsimp only [N]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card n)])
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hξN hθ.le
  have hopen {r : ℝ} (hr : 0 ≤ r) (hrD : r ≤ D) : |r - a.theta| ≤ D :=
    abs_le.mpr ⟨by linarith only [hDθ, hr], by linarith only [hrD, hθ]⟩
  have hxopp (j : ↥(Iᶜ)) : |a.x j - a.theta| ≤ D := by
    have hzs : 0 < z.s j := by
      have he : 0 < z.x j + z.s j := hz.2.2 (.inl j.val)
      simpa only [hzZ j, zero_add] using he
    apply hopen (ha.1.2.1 j).le
    exact ((homogeneousTermination_coordinate_bounds hη hη₁ ha hz (.inl j.val)).2 hzs).1.le
  have hsopp (j : I) : |a.s j - a.theta| ≤ D := by
    apply hopen (ha.1.2.2.2.1 j).le
    exact ((homogeneousTermination_coordinate_bounds hη hη₁ ha hz (.inl j.val)).1
      ((hpos j).mp j.2)).1.le
  have hA := ha.1.1.1
  have hAt := ha.1.1.2.1
  rw [homogeneousSelfDualOffsets_unitStart] at hA hAt
  change P.A *ᵥ a.x - a.tau • P.b + a.theta • (P.b - P.A *ᵥ 1) = 0 at hA
  change -(P.Aᵀ *ᵥ a.y) + a.tau • P.c - a.theta • (P.c - 1) = a.s at hAt
  have hA' : P.A *ᵥ a.x = (a.tau - a.theta) • P.b + a.theta • (P.A *ᵥ 1) := by
    rw [smul_sub] at hA
    rw [sub_smul]
    calc
      _ = (a.tau • P.b - a.theta • P.b + a.theta • (P.A *ᵥ 1)) +
          (P.A *ᵥ a.x - a.tau • P.b + (a.theta • P.b - a.theta • (P.A *ᵥ 1))) := by abel
      _ = _ := by rw [hA, add_zero]
  have hAt' : P.Aᵀ *ᵥ a.y + a.s = (a.tau - a.theta) • P.c + a.theta • (1 : n → ℝ) := by
    rw [← hAt, sub_smul, smul_sub]
    abel
  exact projection_bound_of_competitors I hA' hAt' _ yR _ hB hBt hCt T hT hθ.le
    (hθ.le.trans hDθ) (by dsimp only [N, D, ξ]; rw [← mul_div_assoc, mul_comm a.theta])
    hxM hsM hxopp hsopp p hp

/-- **Equation (6.20)** of [ye1997interior]. The sufficient cutoff for the
positive-scale projection, with a generalized inverse of the optimal block. -/
noncomputable def homogeneousProjectionTolerance {I : Finset n}
    (P : LinearProgram m n) (z : HomogeneousSelfDualPoint m n) (η : ℝ) (T : Matrix I m ℝ) : ℝ :=
  (1 - η) * homogeneousTerminationSize z ^ 2 /
    (((Fintype.card n : ℝ) + 1) ^ 2 *
      (1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖))

/-- **Lemma 6.19** of [ye1997interior]. Let $0 \le \eta < 1$, let $a$ be an iterate in the central
neighborhood of (HSDP) with parameter $\eta$, and let $z$ be a strictly self-complementary solution
with $\tau^* > 0$. Let $I$ be the support $\{j : x^*_j > 0\}$ and let $T$ satisfy
$A_I T A_I = A_I$. If the gap parameter $\theta$ of $a$ is at most the cutoff (6.20), then the
projection test uses the positive scale $\tau$ and the support $I$, both projections are attained,
the projected primal block and the projected slacks on the complement of $I$ are strictly positive,
and after division by $\tau$ they form optimal solutions of the original primal and dual LP.

**Generalization.** The source writes the cutoff with $\|\hat A_B^{-1}\hat A_Z\|$ for a square basis
$\hat A_B$ of the optimal block. Any generalized inverse $T$ of $A_I$ can be used; a basis gives the
source's factor. -/
theorem lemma_6_19 {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z) (htau : 0 < z.tau)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < z.x j})
    (T : Matrix I m ℝ) (hT : lpColumnBlock P.A I * T * lpColumnBlock P.A I =
      lpColumnBlock P.A I)
    (hθ : a.theta ≤ homogeneousProjectionTolerance P z η T) :
    homogeneousProjectionScale a = a.tau ∧
    (↑(homogeneousProjectionSupport a) : Set n) = {j | 0 < z.x j} ∧
    ∃ p, homogeneousTerminationProjections P a = some p ∧
      (∀ j, 0 < p.primalBlock j) ∧
      (∀ j : ↥((homogeneousProjectionSupport a)ᶜ), 0 < p.slack P a.tau j) ∧
      a.tau⁻¹ • p.primal ∈ P.primalOptimal ∧
      (a.tau⁻¹ • p.multiplier, a.tau⁻¹ • p.slack P a.tau) ∈ P.dualOptimal := by
  classical
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let ζ := homogeneousTerminationThreshold η z
  let L := 1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
  let D := N * a.theta / ξ
  have hN : 0 < N := by positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hξ := hz.size_bounds.1
  have haθ := (homogeneousTermination_augmented_product_bounds hη ha).1
  have hθ' : a.theta * (N ^ 2 * L) ≤ (1 - η) * ξ ^ 2 :=
    (le_div_iff₀ (mul_pos (sq_pos_of_pos hN) hL₀)).mp hθ
  have hsmall : a.theta ≤ (1 - η) * ξ ^ 2 / N ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
    calc
      _ ≤ a.theta * (N ^ 2 * L) := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (sq_nonneg N)) haθ.le
      _ ≤ _ := hθ'
  have hD : L * D ≤ ζ := by
    change L * (N * a.theta / ξ) ≤ (1 - η) * ξ / N
    rw [← mul_div_assoc, div_le_div_iff₀ hξ hN]
    nlinarith only [hθ']
  have hp := (lemma_6_18 hη hη₁ ha hz hsmall).2.2
  have hbranch : a.kappa < a.tau := by
    have he : Sum.inr () ∈ {j | 0 < homogeneousTerminationPrimal z j} := htau
    rw [← hp] at he
    exact he
  have hscale : homogeneousProjectionScale a = a.tau := ite_eq_left hbranch
  have hsupport : homogeneousProjectionSupport a = I := by
    ext j
    have he := Set.ext_iff.mp hp (Sum.inl j)
    change a.s j < a.x j ↔ 0 < z.x j at he
    have he' : j ∈ I ↔ 0 < z.x j := Set.ext_iff.mp hI j
    exact mem_homogeneousProjectionSupport.trans (he.trans he'.symm)
  have hex : ∃ p, IsHomogeneousTerminationProjection P a I a.tau p := by
    obtain ⟨hx, hy, _⟩ := reference_blocks hz htau I hI
    apply exists_homogeneousTerminationProjection
    · refine ⟨a.tau • (fun j : I ↦ (z.tau⁻¹ • z.x) j), ?_⟩
      rw [mulVec_smul, hx]
    · refine ⟨a.tau • (z.tau⁻¹ • z.y), ?_⟩
      rw [mulVec_smul, hy]
  have hnorm := homogeneousTermination_projection_bound hη hη₁ ha hz htau I hI T hT
  have hboth : ∀ p, IsHomogeneousTerminationProjection P a I a.tau p →
      (∀ j : I, 0 < p.primalBlock j) ∧ (∀ j : ↥(Iᶜ), 0 < p.slack P a.tau j) := by
    intro p hproj
    obtain ⟨hx, hs⟩ := hnorm p hproj
    constructor
    · intro j
      have hj := (homogeneousTermination_coordinate_bounds hη hη₁ ha hz (.inl j.val)).1
        ((Set.ext_iff.mp hI j).mp j.2)
      have he := (PiLp.norm_apply_le (euclid (p.primalBlock - fun j : I ↦ a.x j)) j).trans
        (hx.trans hD)
      have he' : |p.primalBlock j - a.x j| ≤ ζ := he
      have hj' : ζ < a.x j := hj.2
      linarith only [(abs_le.mp he').1, hj']
    · intro j
      have hj₀ : z.x j = 0 := le_antisymm
        (le_of_not_gt ((Set.ext_iff.mp hI j).not.mp (Finset.mem_compl.mp j.2))) (hz.1.2.1 j)
      have hj₁ : 0 < z.s j := by
        have he : 0 < z.x j + z.s j := hz.2.2 (.inl j.val)
        simpa only [hj₀, zero_add] using he
      have hj := (homogeneousTermination_coordinate_bounds hη hη₁ ha hz (.inl j.val)).2 hj₁
      have he := (PiLp.norm_apply_le
        (euclid ((fun j : ↥(Iᶜ) ↦ p.slack P a.tau j) - (fun j : ↥(Iᶜ) ↦ a.s j))) j).trans
        (hs.trans hD)
      have he' : |p.slack P a.tau j - a.s j| ≤ ζ := he
      have hj' : ζ < a.s j := hj.2
      linarith only [(abs_le.mp he').1, hj']
  refine ⟨hscale, ?_, ?_⟩
  · rw [hsupport, hI]
  · obtain ⟨p, hret, hmin⟩ := homogeneousTerminationProjections_spec.mpr
      (by rw [hsupport, hscale]; exact hex)
    rw [hscale] at hmin
    have hpos : (∀ j, 0 < p.primalBlock j) ∧
        ∀ j : ↥((homogeneousProjectionSupport a)ᶜ), 0 < p.slack P a.tau j := by
      clear hex hp hnorm hD hθ' hsmall
      subst I
      exact hboth p hmin
    obtain ⟨hx, hd⟩ := hmin.optimal ha.1.2.2.1 (fun j ↦ (hpos.1 j).le)
      (fun j ↦ (hpos.2 j).le)
    exact ⟨p, hret, hpos.1, hpos.2, hx, hd⟩

end Ye
