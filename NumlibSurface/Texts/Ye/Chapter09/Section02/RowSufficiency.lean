/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionRun
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionGeometry
import NumlibSurface.Texts.Ye.Chapter02.Section04.LCPPotentialInterior

/-!
# Ye, Section 9.2.3: The condition number for row-sufficient LCPs

A zero projection would force the multiplier to vanish coordinatewise.
With positive potential parameter this is incompatible with the sum of
the scaled gradient coordinates.
-/

open Matrix WithLp Set Metric

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Proposition 9.21** of [ye1997interior]. A row-sufficient matrix
has positive squared projected norm at every strictly feasible pair
when the potential parameter is positive. -/
theorem lcpScaledGradient_norm_sq_pos_of_rowSufficient [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hM : IsRowSufficient M) (hρ : 0 < ρ) :
    0 < ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 := by
  let v : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}) := toLp 2 (lcpScaledGradient M p ρ)
  let Δ := p.1 ⬝ᵥ p.2
  let ν : ℝ := Fintype.card n + ρ
  let π := lcpPotentialMultiplier M p ρ
  let c := ν / Δ
  have hΔ : 0 < Δ := glcpObjective_pos (p := lcpPotentialPoint p) hp.2.1 hp.2.2
  have hν : 0 < ν := by positivity
  have hc : 0 < c := div_pos hν hΔ
  by_contra! hsq
  change ‖v‖ ^ 2 ≤ 0 at hsq
  have hn : ‖v‖ = 0 := by
    nlinarith only [hsq, sq_nonneg ‖v‖]
  have hv : lcpScaledGradient M p ρ = 0 := by
    have he := congrArg ofLp (norm_eq_zero.mp hn)
    simpa only [v, ofLp_toLp, ofLp_zero] using he
  have hscaled (i : n) :
      c * (p.1 i * (p.2 i + (Mᵀ *ᵥ π) i)) = 1 ∧ c * (p.2 i * (p.1 i - π i)) = 1 := by
    have h := lcpScaledGradient_blocks M p ρ hp.2.1 hp.2.2 hν i
    rw [hv] at h
    change 0 = c * (p.1 i * (p.2 i + (Mᵀ *ᵥ π) i)) - 1 ∧
      0 = c * (p.2 i * (p.1 i - π i)) - 1 at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hrel (i : n) : p.1 i * (Mᵀ *ᵥ π) i = -(p.2 i * π i) := by
    have he : p.1 i * (p.2 i + (Mᵀ *ᵥ π) i) = p.2 i * (p.1 i - π i) :=
      mul_left_cancel₀ hc.ne' ((hscaled i).1.trans (hscaled i).2.symm)
    linarith only [he]
  have hproduct (i : n) : p.1 i * (π i * (Mᵀ *ᵥ π) i) = -(p.2 i * π i ^ 2) := by
    calc
      _ = π i * (p.1 i * (Mᵀ *ᵥ π) i) := by ring
      _ = _ := by rw [hrel]; ring
  have hnonpos (i : n) : π i * (Mᵀ *ᵥ π) i ≤ 0 := by
    have h := mul_nonneg (hp.2.2 i).le (sq_nonneg (π i))
    exact nonpos_of_mul_nonpos_right (by rw [hproduct]; exact neg_nonpos.mpr h) (hp.2.1 i)
  have hzero (i : n) : π i = 0 := by
    have hi := hproduct i
    rw [hM π hnonpos i, mul_zero, eq_comm, neg_eq_zero] at hi
    have hz := (mul_eq_zero.mp hi).resolve_left (hp.2.2 i).ne'
    by_contra hne
    exact (sq_pos_of_ne_zero hne).ne' hz
  have hs (i : n) : c * (p.1 i * p.2 i) = 1 := by
    simpa only [hzero i, sub_zero, mul_comm (p.2 i) (p.1 i)] using (hscaled i).2
  have ht : c * Δ = (Fintype.card n : ℝ) := by
    change c * (∑ i, p.1 i * p.2 i) = _
    simp only [Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (ν / Δ) * Δ = _ at ht
  rw [div_mul_cancel₀ _ hΔ.ne'] at ht
  dsimp only [ν] at ht
  linarith only [ht, hρ]

private theorem continuousAt_lcpConditionQuadratic [Nonempty n] [DecidableEq n]
    (M : Matrix n n ℝ) (ρ : ℝ) {p : (n → ℝ) × (n → ℝ)}
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i) :
    ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦
      lcpPotentialGradientBlock z ρ ⬝ᵥ
        (lcpPotentialConditionMatrix M z *ᵥ lcpPotentialGradientBlock z ρ)) p := by
  have hG : Continuous (fun z : (n → ℝ) × (n → ℝ) ↦ lcpProjectionGram M z) := by
    unfold lcpProjectionGram
    fun_prop
  have hdet : (lcpProjectionGram M p).det ≠ 0 :=
    (isUnit_iff_ne_zero.mp ((lcpProjectionGram M p).isUnit_iff_isUnit_det.mp
      (lcpProjectionGram_isUnit M p hs)))
  have hGinv : ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦ (lcpProjectionGram M z)⁻¹) p :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hG.continuousAt
  let D := fun z : (n → ℝ) × (n → ℝ) ↦ M * diagonal z.1 - diagonal z.2
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hH : ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦ lcpPotentialConditionMatrix M z) p := by
    change ContinuousAt (fun z ↦ (2 : ℝ) • (1 : Matrix n n ℝ) -
      (D z)ᵀ * (lcpProjectionGram M z)⁻¹ * D z) p
    exact continuousAt_const.sub
      ((hD.matrix_transpose.continuousAt.mul hGinv).mul hD.continuousAt)
  have hgap : Continuous (fun z : (n → ℝ) × (n → ℝ) ↦ z.1 ⬝ᵥ z.2) := by
    unfold dotProduct
    fun_prop
  have hgap₀ : p.1 ⬝ᵥ p.2 ≠ 0 :=
    (glcpObjective_pos (p := lcpPotentialPoint p) hx hs).ne'
  have hfun (i : n) : ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦
      lcpPotentialGradientBlock z ρ i) p := by
    unfold lcpPotentialGradientBlock
    fun_prop
  have hgrad : ContinuousAt
      (fun z : (n → ℝ) × (n → ℝ) ↦ lcpPotentialGradientBlock z ρ) p :=
    continuousAt_pi.2 hfun
  have he : Continuous (fun a : Matrix n n ℝ × (n → ℝ) ↦ a.2 ⬝ᵥ (a.1 *ᵥ a.2)) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  simpa only [Function.comp_def] using he.continuousAt.comp (hH.prodMk hgrad)

private theorem lcpLevel_gap_truncation_compact [Nonempty n]
    {M : Matrix n n ℝ} {q : n → ℝ} {ρ Ψ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hb : Bornology.IsBounded (lcpPotentialLevelSet M q ρ Ψ)) :
    IsCompact {p ∈ lcpPotentialLevelSet M q ρ Ψ | ε ≤ p.1 ⬝ᵥ p.2} := by
  classical
  let T := {p ∈ lcpPotentialLevelSet M q ρ Ψ | ε ≤ p.1 ⬝ᵥ p.2}
  let Φ := fun p : (n → ℝ) × (n → ℝ) ↦ lpPrimalDualPotential ρ p.1 p.2
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hb
  let B := max 1 B₀
  let L := Real.log (B * B)
  let ν : ℝ := Fintype.card n + ρ
  let b := Real.exp (ν * Real.log ε - Ψ - (Fintype.card n : ℝ) * L)
  let β := b / B
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith only [hB₁, sq_nonneg (B - 1)])
  have hb₀ : 0 < b := Real.exp_pos _
  have hβ : 0 < β := div_pos hb₀ hB
  have hν : 0 ≤ ν := by positivity
  have hsep (p : (n → ℝ) × (n → ℝ)) (hp : p ∈ T) (i : n) :
      β ≤ p.1 i ∧ β ≤ p.2 i := by
    have hnorm : ‖p‖ ≤ B := (hB₀ p hp.1).trans (le_max_right _ _)
    have hx : ∀ i, 0 < p.1 i := hp.1.2.1
    have hs : ∀ i, 0 < p.2 i := hp.1.2.2.1
    have hxB (j : n) : p.1 j ≤ B := calc
      _ = ‖p.1 j‖ := (Real.norm_of_nonneg (hx j).le).symm
      _ ≤ ‖p.1‖ := norm_le_pi_norm p.1 j
      _ ≤ ‖p‖ := norm_fst_le p
      _ ≤ _ := hnorm
    have hsB (j : n) : p.2 j ≤ B := calc
      _ = ‖p.2 j‖ := (Real.norm_of_nonneg (hs j).le).symm
      _ ≤ ‖p.2‖ := norm_le_pi_norm p.2 j
      _ ≤ ‖p‖ := norm_snd_le p
      _ ≤ _ := hnorm
    let ell := fun j ↦ Real.log (p.1 j * p.2 j)
    have hL' (j : n) : ell j ≤ L :=
      Real.log_le_log (mul_pos (hx j) (hs j)) (mul_le_mul (hxB j) (hsB j) (hs j).le hB.le)
    have hsum : (∑ j ∈ Finset.univ.erase i, ell j) ≤ (Fintype.card n : ℝ) * L := calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, L := Finset.sum_le_sum fun j _ ↦ hL' j
      _ ≤ ∑ _j : n, L := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ ↦ hL)
      _ = _ := by simp
    have hdecomp : (∑ j ∈ Finset.univ.erase i, ell j) + ell i = ∑ j, ell j :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have hgap := mul_le_mul_of_nonneg_left (Real.log_le_log hε hp.2) hν
    have hpot : ν * Real.log (p.1 ⬝ᵥ p.2) - ∑ j, ell j ≤ Ψ := hp.1.2.2.2
    have hlog : ν * Real.log ε - Ψ - (Fintype.card n : ℝ) * L ≤ ell i := by
      linarith only [hsum, hdecomp, hgap, hpot]
    have hpairs : b ≤ p.1 i * p.2 i := by
      dsimp [b, ell] at *
      simpa only [Real.exp_log (mul_pos (hx i) (hs i))] using Real.exp_le_exp.mpr hlog
    exact ⟨(div_le_iff₀ hB).2 (hpairs.trans (mul_le_mul_of_nonneg_left (hsB i) (hx i).le)),
      (div_le_iff₀ hB).2 (hpairs.trans (by
        rw [mul_comm (p.1 i) (p.2 i)]
        exact mul_le_mul_of_nonneg_left (hxB i) (hs i).le))⟩
  let K : Set ((n → ℝ) × (n → ℝ)) := {p | p.2 = M *ᵥ p.1 + q} ∩
    ({p | ∀ i, β ≤ p.1 i} ∩ {p | ∀ i, β ≤ p.2 i}) ∩ {p | ε ≤ p.1 ⬝ᵥ p.2}
  have hKc : IsClosed K := by
    have hh : Continuous (fun p : (n → ℝ) × (n → ℝ) ↦ M *ᵥ p.1 + q) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    have hd : Continuous (fun p : (n → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
      unfold dotProduct
      fun_prop
    have hxK : IsClosed {p : (n → ℝ) × (n → ℝ) | ∀ i, β ≤ p.1 i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((continuous_apply i).comp continuous_fst)
    have hsK : IsClosed {p : (n → ℝ) × (n → ℝ) | ∀ i, β ≤ p.2 i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((continuous_apply i).comp continuous_snd)
    exact ((isClosed_eq continuous_snd hh).inter (hxK.inter hsK)).inter
      (isClosed_le continuous_const hd)
  have hKΦ : ContinuousOn Φ K := by
    intro p hp
    exact (continuousAt_lpPrimalDualPotential ρ
      (fun i ↦ hβ.trans_le (hp.1.2.1 i)) (fun i ↦ hβ.trans_le (hp.1.2.2 i))).continuousWithinAt
  have hTK : T = K ∩ Φ ⁻¹' Iic Ψ := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1.1.1, fun i ↦ (hsep p hp i).1, fun i ↦ (hsep p hp i).2⟩, hp.2⟩,
        hp.1.2.2.2⟩
    · rintro ⟨⟨⟨ha, hx, hs⟩, hgap⟩, hpot⟩
      have hx' (i : n) : 0 < p.1 i := hβ.trans_le (hx i)
      have hs' (i : n) : 0 < p.2 i := hβ.trans_le (hs i)
      exact ⟨⟨⟨ha, fun i ↦ (hx' i).le, fun i ↦ (hs' i).le⟩, hx', hs', hpot⟩, hgap⟩
  have hTc : IsClosed T := hTK ▸ hKΦ.preimage_isClosed_of_isClosed hKc isClosed_Iic
  exact isCompact_iff_isClosed_bounded.2 ⟨hTc, hb.subset fun _ hp ↦ hp.1⟩

/-- **Proposition 9.21** of [ye1997interior]. For a row-sufficient
matrix and a bounded strict feasible potential sublevel, the condition
number is positive at every positive gap tolerance. -/
theorem proposition_9_21 [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {ρ Ψ ε : ℝ}
    (hM : IsRowSufficient M) (hρ : 0 < ρ) (hε : 0 < ε)
    (hb : Bornology.IsBounded (lcpPotentialLevelSet M q ρ Ψ)) :
    0 < lcpConditionNumber M q ρ Ψ ε := by
  let T := {p ∈ lcpPotentialLevelSet M q ρ Ψ | ε ≤ p.1 ⬝ᵥ p.2}
  let f := fun p : (n → ℝ) × (n → ℝ) ↦ lcpPotentialGradientBlock p ρ ⬝ᵥ
    (lcpPotentialConditionMatrix M p *ᵥ lcpPotentialGradientBlock p ρ)
  have hc : ContinuousOn f T := fun _ hp ↦ (continuousAt_lcpConditionQuadratic M ρ
    hp.1.2.1 hp.1.2.2.1).continuousWithinAt
  have hcompact := lcpLevel_gap_truncation_compact hρ hε hb
  by_cases hne : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hc
    have hpos : 0 < f p := by
      have hp' : p ∈ lcpPotentialInterior M q := ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1⟩
      convert lcpScaledGradient_norm_sq_pos_of_rowSufficient hp' hM hρ using 1
      exact (lcpScaledGradient_norm_sq_eq M p ρ hp.1.2.2.1).symm
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hpos) ?_
    apply le_sInf
    rintro _ ⟨z, hz, hzg, hzΦ, rfl⟩
    have hzT : z ∈ T := ⟨⟨hz.1, hz.2.1, hz.2.2, hzΦ⟩, hzg⟩
    apply EReal.coe_le_coe
    rw [lcpScaledGradient_norm_sq_eq M z ρ hz.2.2]
    exact hmin hzT
  · have htop : ⊤ ≤ lcpConditionNumber M q ρ Ψ ε := by
      apply le_sInf
      rintro _ ⟨z, hz, hzg, hzΦ, rfl⟩
      exact (hne ⟨z, ⟨hz.1, hz.2.1, hz.2.2, hzΦ⟩, hzg⟩).elim
    exact (EReal.coe_lt_top 0).trans_le htop

end Ye
