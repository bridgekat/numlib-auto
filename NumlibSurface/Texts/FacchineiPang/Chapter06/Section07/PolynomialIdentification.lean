/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolynomialResidualBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ErrorBounds
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section07.Identification

/-!
# Logarithmic identification with a polynomial sign description
-/

open Bornology Constrained Filter Metric MvPolynomial Optimization RealAnalyticGeometry Set SignType
open scoped Topology

namespace FacchineiPang.Chapter06

variable {μ ι κ : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ μ
local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "V" => EuclideanSpace ℝ (μ ⊕ (ι ⊕ κ))
local notation "splitBlocks" => (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := μ) (κ := ι ⊕ κ))

private theorem sqResidual_zero_iff_kkt
    (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) (p : M) :
    kktResidualSq_6_7 F h g (x, p) = 0 ↔ p ∈ kktMultiplierSet_6_2 F h g x := by
  rw [kktResidualSq_eq_zero_iff_6_7, kktResidual_6_2]
  let L := vectorLagrangian F h g x (fun i => p (.inl i)) (fun j => p (.inr j))
  let H : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => h i x)
  let C : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j => min (p (.inr j)) (-g j x))
  change ‖L‖ + ‖H‖ + ‖C‖ = 0 ↔ IsVIKKTPoint F h g x _ _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  simp only [norm_eq_zero, isVIKKTPoint_iff]
  constructor
  · rintro ⟨⟨hL, hH⟩, hC⟩
    have hc (j : κ) := (Complementarity.isComplementarityFunction_min (p (.inr j)) (-g j x)).mp
      (congrArg (fun z : EuclideanSpace ℝ κ => z j) hC)
    exact ⟨mem_feasible.mpr ⟨fun i => congrArg (fun z : EuclideanSpace ℝ ι => z i) hH,
      fun j => neg_nonneg.mp (hc j).2.1⟩, hL, fun j => (hc j).1,
      fun j => by simpa only [mul_neg, neg_eq_zero] using (hc j).2.2⟩
  · rintro ⟨hx, hL, hl, hcomp⟩
    refine ⟨⟨hL, PiLp.ext fun i => (mem_feasible.mp hx).1 i⟩, PiLp.ext fun j => ?_⟩
    exact (Complementarity.isComplementarityFunction_min (p (.inr j)) (-g j x)).mpr
      ⟨hl j, neg_nonneg.mpr ((mem_feasible.mp hx).2 j), by rw [mul_neg, hcomp j, neg_zero]⟩

set_option maxHeartbeats 500000 in
-- The proof combines compact residual bounds in sum coordinates with the product KKT geometry.
/-- **Proposition 6.7.3(b)** of [facchinei2003finite] when the squared KKT residual
has a finite polynomial sign description on the full space of primal and multiplier coordinates. -/
theorem proposition_6_7_3_b_of_polynomial_residual_graphOn
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : ContDiff ℝ 1 F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a)
    (hP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      ((univ : Set V).graphOn fun v => kktResidualSq_6_7 F h g (splitBlocks v))) :
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z => logIdentificationScale (kktResidual_6_2 F h g z.1 z.2)) := by
  classical
  let e := splitBlocks
  let A := kktMultiplierSet_6_2 F h g a
  let R (v : V) := kktResidualSq_6_7 F h g (e v)
  let coord (v : V) := (v : (μ ⊕ (ι ⊕ κ)) → ℝ)
  have hRc : Continuous R := (continuous_kktResidualSq_6_7 hF.continuous hh hg).comp e.continuous
  have hR₀ (v : V) : 0 ≤ R v := by dsimp only [R, kktResidualSq_6_7]; positivity
  have hAc : IsClosed A := (polyhedral_kktMultiplierSet_6_2 hq.1).isClosed
  obtain ⟨B, hB, hnear⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded
    (fun i => (hh i).contDiffAt.of_le (by norm_num))
    (fun j => (hg j).contDiffAt.of_le (by norm_num)) hF.continuous.continuousWithinAt
  let D : ℝ := (Fintype.card (ι ⊕ κ) : ℝ) * B
  have hD (p : M) (hp : p ∈ A) : ‖p‖ ≤ D := by
    let mu := fun i : ι => p (.inl i)
    let lam := fun j : κ => p (.inr j)
    have hpB : ‖(mu, lam)‖ ≤ B := hnear.self_of_nhds.2.2 (mu, lam) hp
    have hcoord (i : ι ⊕ κ) : |p i| ≤ B := by
      rcases i with i | i
      · exact (norm_le_pi_norm (f := mu) i).trans ((norm_fst_le (mu, lam)).trans hpB)
      · exact (norm_le_pi_norm (f := lam) i).trans ((norm_snd_le (mu, lam)).trans hpB)
    calc
      _ ≤ ∑ i, |p i| := by
        apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
          (s := Finset.univ) (f := fun i => |p i|) (fun _ _ => abs_nonneg _)
      _ ≤ D := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
        simpa only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  obtain ⟨δ, hδ, hiso⟩ := Metric.eventually_nhds_iff.mp hIso
  let S : Set V := e ⁻¹' ({a} ×ˢ A)
  let U : Set V := {v | (e v).1 ∈ closedBall a (δ / 2)}
  have hS : S = U ∩ R ⁻¹' {0} := by
    ext v
    change ((e v).1 = a ∧ (e v).2 ∈ A) ↔ (_ ∧ R v = 0)
    rw [show R v = 0 ↔ (e v).2 ∈ kktMultiplierSet_6_2 F h g (e v).1 from
      sqResidual_zero_iff_kkt F h g _ _]
    constructor
    · rintro ⟨hx, hp⟩
      refine ⟨?_, hx.symm ▸ hp⟩
      change (e v).1 ∈ closedBall a (δ / 2)
      rw [hx]
      exact mem_closedBall_self (by positivity)
    · rintro ⟨hv, hp⟩
      have hxa : (e v).1 = a := hiso ((mem_closedBall.mp hv).trans_lt (half_lt_self hδ))
        ⟨_, _, hp⟩
      refine ⟨hxa, ?_⟩
      change (e v).2 ∈ kktMultiplierSet_6_2 F h g a
      rwa [hxa] at hp
  have hSc : IsClosed S := (isClosed_singleton.prod hAc).preimage e.continuous
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := hKKT
    exact ⟨e.symm (a, m), by simp [S, A, hm]⟩
  have hUP : HasFinitePolynomialSignDescription coord U :=
    (HasFinitePolynomialSignDescription.closedBall a (div_nonneg hδ.le zero_le_two)).preimage
      (a := coord) (f := fun v => (e v).1) (fun i => MvPolynomial.X (.inl i))
      (fun _ _ => eval_X _)
  have hP' : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      ((univ : Set V).graphOn R) := hP
  have hRP : HasFinitePolynomialSignDescription coord (R ⁻¹' {0}) := by
    have hp := hP'.preimage (a := coord) (f := fun v => (v, (0 : ℝ)))
      (Sum.elim MvPolynomial.X (fun _ => 0)) (by rintro x (j | j) <;> simp [coord,
        euclideanScalarGraphCoordinates])
    convert hp using 1
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_graphOn, mem_univ, true_and]
  have hSP := hS ▸ hUP.inter hRP
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let K := ‖e.symm.toContinuousLinearMap‖ * (‖a‖ + δ + |D| + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let T : Set V := closedBall 0 K ∩ U
  have hUc : IsClosed U := isClosed_closedBall.preimage (continuous_fst.comp e.continuous)
  have hTc : IsCompact T := (isCompact_closedBall 0 K).inter_right hUc
  have hTP := (HasFinitePolynomialSignDescription.closedBall (0 : V) hK).inter hUP
  have hRT : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (T.graphOn R) := by
    have hb := hTP.preimage (a := euclideanScalarGraphCoordinates) (f := Prod.fst)
      (fun i => MvPolynomial.X (.inl i)) (fun _ _ => eval_X _)
    convert hb.inter hP' using 1
    ext v
    simp only [mem_graphOn, mem_inter_iff, mem_preimage, mem_univ, true_and, T]
  obtain ⟨ρ, hρ, N, hN, hb⟩ := exists_compact_distance_power_comparison_of_polynomial_graphOn
    hSc hSne hSP hTc hTP hRc.continuousOn hRT (fun v _ => hR₀ v)
    (fun v hv hv0 => by rw [hS]; exact ⟨hv.2, hv0⟩)
  obtain ⟨c, hc, γ, hγ, hbound⟩ := corollary_6_6_4_of_power_comparison hρ hN hb
  let C := max 1 (2 * ‖e.toContinuousLinearMap‖)
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  refine proposition_6_7_3_b_of_holder_bound hKKT hF.continuous hh hg (mul_pos hC hc) hε
    (mul_pos two_pos hγ) fun z hz => ?_
  let v := e.symm z
  have hev : e v = z := e.apply_symm_apply z
  have hx : dist z.1 a ≤ δ / 2 :=
    ((le_add_of_nonneg_right infDist_nonneg).trans hz).trans (min_le_left _ _)
  have hp : infDist z.2 A < 1 :=
    (((le_add_of_nonneg_left dist_nonneg).trans hz).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨p, hpA, hdist⟩ := (infDist_lt_iff hKKT).mp hp
  have hpB : ‖z.2‖ ≤ |D| + 1 := by
    rw [dist_eq_norm] at hdist
    have hn := norm_add_le (z.2 - p) p
    rw [sub_add_cancel] at hn
    linarith [hD p hpA, le_abs_self D]
  have hxB : ‖z.1‖ ≤ ‖a‖ + δ := by
    rw [dist_eq_norm] at hx
    have hn := norm_add_le (z.1 - a) a
    rw [sub_add_cancel] at hn
    linarith
  have hvT : v ∈ T := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · have hzB : ‖z‖ ≤ ‖a‖ + δ + |D| + 1 := by
        rw [Prod.norm_def]
        exact max_le (hxB.trans (by linarith [abs_nonneg D]))
          (hpB.trans (by linarith [norm_nonneg a]))
      exact (e.symm.toContinuousLinearMap.le_opNorm z).trans
        (mul_le_mul_of_nonneg_left hzB (norm_nonneg _))
    · change (e v).1 ∈ closedBall a (δ / 2)
      rw [hev]
      exact mem_closedBall.mpr hx
  obtain ⟨w, hw, hwd⟩ := hSc.exists_infDist_eq_dist hSne v
  have hw₁ : (e w).1 = a := hw.1
  have hw₂ : (e w).2 ∈ A := hw.2
  have hd : primalMultiplierDistance a A z ≤ C * infDist v S := by
    have hprod := e.toContinuousLinearMap.dist_le_opNorm v w
    rw [hwd]
    calc
      _ ≤ dist (e v).1 (e w).1 + dist (e v).2 (e w).2 := by
        rw [hev, hw₁, primalMultiplierDistance]
        exact add_le_add_right (infDist_le_dist_of_mem hw₂) _
      _ ≤ 2 * dist (e v) (e w) := by
        rw [Prod.dist_eq]
        linarith [le_max_left (dist (e v).1 (e w).1) (dist (e v).2 (e w).2),
          le_max_right (dist (e v).1 (e w).1) (dist (e v).2 (e w).2)]
      _ ≤ C * dist v w := by
        calc
          _ ≤ 2 * (‖e.toContinuousLinearMap‖ * dist v w) :=
            mul_le_mul_of_nonneg_left hprod zero_le_two
          _ = (2 * ‖e.toContinuousLinearMap‖) * dist v w := (mul_assoc _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  have hr : 0 ≤ kktResidual_6_2 F h g z.1 z.2 := by unfold kktResidual_6_2; positivity
  have hle : R v ≤ kktResidual_6_2 F h g z.1 z.2 ^ 2 := by
    simpa only [R, hev] using kktResidualSq_le_sq_6_7 F h g z
  calc
    _ ≤ C * infDist v S := hd
    _ ≤ C * (c * R v ^ γ) := mul_le_mul_of_nonneg_left (hbound v hvT) hC.le
    _ ≤ C * (c * (kktResidual_6_2 F h g z.1 z.2 ^ 2) ^ γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hR₀ v) hle hγ.le) hc.le) hC.le
    _ = _ := by simp only [← Real.rpow_natCast, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_assoc]

end FacchineiPang.Chapter06
