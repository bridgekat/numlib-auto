/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticSymmetryGalerkin
import Numlib.Analysis.Normed.Operator.CollectivelyCompact

/-!
# Uniform approximation near zero odd amplitude

Centering the normalized augmented equation at its exact derivative makes
the remaining derivative vanish at zero amplitude. On a small common
interval the projected derivative is invertible by a norm perturbation.
-/

open Filter Set
open scoped Topology ContDiff

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

local notation "Op" => Z →L[ℝ] Z
local notation "Bil" => Z →L[ℝ] Op

/-- A centered projected quadratic equation with a squared-amplitude
correction has a uniformly quasi-optimal branch on one common interval. -/
theorem exists_uniform_projectedQuadratic_amplitude
    (D : Op) (B C : Bil) (f : Z) (P : ℕ → Op) (hP : ∀ n, IsIdempotentElem (P n))
    (hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {M : ℝ} (hM : 0 < M) (hMP : ∀ n, ‖P n‖ ≤ M)
    (x : ℝ → Z) (hx : ContDiffAt ℝ 1 x 0) (hsym : ∀ s, x (-s) = x s)
    (hroot : ∀ᶠ s in 𝓝 0, x s + (D (x s) + (B + s ^ 2 • C) (x s) (x s)) = f)
    (hzero : D + (B (x 0) + B.flip (x 0)) = 0) :
    ∃ ε > 0, ∃ K > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ y : ℝ → Z,
      (∀ s, y (-s) = y s) ∧ ∀ s : ℝ, |s| ≤ ε →
        P n (y s) = y s ∧
        y s + P n (D (y s) + (B + s ^ 2 • C) (y s) (y s)) = P n f ∧
        ‖y s - x s‖ ≤ K * Metric.infDist (x s) (LinearMap.range (P n).toLinearMap) ∧
        ‖y s - x s‖ ≤ r ∧
        ∀ z : Z, ‖z - x s‖ ≤ r →
          z + P n (D z + (B + s ^ 2 • C) z z) = P n f → z = y s := by
  classical
  let N (s : ℝ) : Bil := B + s ^ 2 • C
  let J (s : ℝ) : Op := D + (N s (x s) + (N s).flip (x s))
  have hN : Continuous N :=
    continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have hJ : ContinuousAt J 0 := by
    exact continuousAt_const.add ((hN.continuousAt.clm_apply hx.continuousAt).add
      (((flipₗᵢ ℝ Z Z Z).continuous.continuousAt.comp hN.continuousAt).clm_apply hx.continuousAt))
  have hJzero : J 0 = 0 := by
    change D + ((B + (0 : ℝ) ^ 2 • C) (x 0) + (B + (0 : ℝ) ^ 2 • C).flip (x 0)) = 0
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul, add_zero]
    exact hzero
  have hJsmall : ∀ᶠ s in 𝓝 0, ‖J s‖ < 1 / (2 * M) := by
    have h : ‖J 0‖ < 1 / (2 * M) := by rw [hJzero, norm_zero]; positivity
    exact hJ.norm.eventually_lt_const h
  obtain ⟨O, hO, hOc⟩ := hx.contDiffOn (m := 1) le_rfl (by simp)
  have hone : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 :=
    continuous_abs.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  have hevent := ((hroot.and hJsmall).and hone).and hO
  obtain ⟨δ, hδ, hδmem⟩ := Metric.mem_nhds_iff.mp hevent
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  let I := Set.Icc (-ε) ε
  have hloc (s : ℝ) (hs : |s| ≤ ε) :
      ((x s + (D (x s) + N s (x s) (x s)) = f ∧ ‖J s‖ < 1 / (2 * M)) ∧ |s| < 1) ∧ s ∈ O := by
    apply hδmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hs.trans_lt (half_lt_self hδ)
  have hIO : I ⊆ O := fun s hs => (hloc s (abs_le.mpr hs)).2
  have hcompact : IsCompact (x '' I) := isCompact_Icc.image_of_continuousOn
    (hOc.continuousOn.mono hIO)
  let r := 1 / (8 * (M * (‖B‖ + ‖C‖) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hstrong : ∀ z : Z, Tendsto (fun n => P n z) atTop (𝓝 ((1 : Op) z)) := by
    simpa only [one_apply_eq_self] using hPt
  have hdef := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_tendsto_of_isCompact hstrong hcompact) (r / 4) (by positivity)
  refine ⟨ε, hε, 4 * (1 + M), by positivity, r, hr, ?_⟩
  filter_upwards [hdef] with n hn
  let Good (s : ℝ) (y : Z) : Prop :=
    P n y = y ∧ y + P n (D y + N s y y) = P n f ∧
      ‖y - x s‖ ≤ 4 * (1 + M) * Metric.infDist (x s) (LinearMap.range (P n).toLinearMap) ∧
      ‖y - x s‖ ≤ r ∧
      ∀ z : Z, ‖z - x s‖ ≤ r → z + P n (D z + N s z z) = P n f → z = y
  have hex (s : ℝ) (hs : |s| ≤ ε) : ∃ y, Good s y := by
    obtain ⟨⟨⟨hsol, hsmall⟩, hs₁⟩, _⟩ := hloc s hs
    have hnorm : ‖N s‖ ≤ ‖B‖ + ‖C‖ := by
      have hs₂ : ‖s ^ 2‖ ≤ 1 := by
        rw [norm_pow, Real.norm_eq_abs]
        nlinarith [abs_nonneg s]
      calc
        ‖N s‖ ≤ ‖B‖ + ‖s ^ 2 • C‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_smul]; nlinarith [norm_nonneg C]
    let e := ContinuousLinearEquiv.refl ℝ Z
    have he : ‖(e.symm : Op)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one (by intro z; simp [e])
    have hpert : ‖(P n).comp (J s)‖ < 1 / 2 := by
      calc
        _ ≤ ‖P n‖ * ‖J s‖ := opNorm_comp_le _ _
        _ ≤ M * ‖J s‖ := mul_le_mul_of_nonneg_right (hMP n) (norm_nonneg _)
        _ < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hsmall hM
        _ = _ := by field_simp
    have hmul : ‖(e.symm : Op)‖ * ‖(P n).comp (J s)‖ < 1 / 2 :=
      (mul_le_of_le_one_left (norm_nonneg _) he).trans_lt hpert
    obtain ⟨E, hE, heBound, -⟩ :=
      e.exists_symm_norm_le_of_add ((P n).comp (J s)) (hmul.trans (by norm_num))
    have hE' : (E : Op) = 1 + (P n).comp (D + (N s (x s) + (N s).flip (x s))) := hE
    have heInv : ‖(E.symm : Op)‖ ≤ 2 := heBound.trans (by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ‖(e.symm : Op)‖ * ‖(P n).comp (J s)‖)]
      linarith)
    have hrad : 2 * ‖P n‖ * ‖N s‖ * r ≤ 1 / 4 := by
      calc
        _ ≤ 2 * M * (‖B‖ + ‖C‖) * r := by gcongr; exact hMP n
        _ ≤ _ := by
          dsimp [r]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          linarith
    have hdf : 2 * 2 * ‖P n (x s) - x s‖ ≤ r := by
      have hh := hn (x s) ⟨s, abs_le.mp hs, rfl⟩
      rw [one_apply_eq_self, dist_eq_norm, norm_sub_rev (x s)] at hh
      linarith
    obtain ⟨y, hy, hyq, hyr, hu⟩ := existsUnique_projectedQuadratic_near_withLinearPart
      (N s) D (P n) (hP n) hsol E hE' (by norm_num : (0 : ℝ) < 2) hr heInv hrad hdf
    have hb := norm_projectionDefect_le_infDist (P n) (hP n) (x s)
    refine ⟨y, hy, hyq, hyr.trans ?_, hyr.trans hdf, hu⟩
    have hb' := hb.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (hMP n)) Metric.infDist_nonneg)
    calc
      _ ≤ (2 * 2) * ((1 + M) * Metric.infDist (x s) (LinearMap.range (P n).toLinearMap)) :=
        mul_le_mul_of_nonneg_left hb' (by norm_num)
      _ = _ := by ring
  choose u hu using fun s : {s : ℝ // |s| ≤ ε} => hex s s.property
  let y (s : ℝ) : Z := if hs : |s| ≤ ε then u ⟨s, hs⟩ else 0
  have hy (s : ℝ) (hs : |s| ≤ ε) : Good s (y s) := by
    simpa only [y, dite_eq_left hs] using hu ⟨s, hs⟩
  refine ⟨y, ?_, hy⟩
  intro s
  by_cases hs : |s| ≤ ε
  · have hneg : |-s| ≤ ε := by rwa [abs_neg]
    have hyneg := hy (-s) hneg
    apply (hy s hs).2.2.2.2 (y (-s))
    · simpa only [hsym] using hyneg.2.2.2.1
    · simpa only [N, neg_sq] using hyneg.2.1
  · simp only [y, abs_neg, dite_eq_right hs]

local notation "Dual" => Z →L[ℝ] ℝ
local notation "Form" => Z →L[ℝ] Dual
local notation "Trilin" => Z →L[ℝ] Form

/-- A regular mixed Galerkin branch in signed amplitude can be approximated
quasi-optimally on one common amplitude interval. Only the restrictions of
the exact derivative at zero amplitude need a uniform stability bound. -/
theorem exists_uniform_quadraticGalerkin_amplitude
    (A : Form) (B C : Trilin) (f : Dual) (x : ℝ → Z)
    (hx : ContDiffAt ℝ 1 x 0) (hsym : ∀ s, x (-s) = x s)
    (hroot : ∀ᶠ s in 𝓝 0, A (x s) + (B + s ^ 2 • C) (x s) (x s) = f)
    (hJ : (A + (B (x 0) + B.flip (x 0))).IsInvertible)
    (V : ℕ → Submodule ℝ Z) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : ∀ z, Tendsto (fun n => Metric.infDist z (V n : Set Z)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ v : V n, γ * ‖v‖ ≤
      ‖((A + (B (x 0) + B.flip (x 0))).bilinearComp (V n).subtypeL (V n).subtypeL) v‖) :
    ∃ ε > 0, ∃ K > 0, ∀ᶠ n in atTop, ∃ y : ℝ → V n,
      (∀ s, y (-s) = y s) ∧ ∀ s : ℝ, |s| ≤ ε →
        (∀ v : V n, (A (y s) + (B + s ^ 2 • C) (y s) (y s)) v = f v) ∧
        ‖(y s : Z) - x s‖ ≤ K * Metric.infDist (x s) (V n : Set Z) := by
  obtain ⟨S, hS⟩ := hJ
  let S' := (S : Form)
  let T := (S.symm : Dual →L[ℝ] Z)
  let post := compL ℝ Z Dual Z T
  let G := post.comp B
  let H := post.comp C
  let D := -(G (x 0) + G.flip (x 0))
  let f₀ := T f
  have hT (g : Dual) : S (T g) = g := S.apply_symm_apply g
  have hD (z : Z) : S (D z) = -(B (x 0) z + B z (x 0)) := by
    change S (-(T (B (x 0) z) + T (B z (x 0)))) = _
    simp only [map_neg, map_add, hT]
  have hA (z : Z) : S z + S (D z) = A z := by
    rw [hD]
    have he := DFunLike.congr_fun hS z
    change S z = A z + (B (x 0) z + B z (x 0)) at he
    rw [he, add_neg_cancel_right]
  have hGH (s : ℝ) (z w : Z) : S ((G + s ^ 2 • H) z w) = (B + s ^ 2 • C) z w := by
    change S (T (B z w) + s ^ 2 • T (C z w)) = B z w + s ^ 2 • C z w
    rw [map_add, map_smul, hT, hT]
  have hF (s : ℝ) (z : Z) : S (z + (D z + (G + s ^ 2 • H) z z)) =
      A z + (B + s ^ 2 • C) z z := by
    rw [map_add, map_add, ← add_assoc, hA, hGH]
  have hroot' : ∀ᶠ s in 𝓝 0, x s + (D (x s) + (G + s ^ 2 • H) (x s) (x s)) = f₀ := by
    filter_upwards [hroot] with s hs
    apply S.injective
    rw [hF, hs]
    exact (hT f).symm
  have hB (n : ℕ) (v : V n) : γ * ‖v‖ ≤
      ‖(S'.bilinearComp (V n).subtypeL (V n).subtypeL) v‖ := by
    simpa only [S', hS] using hstab n v
  choose P hP hPV hPn hform using
    fun n => exists_bStable_galerkinProjection S' (V n) hγ (hB n)
  let M := 1 + ‖S'‖ / γ
  have hM : 0 < M := by dsimp [M]; positivity
  have hMP (n : ℕ) : ‖P n‖ ≤ M := (hPn n).trans (le_add_of_nonneg_left zero_le_one)
  have hPt (z : Z) : Tendsto (fun n => P n z) atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (g := fun n => (1 + M) * Metric.infDist z (V n : Set Z)) (fun _ => norm_nonneg _) ?_ ?_)
    · intro n
      have he := norm_projectionDefect_le_infDist (P n) (hP n) z
      rw [hPV n] at he
      exact he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hMP n)) Metric.infDist_nonneg)
    · simpa only [mul_zero] using (hV z).const_mul (1 + M)
  obtain ⟨ε, hε, K, hK, r, hr, hE⟩ := exists_uniform_projectedQuadratic_amplitude D G H f₀
    P hP hPt hM hMP x hx hsym hroot' (neg_add_cancel _)
  refine ⟨ε, hε, K, hK, ?_⟩
  filter_upwards [hE] with n hn
  obtain ⟨y, hySym, hy⟩ := hn
  classical
  let yₕ (s : ℝ) : V n := if h : |s| ≤ ε then ⟨y s, by
    rw [← hPV n]
    exact ⟨y s, (hy s h).1⟩⟩ else 0
  refine ⟨yₕ, ?_, fun s hs => ?_⟩
  · intro s
    by_cases hs : |s| ≤ ε
    · have hneg : |-s| ≤ ε := by rwa [abs_neg]
      apply Subtype.ext
      simpa only [yₕ, dite_eq_left hs, dite_eq_left hneg] using hySym s
    · have hneg : ¬ |-s| ≤ ε := by rwa [abs_neg]
      simp only [yₕ, dite_eq_right hs, dite_eq_right hneg]
  · obtain ⟨-, hyEq, hyErr, -, -⟩ := hy s hs
    have hys : (yₕ s : Z) = y s := by simp only [yₕ, dite_eq_left hs]
    rw [hys]
    refine ⟨fun v => ?_, by rwa [hPV n] at hyErr⟩
    let b := D (y s) + (G + s ^ 2 • H) (y s) (y s)
    have ht : S (y s + P n b) v = S (P n f₀) v := congrArg (fun z => S z v) hyEq
    change S (y s + P n b) v = S (P n f₀) v at ht
    have hp (z : Z) : S (P n z) v = S z v := hform n z v
    rw [map_add, add_apply, hp, hp] at ht
    rw [← hF, map_add, add_apply, ht]
    exact DFunLike.congr_fun (hT f) (v : Z)

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

namespace SymmetryQuadraticData

local notation "T" => SymmetryState U W

set_option synthInstance.maxHeartbeats 130000 in
-- Synthesize the augmented product and its continuous dual.
/-- The even-state/odd-null Galerkin solutions are uniformly quasi-optimal
on one common interval of signed amplitudes. -/
theorem exists_uniform_galerkinAmplitudeBranch
    (d : SymmetryQuadraticData (U := U) (W := W))
    (l : W →L[ℝ] ℝ) (f : U →L[ℝ] ℝ) (x : ℝ → T) (hx : ContDiffAt ℝ 1 x 0)
    (hsym : ∀ s, x (-s) = x s) (hroot : ∀ᶠ s in 𝓝 0, d.residual l f s (x s) = 0)
    (h : d.IsSimpleAt l (x 0))
    (V : ℕ → Submodule ℝ U) (Wₕ : ℕ → Submodule ℝ W)
    [∀ n, FiniteDimensional ℝ (V n)] [∀ n, FiniteDimensional ℝ (Wₕ n)]
    (hV : ∀ z, Tendsto (fun n => Metric.infDist z (V n : Set U)) atTop (𝓝 0))
    (hW : ∀ z, Tendsto (fun n => Metric.infDist z (Wₕ n : Set W)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ z : symmetryTrial (V n) (Wₕ n), γ * ‖z‖ ≤ ‖
      ((d.jacobian l (x 0)).bilinearComp (symmetryTrial (V n) (Wₕ n)).subtypeL
        (symmetryTrial (V n) (Wₕ n)).subtypeL) z‖) :
    ∃ ε > 0, ∃ K > 0, ∀ᶠ n in atTop, ∃ y : ℝ → symmetryTrial (V n) (Wₕ n),
      (∀ s, y (-s) = y s) ∧ ∀ s : ℝ, |s| ≤ ε →
        d.IsGalerkinAmplitude l f (V n) (Wₕ n) s (y s) ∧
        ‖(y s : T) - x s‖ ≤ K * (Metric.infDist (x s).2.1 (V n : Set U) +
          Metric.infDist (x s).2.2 (Wₕ n : Set W)) := by
  have hr : ∀ᶠ s in 𝓝 0,
      d.linear l (x s) + (d.quadratic + s ^ 2 • d.correction) (x s) (x s) =
        symmetryLoad 1 f 0 :=
    hroot.mono fun s hs => sub_eq_zero.mp hs
  have hd (z : T) : Tendsto (fun n => Metric.infDist z
      (symmetryTrial (V n) (Wₕ n) : Set T)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => symmetryTrial_infDist_le (V n) (Wₕ n) z)
      (by simpa only [add_zero] using (hV z.2.1).add (hW z.2.2))
  obtain ⟨ε, hε, K, hK, hN⟩ := exists_uniform_quadraticGalerkin_amplitude (d.linear l)
    d.quadratic d.correction (symmetryLoad 1 f 0) x hx hsym hr
    (d.jacobian_isInvertible l (x 0) h) (fun n => symmetryTrial (V n) (Wₕ n)) hd hγ hstab
  refine ⟨ε, hε, K, hK, ?_⟩
  filter_upwards [hN] with n hn
  obtain ⟨y, hySym, hy⟩ := hn
  refine ⟨y, hySym, fun s hs => ?_⟩
  obtain ⟨hyRow, hyErr⟩ := hy s hs
  exact ⟨(d.isGalerkinAmplitude_iff l f (V n) (Wₕ n) s (y s)).mpr hyRow,
    hyErr.trans (mul_le_mul_of_nonneg_left (symmetryTrial_infDist_le _ _ _) hK.le)⟩

end SymmetryQuadraticData

end
end NonlinearGalerkin
