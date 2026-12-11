/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LinearApproximationCalculus
import Numlib.Nonlinear.Newton.LinearComposition
import Numlib.Nonlinear.Newton.LinearMinimum
import Numlib.Nonlinear.Newton.LinearPairs
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section05.LinearApproximation

/-!
# Section 7.5. Calculus of linear Newton approximations
-/

open Filter Metric Newton Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Theorem 7.5.17** of [facchinei2003finite]. Composition of the model
operators gives a linear Newton approximation of the composition of the
functions, preserving a quadratic remainder when both models are strong. -/
theorem theorem_7_5_17 {A : F → E} {B : E → F} {a : E}
    {TA : F → Set (F →L[ℝ] E)} {TB : E → Set (E →L[ℝ] F)}
    (_hA : LocallyLipschitz A) (_hB : LocallyLipschitz B)
    (hTA : definition_7_5_13 A TA (B a)) (hTB : definition_7_5_13 B TB a) :
    let T := composeLinearModels B TB TA
    definition_7_5_13 (A ∘ B) T a ∧
      (definition_7_5_13_strong A TA (B a) → definition_7_5_13_strong B TB a →
        definition_7_5_13_strong (A ∘ B) T a) := by
  obtain ⟨hlin, hstrong⟩ := hTB.comp_linearModels hTA
  exact ⟨hlin, fun hSA hSB => ⟨hlin, hstrong hSB.2 hSA.2⟩⟩

/-- The printed denominator in Corollary 7.5.18(d) does not give a
linear Newton model. Dividing the identity by the constant two requires
the operator one half, while the printed quotient gives the identity. -/
theorem corollary_7_5_18_d_counterexample :
    let f₁ := id (α := ℝ)
    let f₂ (_ : ℝ) : ℝ := 2
    let T₁ (_ : ℝ) : Set (ℝ →L[ℝ] ℝ) := {ContinuousLinearMap.id ℝ ℝ}
    let T₂ (_ : ℝ) : Set (ℝ →L[ℝ] ℝ) := {0}
    let T (_ : ℝ) : Set (ℝ →L[ℝ] ℝ) :=
      {(2 : ℝ)⁻¹ • ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ - (0 : ℝ →L[ℝ] ℝ))}
    IsLinearApproximationAt f₁ T₁ 0 ∧ IsLinearApproximationAt f₂ T₂ 0 ∧
      ¬ IsLinearApproximationAt (fun x => f₁ x / f₂ x) T 0 := by
  dsimp only
  have h₁ := isLinearApproximationAt_singleton_fderiv (a := (0 : ℝ)) (contDiff_id (n := 1))
  have h₂ := isLinearApproximationAt_singleton_fderiv (a := (0 : ℝ))
    (contDiff_const (c := (2 : ℝ)) (n := 1))
  refine ⟨by simpa only [fderiv_id] using h₁, by simpa only [fderiv_const_apply] using h₂, ?_⟩
  intro h
  have he := h.approximation.eventually_norm_remainder_le
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let u (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (hu.eventually he).exists
  have huk : 0 < u k := by dsimp only [u]; positivity
  have hId : ContinuousLinearMap.id ℝ ℝ ∈
      ({(2 : ℝ)⁻¹ • ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ - (0 : ℝ →L[ℝ] ℝ))} :
        Set (ℝ →L[ℝ] ℝ)) := by
    simp only [sub_zero, ← mul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      mem_singleton_iff]
  have hb := hk id (mem_image_of_mem _ hId)
  change ‖u k / 2 + (0 - u k) - 0 / 2‖ ≤ (1 / 4 : ℝ) * ‖u k - 0‖ at hb
  have hnorm := (neg_le_abs (u k / 2 + (0 - u k) - 0 / 2)).trans
    (by simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos huk] using hb)
  linarith only [huk, hnorm]


/-- **Corollary 7.5.18(e)** of [facchinei2003finite]. Pairing the separate
models gives a model for the paired function and preserves strong approximation. -/
theorem corollary_7_5_18_e {f g : E → ℝ} {a : E}
    {Tf Tg : E → Set (E →L[ℝ] ℝ)} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) :
    let T := pairLinearModels Tf Tg
    IsLinearApproximationAt (fun x => (f x, g x)) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        StrongApproximationAt (fun x => (f x, g x))
          (fun x => (fun A : E →L[ℝ] ℝ × ℝ => (A : E → ℝ × ℝ)) '' T x) a) := by
  obtain ⟨h, hs⟩ := hTf.pair_linearModels hTg hf hg
  exact ⟨h, fun hF hG => hs hF.2 hG.2⟩

/-- **Corollary 7.5.18(f)** of [facchinei2003finite]. The active branches
supply the linear models of a pointwise minimum, with both branches
permitted when they tie. -/
theorem corollary_7_5_18_f {f g : E → ℝ} {a : E}
    {Tf Tg : E → Set (E →L[ℝ] ℝ)} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) :
    let T := minLinearModels f g Tf Tg
    IsLinearApproximationAt (fun x => min (f x) (g x)) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        StrongApproximationAt (fun x => min (f x) (g x))
          (fun x => (fun A : E →L[ℝ] ℝ => (A : E → ℝ)) '' T x) a) := by
  obtain ⟨h, hs⟩ := hTf.min_linearModels hTg hf hg
  exact ⟨h, fun hF hG => hs hF.2 hG.2⟩

end FacchineiPang.Chapter07
