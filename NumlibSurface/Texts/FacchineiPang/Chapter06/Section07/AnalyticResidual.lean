/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Numlib.Analysis.Analytic.LocalSemianalyticGraphs
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.KKTErrors

/-!
# Semianalytic graphs of squared KKT residuals
-/

open Constrained ContinuousLinearMap InnerProductSpace RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ι] [Fintype κ]

local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "Z" => E × M

private noncomputable def stationaryVector (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (z : Z) : E :=
  vectorLagrangian F h g z.1 (fun i => z.2 (.inl i)) (fun j => z.2 (.inr j))

private noncomputable def equalityVector (h : ι → E → ℝ) (z : Z) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => h i z.1)

private noncomputable def inequalityVector (g : κ → E → ℝ) (z : Z) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j => min (z.2 (.inr j)) (-g j z.1))

/-- The sum of the three squared terms of the residual in Proposition
6.7.3 of [facchinei2003finite]. -/
noncomputable def kktResidualSq_6_7 (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (z : Z) : ℝ :=
  ‖stationaryVector F h g z‖ ^ 2 + ‖equalityVector h z‖ ^ 2 + ‖inequalityVector g z‖ ^ 2

/-- Global continuity of the squared KKT residual under the regularity
assumptions of the KKT identification setting. -/
theorem continuous_kktResidualSq_6_7 {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    (hF : Continuous F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j)) :
    Continuous (kktResidualSq_6_7 F h g) := by
  have hgrad {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (gradient f) :=
    (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by norm_num))
  have hp (i : ι ⊕ κ) : Continuous (fun z : Z => z.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hL : Continuous (stationaryVector F h g) := by
    unfold stationaryVector vectorLagrangian
    exact ((hF.comp continuous_fst).add (continuous_finsetSum _ fun i _ =>
      (hp _).smul ((hgrad (hh i)).comp continuous_fst))).add
      (continuous_finsetSum _ fun j _ => (hp _).smul ((hgrad (hg j)).comp continuous_fst))
  have hH : Continuous (equalityVector (κ := κ) h) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hh i).continuous.comp continuous_fst)
  have hG : Continuous (inequalityVector (ι := ι) g) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => (hp _).min ((hg j).continuous.comp continuous_fst).neg)
  exact ((hL.norm.pow 2).add (hH.norm.pow 2)).add (hG.norm.pow 2)

/-- The squared residual is bounded by the square of the printed KKT residual. -/
theorem kktResidualSq_le_sq_6_7 (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (z : Z) : kktResidualSq_6_7 F h g z ≤ (kktResidual_6_2 F h g z.1 z.2) ^ 2 := by
  let a := ‖stationaryVector F h g z‖
  let b := ‖equalityVector h z‖
  let c := ‖inequalityVector g z‖
  change a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2
  nlinarith [mul_nonneg (norm_nonneg (stationaryVector F h g z)) (norm_nonneg (equalityVector h z)),
    mul_nonneg (norm_nonneg (stationaryVector F h g z)) (norm_nonneg (inequalityVector g z)),
    mul_nonneg (norm_nonneg (equalityVector h z)) (norm_nonneg (inequalityVector g z))]

/-- Squaring the three terms before adding preserves the zero set. -/
theorem kktResidualSq_eq_zero_iff_6_7 (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (z : Z) : kktResidualSq_6_7 F h g z = 0 ↔ kktResidual_6_2 F h g z.1 z.2 = 0 := by
  let a := ‖stationaryVector F h g z‖
  let b := ‖equalityVector h z‖
  let c := ‖inequalityVector g z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  change a ^ 2 + b ^ 2 + c ^ 2 = 0 ↔ a + b + c = 0
  constructor
  · intro hz
    have ha₀ : a = 0 := sq_eq_zero_iff.mp (by nlinarith only [hz, sq_nonneg b, sq_nonneg c])
    have hb₀ : b = 0 := sq_eq_zero_iff.mp (by nlinarith only [hz, sq_nonneg a, sq_nonneg c])
    have hc₀ : c = 0 := sq_eq_zero_iff.mp (by nlinarith only [hz, sq_nonneg a, sq_nonneg b])
    rw [ha₀, hb₀, hc₀, add_zero, add_zero]
  · intro hz
    rw [show a = 0 by linarith, show b = 0 by linarith, show c = 0 by linarith]
    norm_num

open scoped Classical in
private noncomputable def kktResidualSqPiece (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (J : Finset κ) (z : Z) : ℝ :=
  ‖stationaryVector F h g z‖ ^ 2 + (∑ i, h i z.1 ^ 2) +
    ∑ j, (if j ∈ J then z.2 (.inr j) else -g j z.1) ^ 2

private theorem analyticAt_kktResidualSqPiece [FiniteDimensional ℝ E] {F : E → E} {h : ι → E → ℝ}
    {g : κ → E → ℝ} {z : Z} (hF : AnalyticAt ℝ F z.1)
    (hh : ∀ i, AnalyticAt ℝ (h i) z.1) (hg : ∀ j, AnalyticAt ℝ (g j) z.1) (J : Finset κ) :
    AnalyticAt ℝ (kktResidualSqPiece F h g J) z := by
  classical
  have hcoord (i : ι ⊕ κ) : AnalyticAt ℝ (fun w : Z => w.2 i) z :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ) i).analyticAt z.2).comp analyticAt_snd
  have hgrad {f : E → ℝ} (hf : AnalyticAt ℝ f z.1) :
      AnalyticAt ℝ (gradient f) z.1 :=
    ((toDual ℝ E).symm.toContinuousLinearMap.analyticAt (fderiv ℝ f z.1)).comp hf.fderiv
  have hstat : AnalyticAt ℝ (stationaryVector F h g) z := by
    unfold stationaryVector vectorLagrangian
    exact ((hF.comp analyticAt_fst).add (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (hcoord (.inl i)).smul ((hgrad (hh i)).comp analyticAt_fst))).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        (hcoord (.inr j)).smul ((hgrad (hg j)).comp analyticAt_fst))
  have hn := (analyticOnNhd_norm_sq (H := E) _ (mem_univ _)).comp hstat
  have he : AnalyticAt ℝ (fun w : Z => ∑ i, h i w.1 ^ 2) z :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ => ((hh i).comp analyticAt_fst).pow 2
  have hi : AnalyticAt ℝ (fun w : Z => ∑ j, (if j ∈ J then w.2 (.inr j) else -g j w.1) ^ 2) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    by_cases hj : j ∈ J
    · simp only [ite_eq_left hj]
      exact (hcoord (.inr j)).pow 2
    · simp only [ite_eq_right hj]
      exact ((hg j).comp analyticAt_fst).neg.pow 2
  exact (hn.add he).add hi

open scoped Classical in
private noncomputable def complementarityBranch (g : κ → E → ℝ) (J : Finset κ) : Set Z :=
  {z | ∀ j, (if j ∈ J then z.2 (.inr j) ≤ -g j z.1 else -g j z.1 ≤ z.2 (.inr j))}

private theorem kktResidualSq_eq_piece {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {z : Z} {J : Finset κ} (hz : z ∈ complementarityBranch (ι := ι) g J) :
    kktResidualSq_6_7 F h g z = kktResidualSqPiece F h g J z := by
  classical
  unfold kktResidualSq_6_7 kktResidualSqPiece
  congr 1
  · rw [equalityVector, EuclideanSpace.real_norm_sq_eq]
  · rw [inequalityVector, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    have h := hz j
    by_cases hj : j ∈ J
    · simp only [ite_eq_left hj] at h ⊢
      rw [min_eq_left h]
    · simp only [ite_eq_right hj] at h ⊢
      rw [min_eq_right h]

/-- The squared residual has a semianalytic graph on each closed
semianalytic domain where the primal data are analytic. -/
theorem isSemianalytic_kktResidualSq_graphOn [FiniteDimensional ℝ E] {F : E → E} {h : ι → E → ℝ}
    {g : κ → E → ℝ} {T : Set Z} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hF : AnalyticOnNhd ℝ F (Prod.fst '' T))
    (hh : ∀ i, AnalyticOnNhd ℝ (h i) (Prod.fst '' T))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Prod.fst '' T))
    (hgc : ∀ j, Continuous (g j)) :
    IsSemianalytic (T.graphOn (kktResidualSq_6_7 F h g)) := by
  classical
  let S (J : Finset κ) := T ∩ complementarityBranch (ι := ι) g J
  have hclosed (J : Finset κ) : IsClosed (S J) := by
    have he : complementarityBranch (ι := ι) g J =
        ⋂ j, (if j ∈ J then {z : Z | z.2 (.inr j) ≤ -g j z.1}
          else {z : Z | -g j z.1 ≤ z.2 (.inr j)}) := by
      ext z
      simp only [complementarityBranch, mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun j => by by_cases hj : j ∈ J <;> simp [hj]
    change IsClosed (T ∩ complementarityBranch (ι := ι) g J)
    rw [he]
    apply hT.inter
    apply isClosed_iInter
    intro j
    have hc : Continuous (fun z : Z => -g j z.1) := ((hgc j).comp continuous_fst).neg
    have hq : Continuous (fun z : Z => z.2 (.inr j)) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).continuous.comp continuous_snd
    by_cases hj : j ∈ J
    · simpa only [ite_eq_left hj] using isClosed_le hq hc
    · simpa only [ite_eq_right hj] using isClosed_le hc hq
  have hsemi (J : Finset κ) : IsSemianalytic (S J) := by
    let U (j : κ) := if j ∈ J then {z : Z | z.2 (.inr j) ≤ -g j z.1}
      else {z : Z | -g j z.1 ≤ z.2 (.inr j)}
    have he : S J = T ∩ ⋂ j, T ∩ U j := by
      ext z
      simp only [S, complementarityBranch, mem_inter_iff, mem_ofPred_eq, mem_iInter, U]
      refine and_congr_right fun hz => forall_congr' fun j => ?_
      by_cases hj : j ∈ J <;> simp [hj, hz]
    rw [he]
    apply hTs.inter
    apply IsSemianalytic.iInter_finite
    intro j
    have hc : AnalyticOnNhd ℝ (fun z : Z => -g j z.1) T :=
      ((hg j).comp (analyticOnNhd_fst.mono (subset_univ _)) (mapsTo_image Prod.fst T)).neg
    have hq : AnalyticOnNhd ℝ (fun z : Z => z.2 (.inr j)) T := fun z _ =>
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).analyticAt z.2).comp analyticAt_snd
    by_cases hj : j ∈ J
    · dsimp only [U]
      rw [ite_eq_left hj]
      exact isSemianalytic_closed_inter_setOf_le hT hTs hq hc
    · dsimp only [U]
      rw [ite_eq_right hj]
      exact isSemianalytic_closed_inter_setOf_le hT hTs hc hq
  have hGraph : T.graphOn (kktResidualSq_6_7 F h g) =
      ⋃ J : Finset κ, (S J).graphOn (kktResidualSqPiece F h g J) := by
    ext z
    simp only [mem_graphOn, mem_iUnion]
    constructor
    · intro hz
      let J := Finset.univ.filter (fun j : κ => z.1.2 (.inr j) ≤ -g j z.1.1)
      have hJ : z.1 ∈ complementarityBranch (ι := ι) g J := by
        intro j
        by_cases hj : z.1.2 (.inr j) ≤ -g j z.1.1
        · simp [J, hj]
        · simpa [J, hj] using (le_of_not_ge hj)
      exact ⟨J, ⟨hz.1, hJ⟩, (kktResidualSq_eq_piece hJ).symm.trans hz.2⟩
    · rintro ⟨J, hz, he⟩
      exact ⟨hz.1, (kktResidualSq_eq_piece hz.2).trans he⟩
  rw [hGraph]
  apply IsSemianalytic.iUnion_finite
  intro J
  refine isSemianalytic_graphOn_real_analytic (hclosed J) (hsemi J) fun z hz => ?_
  have hm : z.1 ∈ Prod.fst '' T := ⟨z, hz.1, rfl⟩
  exact analyticAt_kktResidualSqPiece (hF _ hm) (fun i => hh i _ hm) (fun j => hg j _ hm) J

end FacchineiPang.Chapter06
