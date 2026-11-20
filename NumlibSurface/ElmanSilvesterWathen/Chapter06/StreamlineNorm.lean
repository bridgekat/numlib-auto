/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section03

/-!
# The streamline diffusion norm

The gradient and the broken directional derivatives form a single linear
map into a finite Hilbert product. The norm of this image is the square
root of the streamline diffusion energy.
-/

namespace ElmanSilvesterWathen.Chapter06

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)} {I : Type*} [Fintype I]
local notation "H" => (SobolevEuclidean n 1 2 Ω)
local notation "μ[" T "]" => (volume.restrict (T : Set (FlowSpace n)))
local notation "L²[" T "]" => (Lp ℝ 2 μ[T])

private def streamlineDiffusionEnergyMap (M : Chapter01.PoissonElementPartition Ω σ I)
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : I → ℝ) :
    H →ₗ[ℝ] WithLp 2 ((PiLp 2 fun _ : Fin n => L²[Ω]) × (PiLp 2 fun e : I => L²[M.cell e])) where
  toFun v := WithLp.toLp 2 (Real.sqrt ε • grad v,
    WithLp.toLp 2 fun e => Real.sqrt (δ e) • streamlineCellDerivative M w e v)
  map_add' u v := by
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · change Real.sqrt ε • grad (u + v) = Real.sqrt ε • grad u + Real.sqrt ε • grad v
      rw [grad_add, smul_add]
    · ext1 e
      change Real.sqrt (δ e) • streamlineCellDerivative M w e (u + v) =
        Real.sqrt (δ e) • streamlineCellDerivative M w e u +
        Real.sqrt (δ e) • streamlineCellDerivative M w e v
      rw [map_add, smul_add]
  map_smul' c v := by
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · change Real.sqrt ε • grad (c • v) = c • (Real.sqrt ε • grad v)
      rw [grad_smul, smul_comm]
    · ext1 e
      change Real.sqrt (δ e) • streamlineCellDerivative M w e (c • v) =
        c • (Real.sqrt (δ e) • streamlineCellDerivative M w e v)
      rw [map_smul, smul_comm]

private theorem streamlineDiffusionNorm_eq_norm_map (M : Chapter01.PoissonElementPartition Ω σ I)
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : I → ℝ) (hε : 0 ≤ ε)
    (hδ : ∀ i, 0 ≤ δ i) (v : H) :
    streamlineDiffusionNorm M ε w δ v = ‖streamlineDiffusionEnergyMap M ε w δ v‖ := by
  let y := streamlineDiffusionEnergyMap M ε w δ v
  have hy : ‖y‖ ^ 2 = streamlineDiffusionEnergy M ε w δ v := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ y.snd]
    have h (a : ℝ) (ha : 0 ≤ a) (q : ℝ) :
        (|Real.sqrt a| * q) ^ 2 = a * q ^ 2 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ha]
    unfold streamlineDiffusionEnergy
    change ‖Real.sqrt ε • grad v‖ ^ 2 +
        ∑ e, ‖Real.sqrt (δ e) • streamlineCellDerivative M w e v‖ ^ 2 = _
    simp only [norm_smul, Real.norm_eq_abs, h ε hε, h _ (hδ _), gradNorm]
  change Real.sqrt (streamlineDiffusionEnergy M ε w δ v) = ‖y‖
  rw [← hy, Real.sqrt_sq (norm_nonneg _)]

/-- The triangle and homogeneity laws for the norm in Eq. (6.42) of
[elman2014finite]. Combined with the zero characterization, they give a
norm on a homogeneous space satisfying the Poincaré bound. -/
theorem streamlineDiffusionNorm_norm_laws (M : Chapter01.PoissonElementPartition Ω σ I)
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : I → ℝ) (hε : 0 ≤ ε)
    (hδ : ∀ i, 0 ≤ δ i) :
    (∀ u v : H, streamlineDiffusionNorm M ε w δ (u + v) ≤
      streamlineDiffusionNorm M ε w δ u + streamlineDiffusionNorm M ε w δ v) ∧
    ∀ (c : ℝ) (v : H), streamlineDiffusionNorm M ε w δ (c • v) =
      |c| * streamlineDiffusionNorm M ε w δ v := by
  have heq := streamlineDiffusionNorm_eq_norm_map M ε w δ hε hδ
  constructor
  · intro u v
    simpa only [heq, map_add] using
      norm_add_le (streamlineDiffusionEnergyMap M ε w δ u)
        (streamlineDiffusionEnergyMap M ε w δ v)
  · intro c v
    simp only [heq, map_smul, norm_smul, Real.norm_eq_abs]

end
end ElmanSilvesterWathen.Chapter06
