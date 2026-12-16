/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Probability.GammaBeta
import NumlibSurface.Texts.Ye.Chapter06.Section01.TransverseSphere

/-!
# Ye, Section 6.1.2: The beta law for the axial component

This module proves Lemma 6.4 of [ye1997interior]. Let $U$ be a random $d$-dimensional subspace of
$\mathbb{R}^n$ as in Assumption 6.1, let $F = [g, H]$ be an orthogonal matrix, and let $p$ be the
projection of $r = 2g$ onto $U$. Then
$$p = (1 + \zeta) g + \sqrt{1 - \zeta^2}\, H v,$$
where $(1 + \zeta)/2$ has the beta law with parameters $d/2$ and $(n-d)/2$, and $v$ is uniform on
the unit sphere of $\mathbb{R}^{n-1}$.

## Main results

* Lemma 6.4, `Ye.lemma_6_4`: the beta law of the axial component, the uniform law of the transverse
  direction, and the decomposition (6.1).

## Deviations from the source

* **Lemma 6.4** (reading). The dimension $d$ of the subspace satisfies $0 < d < n$, so that both
  beta parameters are positive. See `Ye.lemma_6_4`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Ye

/-- The Gaussian split-squares ratio has beta shape parameters equal to half
the two block dimensions. -/
theorem coordinateSphereMass_gaussianRatio_beta {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x ↦ coordinateSphereMass d x / ‖x‖ ^ 2) =
        betaMeasure (d / 2) ((n-d : ℕ) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = d + m := ⟨n-d, by omega⟩
  replace hdn : 0 < m := by omega
  rw [Nat.add_sub_cancel_left]
  have ht : Measurable (WithLp.toLp 2 : (Fin (d+m) → ℝ) → EuclideanSpace ℝ (Fin (d+m))) := by
    fun_prop
  have hr : Measurable (fun x : EuclideanSpace ℝ (Fin (d+m)) ↦
      coordinateSphereMass d x / ‖x‖ ^ 2) :=
    (measurable_coordinateSphereMass d).div (measurable_norm.pow_const 2)
  rw [← map_pi_eq_stdGaussian, Measure.map_map hr ht]
  convert gaussianReal_pi_map_splitSquareRatio hd hdn using 2
  funext x
  simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [coordinateSphereMass, Fin.sum_univ_add]
  simp

/-- **Lemma 6.4** of [ye1997interior]. Let $0 < d < n$, let $\mu$ be a law of random $d$-dimensional
subspaces of $\mathbb{R}^n$ satisfying Assumption 6.1, and let $F = [g, H]$ be an orthogonal
matrix. For the projector $P$ onto the subspace, let $p = P(2g)$, let $\zeta$ be the projection
angle of $p$ along $g$, and let $v$ be the frame direction of $p$. Then $(1+\zeta)/2$ has the beta
law with parameters $d/2$ and $(n-d)/2$, $v$ is uniformly distributed on the unit sphere of
$\mathbb{R}^{n-1}$, and almost surely $\|v\| = 1$ and
$$p = (1 + \zeta) g + \sqrt{1 - \zeta^2}\, H v.$$

**Reading.** The source leaves the range of $d$ implicit. The beta law needs positive parameters,
so $0 < d < n$ is assumed.

The dimension $n$ is written as $k + 1$. -/
theorem lemma_6_4_axial_beta {n d : ℕ} {μ : Measure (Matrix (Fin n) (Fin n) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < n)
    (g : EuclideanSpace ℝ (Fin n)) (hg : ‖g‖ = 1) :
    μ.map (fun P ↦ (1 + projectionAngle (WithLp.ofLp g) (P *ᵥ ((2 : ℝ) • WithLp.ofLp g))) / 2) =
      betaMeasure (d / 2) ((n-d : ℕ) / 2) := by
  simp_rw [projectionAngle_axialMass]
  rw [assumption_6_1_map_projectorAxialMass_gaussianRatio hμ g hg,
    coordinateSphereMass_gaussianRatio_beta hd hdn]

/-- Lemma 6.4. The scalar `(1+ζ)/2` has beta law of shapes `d/2` and
`(n-d)/2`, and the frame direction `v` is uniform on the transverse unit
sphere. The projected vector satisfies equation (6.1) almost surely. -/
theorem lemma_6_4 {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < k + 1)
    (F : Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
    let g := WithLp.ofLp (projectionFrameAxis F)
    let p := fun P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ P *ᵥ ((2 : ℝ) • g)
    let ζ := fun P ↦ projectionAngle g (p P)
    let v := projectionFrameDirection F
    let H := projectionFrameComplement F
    μ.map (fun P ↦ (1 + ζ P) / 2) = betaMeasure (d / 2) ((k + 1 - d : ℕ) / 2) ∧
      μ.map v = gaussianSphereLaw k ∧
      ∀ᵐ P ∂μ, ‖v P‖ = 1 ∧
        p P = (1 + ζ P) • g + Real.sqrt (1 - ζ P ^ 2) • (H *ᵥ WithLp.ofLp (v P)) :=
  ⟨lemma_6_4_axial_beta hμ hd hdn _ (projectionFrameAxis_norm F),
    lemma_6_4_transverse_uniform hμ hd hdn F,
    lemma_6_4_projectionFrame_decomposition hμ hd hdn F⟩

end Ye
