import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessProbability
import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousPhaseOne

/-!
# Ye, §6.2.2. High-probability decision of Gaussian inhomogeneous feasibility
-/

open Filter Matrix MeasureTheory

namespace Ye

/-- The weak homogeneous feasibility test decides the original Gaussian problem almost surely.
General position guarantees a strictly positive kernel vector in the feasible case. -/
theorem gaussianInhomogeneousFeasibility_iff_homogeneous_ae {m n : ℕ} (hmn : m ≤ n + 1) :
    ∀ᵐ H ∂gaussianColumnMatrixLaw (Fin m) (Fin (n + 1)),
      (∃ x, (inhomogeneousData H).1 *ᵥ x = (inhomogeneousData H).2 ∧ 0 ≤ x) ↔
        homogeneousLinearFeasibility H := by
  filter_upwards [theorem_6_13 (m := Fin m) (n := Fin (n + 1)) (by simpa using hmn)] with H hH
  rw [inhomogeneousFeasibility_iff_positiveHomogeneousScale,
    inhomogeneousAugmentedMatrix_inhomogeneousData]
  constructor
  · rintro ⟨u, hu, hu₀, hl⟩
    refine ⟨u, hu, hu₀, ?_⟩
    rintro rfl
    exact (lt_irrefl (0 : ℝ)) hl
  · intro hf
    rcases hH with ⟨⟨u, hu, hp⟩, _⟩ | ⟨_, hn⟩
    · exact ⟨u, hu, fun i ↦ (hp i).le, hp (Fin.last n)⟩
    · exact (hn hf).elim

/-- **Corollary 6.17** of [ye1997interior], with an explicit finite-dimensional probability.
When `(A,-b)` is standard Gaussian, Phase I recovers an exact certificate for `Ax = b`,
`x ≥ 0`, within the same budget as the homogeneous problem. -/
theorem corollary_6_17_prob_ge {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n + 1) :
    1 - (2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 ≤
      (gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))).real
        {H | InhomogeneousPhaseOneSuccess H 2 (gaussianPhaseOneIterationBound n)} :=
  (gaussianPhaseOneSuccess_prob_ge hn hmn).trans
    (gaussianInhomogeneousPhaseOne_success_ge 2 (gaussianPhaseOneIterationBound n))

/-- **Corollary 6.17** of [ye1997interior]. The Gaussian inhomogeneous feasibility problem
is decided with high probability within the explicit square-root-times-logarithm budget. -/
theorem corollary_6_17 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n + 1) :
    (∀ n, 1 ≤ n → (gaussianPhaseOneIterationBound n : ℝ) ≤
      42 * Real.sqrt ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ∧
      withHighProbability (fun n ↦ gaussianColumnMatrixLaw (Fin (m n)) (Fin (n + 1)))
        (fun n ↦ {H | InhomogeneousPhaseOneSuccess H 2 (gaussianPhaseOneIterationBound n)}) := by
  refine ⟨fun _ hn ↦ gaussianPhaseOneIterationBound_le hn, ?_⟩
  simpa only [GaussianPhaseOneSuccess, inhomogeneousPhaseOneSuccess_iff_homogeneous] using
    theorem_6_16 m hm

end Ye
