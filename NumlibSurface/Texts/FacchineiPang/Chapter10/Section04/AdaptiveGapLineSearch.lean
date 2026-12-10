/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.AdaptiveLineSearch

/-!
# Adaptive D-gap line search

The infinite-update proof uses a bound on the increase of the D-gap after changing weights.
Armijo descent for the current weights alone does not imply descent for the initial weights.
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {ε ρ p γ : ℝ} {a b c : ℕ → ℝ} {u : ℕ → Bool} {i η : ℕ → ℕ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 10.4.11** of [facchinei2003finite]. The parameters for the next iteration
are adjusted when the merit and the spectral threshold tests pass. -/
abbrev algorithm_10_4_11 (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (ε ρ p γ : ℝ) (a b c : ℕ → ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) (update : ℕ → Bool) : Prop :=
  DGap.AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i update

/-- **Theorem 10.4.12(a)** of [facchinei2003finite]. If the adaptive weights are updated
infinitely often, every accumulation point solves the original variational inequality. -/
theorem theorem_10_4_12_a (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0) (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_11 hg hcv F ε ρ p γ a b c x d i u)
    (hInf : ∃ᶠ k in atTop, u k = true) (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y := by
  have he : inequalityFeasible g = ⋂ j, {v | g j v ≤ 0} := by
    ext v
    simp [inequalityFeasible]
  have hcl : IsClosed (inequalityFeasible g) := by
    rw [he]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hconv : Convex ℝ (inequalityFeasible g) := by
    rw [he]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  exact hrun.isSolution_of_frequently_update hne hcl hconv hF.continuous
    ha hab hc hρ hγ.1.le hInf hη hy

/-- **Theorem 10.4.12(b), first sentence**, of [facchinei2003finite].
With finitely many updates, the eventual weights give the fixed-weight stationarity,
solution, and isolated-limit conclusions of Theorem 10.4.9. -/
theorem theorem_10_4_12_b_global (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hne : (inequalityFeasible g).Nonempty)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0)
    (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    (hrun : algorithm_10_4_11 hg hcv F ε ρ p γ a b c x d i u)
    (hfin : ∀ᶠ k in atTop, u k = false) :
    ∃ N, 0 < a N ∧ a N < b N ∧
      ∀ y : E, (∃ η : ℕ → ℕ, StrictMono η ∧ Tendsto (x ∘ η) atTop (𝓝 y)) →
        gradient (DGap.value (inequalityFeasible g) LinearMap.id F (a N) (b N)) y = 0 ∧
        ((let K := inequalityFeasible g
          let T := RegularizedGap.pairCone K (F y) (bestApprox K (DGap.projectedInput F (b N) y))
            (bestApprox K (DGap.projectedInput F (a N) y))
          ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T →
            inner ℝ (F y) v = 0) →
          IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y) ∧
        ((∃ r > 0, ∀ z, dist z y < r →
          (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) →
          Tendsto x atTop (𝓝 y)) := by
  obtain ⟨N, haN, habN, htail⟩ := hrun.exists_fixedWeight_tail ha hab hc hfin
  refine ⟨N, haN, habN, fun y ⟨η, hη, hy⟩ => ?_⟩
  let tail (k : ℕ) := x (N + k)
  let η' (k : ℕ) := η (k + N) - N
  have hshift (k : ℕ) : N + η' k = η (k + N) := by
    exact Nat.add_sub_of_le ((Nat.le_add_left N k).trans (hη.id_le _))
  have hη' : StrictMono η' := by
    intro j k hjk
    have hlt := hη (Nat.add_lt_add_right hjk N)
    rw [← hshift j, ← hshift k] at hlt
    exact Nat.lt_of_add_lt_add_left hlt
  have hy' : Tendsto (tail ∘ η') atTop (𝓝 y) := by
    refine (hy.comp (tendsto_add_atTop_nat N)).congr fun k => ?_
    simp [tail, hshift]
  refine ⟨DGap.gradient_eq_zero_of_NewtonLineSearch_subseq
    hg hcv hne hF haN habN hρ hp hγ htail hη' hy', fun hcrit =>
      DGap.isSolution_of_NewtonLineSearch_subseq
        hg hcv hne hF haN habN hρ hp hγ htail hη' hy' hcrit, fun hIso => ?_⟩
  obtain ⟨r, hr, hIso⟩ := hIso
  have hIso' : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (tail ∘ σ) atTop (𝓝 z)) → z = y := by
    refine ⟨r, hr, fun z hz ⟨σ, hσ, hlim⟩ => hIso z hz ⟨fun k => N + σ k, ?_, hlim⟩⟩
    exact fun _ _ hlt => Nat.add_lt_add_left (hσ hlt) _
  have hlim := DGap.tendsto_of_isolated_NewtonLineSearch_subseqLimit
    hg hcv hne hF haN habN hρ hp hγ htail hη' hy' hIso'
  exact (tendsto_add_atTop_iff_nat N).mp (by simpa only [tail, Nat.add_comm] using hlim)

end FacchineiPang.Chapter10
