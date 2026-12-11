/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.ModelConvergence
import Numlib.Nonlinear.Newton.VariationalError
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section03.JosephyModel

/-!
# Local convergence of exact and inexact Josephy iterations
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Stable solvability of the affine VI on arbitrarily small balls.
This records the local existence clause of Definition 5.3.1 used by
the Josephy convergence theorems. -/
def HasLocalizedVIFieldPerturbationExistence (K : Set E) (A : E → E) (a : E) : Prop :=
  ∀ R > (0 : ℝ), ∃ r ∈ Ioo 0 R, ∃ τ > (0 : ℝ),
    ∀ G, VIFieldPerturbationWithin K A a r τ G →
      ∃ y ∈ ball a r, IsVariationalInequalitySolution G 0 0 K y

private theorem isVariationalInequalitySolution_linearizedField_self_iff
    {K : Set E} {F : E → E} {x : E} :
    IsVariationalInequalitySolution (DGap.linearizedField F x) 0 0 K x ↔
      IsVariationalInequalitySolution F 0 0 K x := by
  simp only [isVariationalInequalitySolution_zero_zero_iff, DGap.linearizedField,
    sub_self, map_zero, add_zero]

set_option maxHeartbeats 1000000 in
-- This proof constructs the trajectories and keeps the uniform constants for all three rates.
/-- **Theorem 7.3.8** of [facchinei2003finite]. Local solvability and
semistability of the affine VI yield exact steps and convergence of all
inexact trajectories that stay in the convergence neighborhood. -/
theorem theorem_7_3_8 {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiffAt ℝ 1 F a)
    (ha : IsVISemistableSolution K (DGap.linearizedField F a) a)
    (hExist : HasLocalizedVIFieldPerturbationExistence K (DGap.linearizedField F a) a) :
    ∃ ηmax > (0 : ℝ), ∀ (η : ℕ → ℝ), (∀ k, 0 ≤ η k) → (∀ k, η k ≤ ηmax) →
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ ball a δ,
        (∃ x, algorithm_7_3_1 K F ε x₀ x ∧ ∀ k, x k ∈ ball a δ) ∧
        (∃ x, algorithm_7_3_7 K F ε η x₀ x ∧ ∀ k, x k ∈ ball a δ) ∧
        (∀ x, algorithm_7_3_7 K F ε η x₀ x → (∀ k, x k ∈ ball a δ) →
          (∀ k, ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖) ∧
          Tendsto x atTop (𝓝 a) ∧
          (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
          ((∃ U ∈ 𝓝 a, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ F) U) →
            (∃ B > (0 : ℝ), ∀ k, η k ≤ B * ‖variationalInequalityNaturalMap K F (x k)‖) →
              ConvergesWithOrder x a 2)) := by
  have haF := isVariationalInequalitySolution_linearizedField_self_iff.mp ha.1
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp haF).1⟩
  obtain ⟨c, hc, R, hR, hStep⟩ := Newton.eventually_norm_sub_le_linearizedVI_residual hK hconv hF ha
  obtain ⟨B, hB, hResidual⟩ := Newton.eventually_norm_naturalMap_le_norm_sub hK hconv hF haF
  obtain ⟨r, hr, τ, hτ, hSol⟩ := hExist R hR
  let ηmax := (4 * c * B)⁻¹
  let β := (4 * c)⁻¹
  have hηmax : 0 < ηmax := by dsimp only [ηmax]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβeq : c * β = 1 / 4 := by
    dsimp only [β]
    field_simp
  have hηeq : c * (ηmax * B) = 1 / 4 := by
    dsimp only [ηmax]
    field_simp
  refine ⟨ηmax, hηmax, fun η hη hηUpper ε hε => ?_⟩
  have hRnear : ∀ᶠ u in 𝓝 a, u ∈ ball a R := ball_mem_nhds a hR
  have hPert := Newton.eventually_VIFieldPerturbationWithin_linearizedField
    (K := K) hF hr.1 hτ
  obtain ⟨s, hs, hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hStep.and (hResidual.and (hPert.and
      ((Newton.eventually_norm_linearizedField_anchor_le hF hβ).and hRnear))))
  let δ := min s (ε / 2)
  have hδ : 0 < δ := lt_min hs (half_pos hε)
  have hδs : δ ≤ s := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hLoc (u : E) (hu : u ∈ ball a δ) := hNear u (ball_subset_ball hδs hu)
  have hNext (u : E) (hu : u ∈ ball a δ) :
      ∃ y ∈ ball a δ,
        (IsVariationalInequalitySolution F 0 0 K u ∧ y = u) ∨
        (¬ IsVariationalInequalitySolution F 0 0 K u ∧ y ∈ ball u ε ∧
          IsVariationalInequalitySolution (DGap.linearizedField F u) 0 0 K y) := by
    by_cases hu0 : IsVariationalInequalitySolution F 0 0 K u
    · exact ⟨u, hu, Or.inl ⟨hu0, rfl⟩⟩
    obtain ⟨hyStep, _, hpert, hanchor, _⟩ := hLoc u hu
    obtain ⟨y, hy, hySol⟩ := hSol _ hpert
    have hyR : y ∈ ball a R := ball_subset_ball hr.2.le hy
    have hyTop := hyStep y hyR
    rw [(isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hySol,
      norm_zero, zero_add] at hyTop
    have hySmall : ‖y - a‖ ≤ (1 / 4) * ‖u - a‖ := by
      calc
        _ ≤ c * ‖DGap.linearizedField F u a - F a‖ := hyTop
        _ ≤ c * (β * ‖u - a‖) := mul_le_mul_of_nonneg_left hanchor hc.le
        _ = _ := by rw [← mul_assoc, hβeq]
    have huδ : ‖u - a‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hu
    have hyδ : ‖y - a‖ < δ := hySmall.trans_lt (by linarith [norm_nonneg (u - a)])
    have hyε : ‖y - u‖ < ε := by
      have hm : ‖y - u‖ ≤ ‖y - a‖ + ‖u - a‖ := by
        rw [← sub_sub_sub_cancel_right y u a]
        exact norm_sub_le _ _
      linarith only [hm, hyδ, huδ, hδε]
    exact ⟨y, mem_ball.mpr (by rwa [dist_eq_norm]), Or.inr ⟨hu0,
      mem_ball.mpr (by rwa [dist_eq_norm]), hySol⟩⟩
  refine ⟨δ, hδ, fun x₀ hx₀ => ?_⟩
  have hRun : ∃ x, algorithm_7_3_1 K F ε x₀ x ∧ ∀ k, x k ∈ ball a δ := by
    let Step (_ : ℕ) (u y : E) : Prop :=
      (IsVariationalInequalitySolution F 0 0 K u ∧ y = u) ∨
      (¬ IsVariationalInequalitySolution F 0 0 K u ∧ y ∈ ball u ε ∧
        IsVariationalInequalitySolution (DGap.linearizedField F u) 0 0 K y)
    obtain ⟨x, hx₀', hx, hStep⟩ := Newton.exists_trajectory (R := Step) hx₀ (fun _ => hNext)
    exact ⟨x, ⟨hx₀', hStep⟩, hx⟩
  refine ⟨hRun, ?_, ?_⟩
  · obtain ⟨x, hEx, hx⟩ := hRun
    refine ⟨x, ⟨hEx.1, hη, fun k => ?_⟩, hx⟩
    rcases hEx.2 k with hstop | ⟨hnot, hball, hVI⟩
    · exact Or.inl hstop
    · refine Or.inr ⟨hnot, hball, ?_⟩
      rw [(isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hVI, norm_zero]
      exact mul_nonneg (hη k) (norm_nonneg _)
  · intro x hAlgo hx
    have hEstimate (k : ℕ) :
        ‖x (k + 1) - a‖ ≤ c * (η k * ‖variationalInequalityNaturalMap K F (x k)‖ +
          ‖DGap.linearizedField F (x k) a - F a‖) := by
      obtain ⟨hE, _, _, _, _⟩ := hLoc (x k) (hx k)
      have hNextR := (hLoc (x (k + 1)) (hx (k + 1))).2.2.2.2
      have hForce : ‖variationalInequalityNaturalMap K (DGap.linearizedField F (x k))
          (x (k + 1))‖ ≤ η k * ‖variationalInequalityNaturalMap K F (x k)‖ := by
        rcases hAlgo.2.2 k with ⟨hs, he⟩ | ⟨_, _, h⟩
        · rw [he, (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp
            (isVariationalInequalitySolution_linearizedField_self_iff.mpr hs), norm_zero]
          exact mul_nonneg (hη k) (norm_nonneg _)
        · exact h
      exact (hE _ hNextR).trans (mul_le_mul_of_nonneg_left (add_le_add hForce le_rfl) hc.le)
    have hLinear (k : ℕ) : ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖ := by
      obtain ⟨_, hRes, _, hAnc, _⟩ := hLoc (x k) (hx k)
      have hterm := (mul_le_mul_of_nonneg_right (hηUpper k)
        (norm_nonneg (variationalInequalityNaturalMap K F (x k)))).trans
          (mul_le_mul_of_nonneg_left hRes hηmax.le)
      have h := (hEstimate k).trans
        (mul_le_mul_of_nonneg_left (add_le_add hterm hAnc) hc.le)
      calc
        _ ≤ c * (ηmax * (B * ‖x k - a‖) + β * ‖x k - a‖) := h
        _ = (c * (ηmax * B) + c * β) * ‖x k - a‖ := by ring
        _ = _ := by rw [hβeq, hηeq]; ring
    have hlim := tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
      (Eventually.of_forall hLinear)
    refine ⟨hLinear, hlim, ?_, ?_⟩
    · intro hηlim
      let ω (k : ℕ) := ‖DGap.linearizedField F (x k) a - F a‖ / ‖x k - a‖
      have hω : Tendsto ω atTop (𝓝 0) :=
        (Newton.tendsto_linearizedField_anchor_ratio hF).comp hlim
      refine ⟨fun k => c * (η k * B + ω k), ?_, fun k => ?_⟩
      · simpa only [zero_mul, zero_add, mul_zero] using
          (((hηlim.mul_const B).add hω).const_mul c)
      have hωeq : ω k * ‖x k - a‖ = ‖DGap.linearizedField F (x k) a - F a‖ := by
        by_cases he : x k = a
        · simp [ω, he, DGap.linearizedField]
        · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
      have hRes := (hLoc (x k) (hx k)).2.1
      calc
        _ ≤ c * (η k * ‖variationalInequalityNaturalMap K F (x k)‖ +
            ‖DGap.linearizedField F (x k) a - F a‖) := hEstimate k
        _ ≤ c * (η k * (B * ‖x k - a‖) +
            ‖DGap.linearizedField F (x k) a - F a‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hRes (hη k)) le_rfl) hc.le
        _ = _ := by rw [← hωeq]; ring
    · rintro ⟨U, hU, L, hL⟩ ⟨B', hB', hForcing⟩
      refine ⟨hlim, c * (B' * B ^ 2 + L / 2) + 1, by positivity, ?_⟩
      filter_upwards [hlim.eventually
        (Newton.eventually_norm_linearizedField_anchor_quadratic_le hF hU hL)] with k hk
      have hR := (hLoc (x k) (hx k)).2.1
      have hFor := mul_le_mul_of_nonneg_right (hForcing k)
        (norm_nonneg (variationalInequalityNaturalMap K F (x k)))
      have hsq := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hR 2) hB'.le
      rw [Real.rpow_two]
      have hz := hEstimate k
      nlinarith only [hz, mul_le_mul_of_nonneg_left hFor hc.le,
        mul_le_mul_of_nonneg_left hsq hc.le, mul_le_mul_of_nonneg_left hk hc.le,
        sq_nonneg ‖x k - a‖]

/-- **Theorem 7.3.5** of [facchinei2003finite]. Exact Josephy iterations
admit local trajectories and converge superlinearly. A locally Lipschitz
Jacobian gives quadratic convergence. -/
theorem theorem_7_3_5 {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiffAt ℝ 1 F a)
    (ha : IsVISemistableSolution K (DGap.linearizedField F a) a)
    (hExist : HasLocalizedVIFieldPerturbationExistence K (DGap.linearizedField F a) a) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ ball a δ,
      (∃ x, algorithm_7_3_1 K F ε x₀ x ∧ ∀ k, x k ∈ ball a δ) ∧
      (∀ x, algorithm_7_3_1 K F ε x₀ x → (∀ k, x k ∈ ball a δ) →
        ConvergesSuperlinearly x a ∧
        ((∃ U ∈ 𝓝 a, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ F) U) →
          ConvergesWithOrder x a 2)) := by
  obtain ⟨ηmax, hηmax, h⟩ := theorem_7_3_8 hK hconv hF ha hExist
  intro ε hε
  obtain ⟨δ, hδ, hRun⟩ := h (fun _ => 0) (fun _ => le_rfl) (fun _ => hηmax.le) ε hε
  refine ⟨δ, hδ, fun x₀ hx₀ => ⟨(hRun x₀ hx₀).1, ?_⟩⟩
  intro x hExact hx
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha.1).1⟩
  have hInexact : algorithm_7_3_7 K F ε (fun _ => 0) x₀ x := by
    refine ⟨hExact.1, fun _ => le_rfl, fun k => ?_⟩
    rcases hExact.2 k with hstop | ⟨hn, hball, hVI⟩
    · exact Or.inl hstop
    · refine Or.inr ⟨hn, hball, ?_⟩
      rw [(isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hVI, norm_zero]
      simp only [zero_mul, le_refl]
  obtain ⟨_, _, hSuper, hQuad⟩ := (hRun x₀ hx₀).2.2 x hInexact hx
  exact ⟨hSuper tendsto_const_nhds, fun hLip => hQuad hLip ⟨1, zero_lt_one,
    fun k => mul_nonneg zero_le_one (norm_nonneg _)⟩⟩

end FacchineiPang.Chapter07
