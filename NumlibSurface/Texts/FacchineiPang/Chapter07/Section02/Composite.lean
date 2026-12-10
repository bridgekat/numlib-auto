/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Composite
import Numlib.Topology.LocalHomeomorphism
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.Model

/-!
# Composite Newton iteration

Section 7.2.2 of [facchinei2003finite] linearizes only the smooth outer map
of a composite equation. The convergence theorem takes the base Lipschitz
inverse on a chart whose residual image contains a neighborhood of zero.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)

/-- **Equation (7.2.21)** of [facchinei2003finite]. Apply the outer Jacobian
to the exact increment of the inner map. -/
noncomputable abbrev equation_7_2_21 (N : E → H) (J : H → H →L[ℝ] E) :=
  Newton.compositeModel N J

/-- **Algorithm 7.2.19** of [facchinei2003finite]. Use the single partially
linearized model and solve the model equation on the small direction ball. -/
abbrev algorithm_7_2_19 (S : H → E) (N : E → H) (J : H → H →L[ℝ] E) (ε : ℝ) :=
  Newton.IsExactModelTrajectory (S ∘ N) (fun _ x ↦ equation_7_2_21 N J x) ε

/-- **Theorem 7.2.20** of [facchinei2003finite]. A locally invertible base
model with a Lipschitz inverse gives unique local composite Newton trajectories
with superlinear convergence. A locally Lipschitz outer Jacobian gives quadratic
convergence. The base residual image is assumed to contain a neighborhood
of zero, as used by the translated model argument. -/
theorem theorem_7_2_20 {S : H → E} {N : E → H} {J : H → H →L[ℝ] E} {a : E}
    {U : Set E} (hU : U ∈ 𝓝 a) {L : ℝ≥0} (hN : LipschitzOnWith L N U)
    {Ω : Set H} (hΩ : Ω ∈ 𝓝 (N a)) (hS : ∀ y ∈ Ω, HasFDerivAt S (J y) y)
    (hJ : ContinuousOn J Ω) (ha : S (N a) = 0)
    {r s : ℝ} {K : ℝ≥0} (hr : 0 < r) (hs : 0 < s) (hK : 0 < K)
    {U₀ V₀ : Set E} (hbase : Newton.ModelInverseOn (equation_7_2_21 N J a) U₀ V₀ r s K) :
    ∃ εbar > 0, ∀ ε > 0, ε ≤ εbar → ∃ δ > 0, ∀ x₀ ∈ ball a δ,
      (∃! x, algorithm_7_2_19 S N J ε x₀ x) ∧
      (∀ x, algorithm_7_2_19 S N J ε x₀ x → ConvergesSuperlinearly x a ∧
        ((∃ V ∈ 𝓝 (N a), ∃ C : ℝ≥0, LipschitzOnWith C J V) → ConvergesWithOrder x a 2)) := by
  let G := S ∘ N
  let A (x : E) : Set (E → E) := {equation_7_2_21 N J x}
  obtain ⟨hApprox, hLip⟩ := Newton.approximationAt_compositeModel hU hN hΩ hS hJ
  obtain ⟨W, hW, C, hC⟩ := hLip
  have hG : ContinuousAt G a := hC.continuousOn.continuousAt hW
  obtain ⟨εbar, hεbar, hreg⟩ := Newton.nonsingularAt_compositeModel
    hU hN hΩ hJ hApprox hG hr hs hK hbase
  have hscheme : definition_7_2_2_nonsingular G A a εbar (K + K) :=
    ⟨⟨⟨W, hW, C, hC⟩, hApprox⟩, hεbar, add_pos hK hK, hreg⟩
  refine ⟨εbar, hεbar, fun ε hε hερ ↦ ?_⟩
  obtain ⟨δ, hδ, hconv, huniq⟩ := theorem_7_2_5 (show G a = 0 from ha) hscheme hε hερ
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ⟨huniq (fun _ y ↦ equation_7_2_21 N J y) (by simp [A]) x₀ hx₀,
    fun x hx ↦ ?_⟩⟩
  have htraj : algorithm_7_2_4 G A ε x₀ x := by
    refine ⟨hx.1, fun k ↦ ?_⟩
    obtain ⟨d, hd, he, hstep⟩ := hx.2 k
    refine ⟨equation_7_2_21 N J (x k), mem_singleton _, d, ⟨hd, ?_⟩, hstep⟩
    rw [show G (x k) + equation_7_2_21 N J (x k) d = 0 from he]
    simp
  have hrate := (hconv x₀ hx₀).2 x htraj
  refine ⟨hrate.1, ?_⟩
  rintro ⟨V, hV, C', hC'⟩
  exact hrate.2 ⟨⟨W, hW, C, hC⟩, Newton.strongApproximationAt_compositeModel hU hN hΩ hS hV hC'⟩

/-- **Theorem 7.2.20** of [facchinei2003finite], stated using a locally
Lipschitz homeomorphism onto its image. The open-image property of the
base model supplies the residual neighborhood for its inverse. -/
theorem theorem_7_2_20_of_open_image {S : H → E} {N : E → H} {J : H → H →L[ℝ] E} {a : E}
    {U : Set E} (hU : U ∈ 𝓝 a) {L : ℝ≥0} (hN : LipschitzOnWith L N U)
    {Ω : Set H} (hΩ : Ω ∈ 𝓝 (N a)) (hS : ∀ y ∈ Ω, HasFDerivAt S (J y) y)
    (hJ : ContinuousOn J Ω) (ha : S (N a) = 0)
    (hbase : IsLocallyLipschitzHomeomorphAtOn univ (equation_7_2_21 N J a) 0)
    (hopen : ∀ W : Set E, IsOpen W → InjOn (equation_7_2_21 N J a) W →
      IsOpen (equation_7_2_21 N J a '' W)) :
    ∃ εbar > 0, ∀ ε > 0, ε ≤ εbar → ∃ δ > 0, ∀ x₀ ∈ ball a δ,
      (∃! x, algorithm_7_2_19 S N J ε x₀ x) ∧
      (∀ x, algorithm_7_2_19 S N J ε x₀ x → ConvergesSuperlinearly x a ∧
        ((∃ V ∈ 𝓝 (N a), ∃ C : ℝ≥0, LipschitzOnWith C J V) → ConvergesWithOrder x a 2)) := by
  let M := equation_7_2_21 N J a
  obtain ⟨W, _, hW, h0W, C, K, hC, hK⟩ := hbase
  have hinj : InjOn M W := by
    intro x hx y hy he
    exact congrArg Subtype.val
      (hK.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  have hV : IsOpen (M '' W) := hopen W hW hinj
  have h0V : (0 : E) ∈ M '' W := ⟨0, h0W, Newton.compositeModel_zero _ _ _⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  have hK' : AntilipschitzWith (K + 1) (fun d : W ↦ M d) :=
    AntilipschitzWith.of_le_mul_dist fun d e ↦
      (hK.le_mul_dist d e).trans (mul_le_mul_of_nonneg_right (by
        change (K : ℝ) ≤ (K : ℝ) + 1
        linarith) dist_nonneg)
  have hchart : Newton.ModelInverseOn M W (M '' W) r s (K + 1) :=
    ⟨hrW, hsV, ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, ⟨C, hC⟩, hK'⟩
  exact theorem_7_2_20 hU hN hΩ hS hJ ha hr hs (by positivity) hchart

end FacchineiPang.Chapter07
