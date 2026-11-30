/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin

/-!
# Galerkin approximation with stabilization

A stable discrete form gives a unique Galerkin solution for a continuous
load. The error is controlled by the best approximation in a trial space
where the stabilization vanishes. The corresponding quadratic estimate
transports through isometric embeddings of the discrete spaces.
-/

open Filter
open scoped Topology

namespace NonlinearGalerkin

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A stable finite-dimensional linear Galerkin problem has a unique
solution for the load induced by a continuous solution. If the stabilization
vanishes on a subspace, its best approximation error controls the error. -/
theorem existsUnique_stabilized_linearGalerkin
    (A : X →L[ℝ] X →L[ℝ] ℝ) (V W : Submodule ℝ X) [FiniteDimensional ℝ V]
    (hWV : W ≤ V) (C : V →L[ℝ] V →L[ℝ] ℝ)
    (hC : ∀ w : V, (w : X) ∈ W → C w = 0) {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ v : V, γ * ‖v‖ ≤ ‖(A.bilinearComp V.subtypeL V.subtypeL - C) v‖)
    (x : X) :
    ∃ z : V, (∀ v : V, A z v - C z v = A x v) ∧
      ‖(z : X) - x‖ ≤ (1 + ‖A‖ / γ) * Metric.infDist x (W : Set X) ∧
      ∀ y : V, (∀ v : V, A y v - C y v = A x v) → y = z := by
  let B := A.bilinearComp V.subtypeL V.subtypeL - C
  obtain ⟨P, hm, hP, hrow⟩ := exists_bStable_galerkinMap A V B hγ hB
  have hEq (y z : V) (hyz : ∀ w : V, B y w = B z w) : y = z := by
    have he : B (y - z) = 0 := by
      ext w
      rw [map_sub, sub_apply, hyz, sub_self, zero_apply]
    have h := hB (y - z)
    change γ * ‖y - z‖ ≤ ‖B (y - z)‖ at h
    rw [he, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hγ))
  have hFixed (w : W) : P w = w := by
    have heq : (⟨P w, hm w⟩ : V) = ⟨w, hWV w.property⟩ := by
      apply hEq
      intro t
      rw [hrow]
      change A w t = A w t - C ⟨w, hWV w.property⟩ t
      rw [hC _ w.property, zero_apply, sub_zero]
    exact congrArg Subtype.val heq
  refine ⟨⟨P x, hm x⟩, hrow x, ?_, ?_⟩
  · exact (norm_mapDefect_le_infDist_of_fixed P W hFixed x).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hP) Metric.infDist_nonneg)
  · intro y hy
    apply hEq
    intro t
    rw [hrow]
    exact hy t

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bilinear form transported by an isometric equivalence has exactly
the same lower bound on its operator row norms. -/
theorem bilinearMap_isometry_bStable (e : Y ≃ₗᵢ[ℝ] X)
    (A : X →L[ℝ] X →L[ℝ] ℝ) (B : Y →L[ℝ] Y →L[ℝ] ℝ)
    (h : ∀ y z, A (e y) (e z) = B y z) {γ : ℝ}
    (hB : ∀ y, γ * ‖y‖ ≤ ‖B y‖) (x : X) : γ * ‖x‖ ≤ ‖A x‖ := by
  obtain ⟨y, rfl⟩ := e.surjective x
  calc
    _ = γ * ‖y‖ := congrArg (γ * ·) (e.norm_map y)
    _ ≤ ‖B y‖ := hB y
    _ ≤ _ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [← h]
      exact ((A (e y)).le_opNorm (e z)).trans_eq
        (congrArg (‖A (e y)‖ * ·) (e.norm_map z))

/-- The linear stabilized Galerkin error estimate for a separately
represented trial space with an isometric embedding. -/
theorem existsUnique_stabilized_linearGalerkin_isometric
    [FiniteDimensional ℝ Y] (i : Y →ₗᵢ[ℝ] X) (A C : X →L[ℝ] X →L[ℝ] ℝ)
    (W : Submodule ℝ X) (hW : W ≤ i.toLinearMap.range)
    (hC : ∀ w : W, C w = 0) {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y, γ * ‖y‖ ≤ ‖((A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖)
    (x : X) :
    ∃ y : Y, (∀ z : Y, A (i y) (i z) - C (i y) (i z) = A x (i z)) ∧
      ‖i y - x‖ ≤ (1 + ‖A‖ / γ) * Metric.infDist x (W : Set X) ∧
      ∀ w : Y, (∀ z : Y, A (i w) (i z) - C (i w) (i z) = A x (i z)) → w = y := by
  let V := i.toLinearMap.range
  let e := i.equivRange
  let : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  let c := C.bilinearComp V.subtypeL V.subtypeL
  let B := A.bilinearComp V.subtypeL V.subtypeL - c
  have hc (w : V) (hw : (w : X) ∈ W) : c w = 0 := by
    ext z
    exact DFunLike.congr_fun (hC ⟨w, hw⟩) (z : X)
  have hb (v : V) : γ * ‖v‖ ≤ ‖B v‖ :=
    bilinearMap_isometry_bStable e B _ (by intros; rfl) hB v
  obtain ⟨v, hv, herr, hu⟩ := existsUnique_stabilized_linearGalerkin A V W hW c hc hγ hb x
  obtain ⟨y, rfl⟩ := e.surjective v
  refine ⟨y, fun z => hv (e z), herr, ?_⟩
  intro w hw
  apply e.injective
  apply hu
  intro z
  obtain ⟨t, rfl⟩ := e.surjective z
  exact hw t

local notation "Dual[" Z "]" => Z →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]

/-- The stabilized quadratic approximation estimate on finite-dimensional
spaces represented by isometric embeddings. -/
theorem existsUnique_stabilized_quadraticGalerkin_isometric [CompleteSpace X]
    (S : X ≃L[ℝ] Dual[X]) (N : X →L[ℝ] X →L[ℝ] Dual[X]) (D : Form)
    {x₀ : X} {f : Dual[X]} (heq : S x₀ + (D x₀ + N x₀ x₀) = f)
    (hK : IsCompactOperator (D + (N x₀ + N.flip x₀)))
    (hJ : ((S : Form) + (D + (N x₀ + N.flip x₀))).IsInvertible)
    (Y : ℕ → Type*) [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, FiniteDimensional ℝ (Y n)] (i : ∀ n, Y n →ₗᵢ[ℝ] X)
    (W : ℕ → Submodule ℝ X) (hWV : ∀ n, W n ≤ (i n).toLinearMap.range)
    (hW : ∀ x, Tendsto (fun n => Metric.infDist x (W n : Set X)) atTop (𝓝 0))
    (C : ℕ → Form) (hC : ∀ n (w : W n), C n w = 0) {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n (y : Y n), γ * ‖y‖ ≤
      ‖(((S : Form) - C n).bilinearComp
        (i n).toContinuousLinearMap (i n).toContinuousLinearMap) y‖) :
    ∃ K > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ y : Y n,
      let row := fun (y z : Y n) =>
        S (i n y) (i n z) - C n (i n y) (i n z) +
          (D (i n y) (i n z) + N (i n y) (i n y) (i n z)) = f (i n z)
      (∀ z, row y z) ∧
      ‖i n y - x₀‖ ≤ K * Metric.infDist x₀ (W n : Set X) ∧
      ‖i n y - x₀‖ ≤ r ∧
      (∀ z : Y n, ‖i n z - x₀‖ ≤ r → (∀ t, row z t) → z = y) ∧
      ∀ z : Y n, (∀ t : Y n,
        S (i n z) (i n t) - C n (i n z) (i n t) +
          (D (i n z) (i n t) + (N (i n y) (i n z) (i n t) + N (i n z) (i n y) (i n t))) = 0) →
        z = 0 := by
  let V (n : ℕ) := (i n).toLinearMap.range
  let e (n : ℕ) := (i n).equivRange
  let : ∀ n, FiniteDimensional ℝ (V n) := fun n => (e n).toLinearEquiv.finiteDimensional
  let C' (n : ℕ) := (C n).bilinearComp (V n).subtypeL (V n).subtypeL
  have hC' (n : ℕ) (w : V n) (hw : (w : X) ∈ W n) : C' n w = 0 := by
    ext v
    exact DFunLike.congr_fun (hC n ⟨w, hw⟩) (v : X)
  let A' (n : ℕ) := (S : Form).bilinearComp (V n).subtypeL (V n).subtypeL - C' n
  have hB' (n : ℕ) (v : V n) : γ * ‖v‖ ≤ ‖A' n v‖ :=
    bilinearMap_isometry_bStable (e n) (A' n) _ (by intros; rfl) (hB n) v
  obtain ⟨K, hK, r, hr, hsol⟩ := existsUnique_stabilized_quadraticGalerkin_withLinearPart
    S N D heq hK hJ V W hWV hW C' hC' hγ hB'
  refine ⟨K, hK, r, hr, ?_⟩
  filter_upwards [hsol] with n hn
  obtain ⟨y, hy, herr, hball, hloc, huniq⟩ := hn
  obtain ⟨z, rfl⟩ := (e n).surjective y
  refine ⟨z, fun t => hy (e n t), herr, hball, ?_, ?_⟩
  · intro w hw hweak
    apply (e n).injective
    apply hloc (e n w) hw
    intro v
    obtain ⟨t, rfl⟩ := (e n).surjective v
    exact hweak t
  · intro w hw
    apply (e n).injective
    rw [map_zero]
    apply huniq (e n w)
    intro v
    obtain ⟨t, rfl⟩ := (e n).surjective v
    exact hw t

end
end NonlinearGalerkin
