/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin
import Numlib.Analysis.Variational.Nonlinear.Quadratic.UniformQuadraticGalerkin

/-!
# Uniform approximation for compact regular mixed Galerkin branches

A common B-stability constant gives strongly convergent Ritz projections. Normalization by the exact
linear inverse makes the compact-parameter projected theorem applicable. Transporting the result
back gives a $C^1$ family in each fine trial space.
-/

open Filter Set
open scoped Topology ContDiff

namespace NonlinearGalerkin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]
local notation "BilinearForm" => X →L[ℝ] X →L[ℝ] Dual[X]
local notation "Op" => X →L[ℝ] X
local notation "Bil" => X →L[ℝ] X →L[ℝ] X

private theorem isInvertible_dual_of_injective {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : W →L[ℝ] Dual[W]}
    (hL : Function.Injective L) : L.IsInvertible := by
  let e : Module.Dual ℝ W ≃ₗ[ℝ] Dual[W] := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ Dual[W] := e.finiteDimensional
  have hdim : Module.finrank ℝ W = Module.finrank ℝ Dual[W] :=
    Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hdim).mp hL
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

private theorem project_normalized_eq_zero_iff (A : X ≃L[ℝ] Dual[X]) (V : Submodule ℝ X)
    (P : Op) (hmem : ∀ x, P x ∈ V)
    (hform : ∀ x, ∀ v : V, A (P x) v = A x v)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ v : V, γ * ‖v‖ ≤ ‖((A : Form).bilinearComp V.subtypeL V.subtypeL) v‖)
    (f : Dual[X]) : P (A.symm f) = 0 ↔ ∀ v : V, f v = 0 := by
  have hrow (v : V) : A (P (A.symm f)) v = f v :=
    (hform _ v).trans (DFunLike.congr_fun (A.apply_symm_apply f) (v : X))
  constructor
  · intro hf v
    rw [← hrow v, hf, map_zero, zero_apply]
  · intro hf
    let v : V := ⟨P (A.symm f), hmem _⟩
    have hv : ((A : Form).bilinearComp V.subtypeL V.subtypeL) v = 0 := by
      ext w
      exact (hrow w).trans (hf w)
    have hb := hB v
    rw [hv, norm_zero] at hb
    have hzero := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb hγ) (norm_nonneg v))
    exact congrArg Subtype.val hzero

variable [CompleteSpace X]

/-- Uniform B-stability and conforming density give a $C^1$ Galerkin branch on any compact
regular parameter set of a parameterized quadratic weak equation. One threshold and one
uniqueness radius work for the whole parameter set. The derivative restricted to trial tests
is invertible, and the error is bounded by the best approximation in the ambient state norm. -/
theorem exists_bStable_quadraticGalerkin_contDiffOn_of_isCompact
    (A : X ≃L[ℝ] Dual[X]) (D : Form) (B : BilinearForm) (f₀ f₁ : Dual[X])
    {S : Set ℝ} (hS : IsCompact S) {u : ℝ → X} (hu : ContinuousOn u S)
    (hroot : ∀ t ∈ S, parameterizedQuadraticResidual (A : Form) D B f₀ f₁ (t, u t) = 0)
    (hcomp : ∀ t ∈ S, IsCompactOperator (t • (D + (B (u t) + B.flip (u t)))))
    (hInv : ∀ t ∈ S, ((A : Form) + t • (D + (B (u t) + B.flip (u t)))).IsInvertible)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : ∀ x, Tendsto (fun n ↦ Metric.infDist x (V n : Set X)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n, ∀ v : V n, γ * ‖v‖ ≤
      ‖((A : Form).bilinearComp (V n).subtypeL (V n).subtypeL) v‖) :
    ∃ C > 0, ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ y : ℝ → V n,
      ContDiffOn ℝ 1 y S ∧ ∀ t ∈ S,
        (∀ v : V n, parameterizedQuadraticResidual (A : Form) D B f₀ f₁ (t, y t) v = 0) ∧
        ‖(y t : X) - u t‖ < r ∧
        ‖(y t : X) - u t‖ ≤ C * Metric.infDist (u t) (V n : Set X) ∧
        (((A : Form) + t • (D + (B (y t) + B.flip (y t)))).bilinearComp
          (V n).subtypeL (V n).subtypeL).IsInvertible ∧
        ∀ z : V n, ‖(z : X) - u t‖ ≤ r →
          (∀ v : V n, parameterizedQuadraticResidual (A : Form) D B f₀ f₁ (t, z) v = 0) →
          z = y t := by
  let E : Dual[X] →L[ℝ] X := A.symm
  let D' : Op := E.comp D
  let B' : Bil := (ContinuousLinearMap.compL ℝ X Dual[X] X E).comp B
  let F := parameterizedQuadraticResidual (A : Form) D B f₀ f₁
  let F' := parameterizedQuadraticResidual 1 D' B' (E f₀) (E f₁)
  let K (t : ℝ) (x : X) : Form := t • (D + (B x + B.flip x))
  let K' (t : ℝ) (x : X) : Op := t • (D' + (B' x + B'.flip x))
  have hF (t : ℝ) (x : X) : E (F (t, x)) = F' (t, x) := by
    simp only [E, F, F', parameterizedQuadraticResidual, map_sub, map_add, map_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self,
      D', B', ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  have hK (t : ℝ) (x : X) : E.comp (K t x) = K' t x := by
    ext z
    simp only [K, K', D', B', ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, smul_apply, add_apply, map_smul, map_add]
  have hJ (t : ℝ) (x : X) : E.comp ((A : Form) + K t x) = 1 + K' t x := by
    rw [ContinuousLinearMap.comp_add, hK]
    congr 1
    ext z
    exact A.symm_apply_apply z
  have hroot' (t : ℝ) (ht : t ∈ S) : F' (t, u t) = 0 := by
    have hz : F (t, u t) = 0 := hroot t ht
    rw [← hF, hz, map_zero]
  have hcomp' (t : ℝ) (ht : t ∈ S) : IsCompactOperator (K' t (u t)) := by
    rw [← hK]
    exact (hcomp t ht).clm_comp E
  have hInv' (t : ℝ) (ht : t ∈ S) : (1 + K' t (u t) : Op).IsInvertible := by
    obtain ⟨J, hJ'⟩ := hInv t ht
    exact ⟨J.trans A.symm, (congrArg (E.comp ·) hJ').trans (hJ t (u t))⟩
  choose P hP hPV hPn hform using
    fun n ↦ exists_bStable_galerkinProjection (A : Form) (V n) hγ (hB n)
  have hPt (x : X) : Tendsto (fun n ↦ P n x) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (g := fun n ↦ (1 + ‖(A : Form)‖ / γ) * Metric.infDist x (V n : Set X))
      (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro n
      have h := norm_projectionDefect_le_infDist (P n) (hP n) x
      rw [hPV n] at h
      exact h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hPn n)) Metric.infDist_nonneg)
    · simpa only [mul_zero] using (hV x).const_mul (1 + ‖(A : Form)‖ / γ)
  obtain ⟨C, hC, r, hr, N, hN⟩ := exists_projectedQuadratic_contDiffOn_of_isCompact
    D' B' (E f₀) (E f₁) P hP hPt hPn hS hu hroot' hcomp' hInv'
  refine ⟨C, hC, r, hr, N, fun n hn ↦ ?_⟩
  obtain ⟨y, hyReg, hy⟩ := hN n hn
  have hmem (x : X) : P n x ∈ V n := by
    rw [← hPV n]
    exact ⟨x, rfl⟩
  have hfix (v : V n) : P n (v : X) = v := by
    obtain ⟨x, hx⟩ : (v : X) ∈ LinearMap.range (P n : X →ₗ[ℝ] X) := (hPV n).symm ▸ v.property
    rw [← hx]
    exact DFunLike.congr_fun (hP n) x
  let R := (P n).codRestrict (V n) hmem
  let yV := R ∘ y
  have hyV (t : ℝ) (ht : t ∈ S) : (yV t : X) = y t := (hy t ht).1
  have hweak (t : ℝ) (v : V n) :
      projectedQuadraticResidual (P n) D' B' (E f₀) (E f₁) (t, v) = 0 ↔
        ∀ w : V n, F (t, v) w = 0 := by
    rw [← project_normalized_eq_zero_iff A (V n) (P n) hmem (hform n) hγ (hB n)]
    change _ ↔ P n (E (F (t, v))) = 0
    rw [hF]
    simp only [F', parameterizedQuadraticResidual, projectedQuadraticResidual, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, map_sub,
      map_add, map_smul, hfix]
  refine ⟨yV, R.contDiff.comp_contDiffOn hyReg, fun t ht ↦ ?_⟩
  obtain ⟨-, hyRoot, hyNear, hyBest, hyInv, hyUniq⟩ := hy t ht
  refine ⟨(hweak t (yV t)).mp (by simpa only [hyV t ht] using hyRoot),
    (hyV t ht).symm ▸ hyNear, ?_, ?_, ?_⟩
  · simpa only [hyV t ht, hPV n] using hyBest
  · apply isInvertible_dual_of_injective
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hkernel : ∀ w : V n, ((A : Form) + K t (y t)) v w = 0 := by
      intro w
      have hz := DFunLike.congr_fun hv w
      change (((A : Form) + K t (yV t)) v) w = (0 : Dual[V n]) w at hz
      simpa only [hyV t ht, zero_apply] using hz
    have hp := (project_normalized_eq_zero_iff A (V n) (P n) hmem (hform n) hγ (hB n)
      (((A : Form) + K t (y t)) v)).mpr hkernel
    have heq := DFunLike.congr_fun (hJ t (y t)) (v : X)
    change E (((A : Form) + K t (y t)) v) = (v : X) + K' t (y t) v at heq
    rw [show A.symm (((A : Form) + K t (y t)) v) = _ from heq, map_add, hfix] at hp
    have hi : Function.Injective (1 + (P n).comp (K' t (y t)) : Op) := hyInv.injective
    apply Subtype.ext
    apply (injective_iff_map_eq_zero _).mp hi
    exact hp
  · intro z hz hsol
    apply Subtype.ext
    exact (hyUniq z hz ((hweak t z).mpr hsol)).trans (hyV t ht).symm

end NonlinearGalerkin
