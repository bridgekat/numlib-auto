/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.NonlinearGalerkin

/-!
# B-stable Galerkin approximation of quadratic problems

A uniformly B-stable Galerkin restriction defines a bounded Ritz
projection. Normalizing the weak equations by the invertible linear
form turns these projections into the trial projections of the local
nonlinear approximation argument in Theorem 8.2 of [elman2014finite].
At a fixed nonsingular solution this gives a nearby quasi-optimal
solution with an injective discrete mixed Jacobian.
-/

open Filter
open scoped Topology

namespace NonlinearGalerkin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]

/-- A finite-dimensional B-stable Galerkin restriction of a bounded bilinear
form defines a bounded projection onto its trial subspace. The projection
preserves the original form on trial tests and has norm at most the form
norm divided by the discrete stability constant. -/
theorem exists_bStable_galerkinProjection (A : Form) (V : Submodule ℝ X)
    [FiniteDimensional ℝ V] {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ v : V, γ * ‖v‖ ≤ ‖(A.bilinearComp V.subtypeL V.subtypeL) v‖) :
    ∃ P : X →L[ℝ] X, IsIdempotentElem P ∧
      LinearMap.range (P : X →ₗ[ℝ] X) = V ∧ ‖P‖ ≤ ‖A‖ / γ ∧
      ∀ x : X, ∀ v : V, A (P x) v = A x v := by
  let Ah := A.bilinearComp V.subtypeL V.subtypeL
  have hi : Function.Injective Ah := by
    intro x y hxy
    have hh := hB (x - y)
    change γ * ‖x - y‖ ≤ ‖Ah (x - y)‖ at hh
    rw [map_sub, hxy, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hγ))
  let equiv : Module.Dual ℝ V ≃ₗ[ℝ] Dual[V] := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ Dual[V] := equiv.finiteDimensional
  have hdim : Module.finrank ℝ V = Module.finrank ℝ Dual[V] :=
    Subspace.dual_finrank_eq.symm.trans equiv.finrank_eq
  have hs : Function.Surjective Ah :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ah.toLinearMap) hdim).mp hi
  let J := ContinuousLinearEquiv.ofBijective Ah (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  let restrict := (ContinuousLinearMap.compL ℝ V X ℝ).flip V.subtypeL
  let rhs := restrict.comp A
  let P := V.subtypeL.comp ((J.symm : Dual[V] →L[ℝ] V).comp rhs)
  have hsolve (x : X) : Ah (J.symm (rhs x)) = rhs x := J.apply_symm_apply _
  have hform (x : X) (v : V) : A (P x) v = A x v := DFunLike.congr_fun (hsolve x) v
  have hId (v : V) : P v = v := by
    change ((J.symm (rhs v) : V) : X) = v
    apply congrArg Subtype.val
    apply J.injective
    rw [J.apply_symm_apply]
    rfl
  refine ⟨P, ?_, ?_, ?_, hform⟩
  · ext x
    exact hId (J.symm (rhs x))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (J.symm (rhs y)).property
    · intro hx
      exact ⟨x, hId ⟨x, hx⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound P (div_nonneg (norm_nonneg _) hγ.le)
    intro x
    have hR : ‖rhs x‖ ≤ ‖A‖ * ‖x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro v
      change ‖A x (v : X)‖ ≤ _
      simpa only [Submodule.norm_coe] using A.le_opNorm₂ x (v : X)
    change ‖J.symm (rhs x)‖ ≤ (‖A‖ / γ) * ‖x‖
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
    have h := hB (J.symm (rhs x))
    change γ * ‖J.symm (rhs x)‖ ≤ ‖Ah (J.symm (rhs x))‖ at h
    exact h.trans (by rwa [hsolve])

private theorem projected_iff_weak {A : Form} {V : Submodule ℝ X} {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ v : V, γ * ‖v‖ ≤ ‖(A.bilinearComp V.subtypeL V.subtypeL) v‖)
    {P : X →L[ℝ] X} (hPV : LinearMap.range (P : X →ₗ[ℝ] X) = V)
    (hform : ∀ x, ∀ v : V, A (P x) v = A x v)
    {x : X} (hx : x ∈ V) (y f : X) :
    x + P y = P f ↔ ∀ v : V, A x v + A y v = A f v := by
  constructor
  · intro h v
    rw [← hform y v, ← hform f v, ← add_apply, ← map_add, h]
  · intro h
    have hmem (z : X) : P z ∈ V := by
      rw [← hPV]
      exact ⟨z, rfl⟩
    let d : V := ⟨x + P y - P f, V.sub_mem (V.add_mem hx (hmem y)) (hmem f)⟩
    have he : (A.bilinearComp V.subtypeL V.subtypeL) d = 0 := by
      ext v
      change A (x + P y - P f) v = 0
      simp only [map_sub, map_add, sub_apply, add_apply, hform, h, sub_self]
    have hnorm := hB d
    rw [he, norm_zero] at hnorm
    have hzero : d = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hnorm hγ)
    exact sub_eq_zero.mp (congrArg Subtype.val hzero)

variable [CompleteSpace X]

/-- A B-stable conforming sequence gives local, quasi-optimal Galerkin
approximation for linear and quadratic perturbations of an invertible mixed
form at a fixed nonsingular solution. The trial ranges must approximate all
states, and the derivative of the perturbation must be compact. -/
theorem existsUnique_bStable_quadraticGalerkin_withLinearPart
    (S : X ≃L[ℝ] Dual[X]) (N : X →L[ℝ] X →L[ℝ] Dual[X]) (D : Form)
    {x₀ : X} {f : Dual[X]} (heq : S x₀ + (D x₀ + N x₀ x₀) = f)
    (hK : IsCompactOperator (D + (N x₀ + N.flip x₀)))
    (hJ : ((S : Form) + (D + (N x₀ + N.flip x₀))).IsInvertible)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : ∀ x, Tendsto (fun n => Metric.infDist x (V n : Set X)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n, ∀ v : V n, γ * ‖v‖ ≤
      ‖((S : Form).bilinearComp (V n).subtypeL (V n).subtypeL) v‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ x : V n,
      (∀ v : V n, S x v + (D x v + N x x v) = f v) ∧
      ‖(x : X) - x₀‖ ≤ C * Metric.infDist x₀ (V n : Set X) ∧
      ‖(x : X) - x₀‖ ≤ r ∧
      (∀ z : V n, ‖(z : X) - x₀‖ ≤ r → (∀ v : V n, S z v + (D z v + N z z v) = f v) → z = x) ∧
      ∀ z : V n, (∀ v : V n, S z v + (D z v + (N x z v + N z x v)) = 0) → z = 0 := by
  let post := ContinuousLinearMap.compL ℝ X Dual[X] X (S.symm : Dual[X] →L[ℝ] X)
  let B := post.comp N
  let A := (S.symm : Dual[X] →L[ℝ] X).comp D
  have hA (x : X) : A x = S.symm (D x) := rfl
  have hAD (x : X) : S (A x) = D x := by rw [hA, S.apply_symm_apply]
  have hN (x y : X) : B x y = S.symm (N x y) := rfl
  have hBN (x y : X) : S (B x y) = N x y := by rw [hN, S.apply_symm_apply]
  let f₀ := S.symm f
  have hf₀ : S f₀ = f := S.apply_symm_apply f
  have hroot : x₀ + (A x₀ + B x₀ x₀) = f₀ := by
    rw [hA, hN]
    dsimp only [f₀]
    rw [← heq, map_add, map_add, S.symm_apply_apply]
  have hBK : IsCompactOperator (A + (B x₀ + B.flip x₀)) := by
    have hh : ⇑(A + (B x₀ + B.flip x₀)) =
        (S.symm : Dual[X] →L[ℝ] X) ∘ (D + (N x₀ + N.flip x₀)) := by
      funext z
      simp only [Function.comp_apply, add_apply, ContinuousLinearMap.flip_apply, hA, hN, map_add]
      rfl
    rw [hh]
    exact hK.clm_comp (S.symm : Dual[X] →L[ℝ] X)
  obtain ⟨J₀, hJ₀⟩ := hJ
  let J := J₀.trans S.symm
  have hNormJ : (J : X →L[ℝ] X) = 1 + (A + (B x₀ + B.flip x₀)) := by
    ext z
    have hh := DFunLike.congr_fun hJ₀ z
    change S.symm (J₀ z) = _
    rw [← ContinuousLinearEquiv.coe_coe J₀, hh]
    simp only [add_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.flip_apply,
      one_apply_eq_self, hA, hN, map_add, S.symm_apply_apply]
  have hex (n : ℕ) := exists_bStable_galerkinProjection (S : Form) (V n) hγ (hB n)
  choose P hP hPV hPn hform using hex
  have hPt (x : X) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (g := fun n => (1 + ‖(S : Form)‖ / γ) * Metric.infDist x (V n : Set X))
      (fun _ => norm_nonneg _) ?_ ?_)
    · intro n
      have h := norm_projectionDefect_le_infDist (P n) (hP n) x
      rw [hPV n] at h
      exact h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hPn n)) Metric.infDist_nonneg)
    · simpa only [mul_zero] using (hV x).const_mul (1 + ‖(S : Form)‖ / γ)
  obtain ⟨C, hC, r, hr, hdis⟩ :=
    existsUnique_projectedQuadratic_approximation_withLinearPart B A P hP hPt hroot hBK J hNormJ
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [hdis] with n hn
  obtain ⟨x, hxP, hx_eq, hx_err, hx_ball, hx_inv, hx_uniq⟩ := hn
  rw [hPV n] at hx_err
  have hxV : x ∈ V n := by rw [← hPV n]; exact ⟨x, hxP⟩
  have hw_iff (y : V n) :
      ((y : X) + P n (A y + B y y) = P n f₀) ↔ (∀ v : V n, S y v + (D y v + N y y v) = f v) := by
    rw [projected_iff_weak hγ (hB n) (hPV n) (hform n) y.property]
    simp only [ContinuousLinearEquiv.coe_coe, map_add, add_apply, hAD, hBN, hf₀]
  have hw := (hw_iff ⟨x, hxV⟩).mp hx_eq
  refine ⟨⟨x, hxV⟩, hw, hx_err, hx_ball, ?_, ?_⟩
  · intro y hy hy_eq
    exact Subtype.ext (hx_uniq y hy ((hw_iff y).mpr hy_eq))
  · intro z hz
    obtain ⟨Jx, hJx⟩ := hx_inv
    have hn0 (v : V n) : S z v + S (A z + (B x z + B z x)) v = S (0 : X) v := by
      simp only [map_add, add_apply, hAD, hBN, map_zero, zero_apply]
      exact hz v
    have hp := (projected_iff_weak hγ (hB n) (hPV n) (hform n) z.property
      (A z + (B x z + B z x)) 0).mpr hn0
    have hzj : Jx z = Jx 0 := by
      rw [map_zero]
      change (Jx : X →L[ℝ] X) z = 0
      rw [hJx]
      simpa only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, map_zero] using hp
    exact Subtype.ext (Jx.injective hzj)

/-- A B-stable conforming sequence gives local, quasi-optimal Galerkin
approximation for a quadratic perturbation of an invertible mixed form
at a fixed nonsingular solution. The trial ranges must approximate all
states, and the linearized quadratic contribution is compact. -/
theorem existsUnique_bStable_quadraticGalerkin
    (S : X ≃L[ℝ] Dual[X]) (N : X →L[ℝ] X →L[ℝ] Dual[X])
    {x₀ : X} {f : Dual[X]} (heq : S x₀ + N x₀ x₀ = f)
    (hK : IsCompactOperator (N x₀ + N.flip x₀))
    (hJ : ((S : Form) + (N x₀ + N.flip x₀)).IsInvertible)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : ∀ x, Tendsto (fun n => Metric.infDist x (V n : Set X)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n, ∀ v : V n, γ * ‖v‖ ≤
      ‖((S : Form).bilinearComp (V n).subtypeL (V n).subtypeL) v‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ x : V n,
      (∀ v : V n, S x v + N x x v = f v) ∧
      ‖(x : X) - x₀‖ ≤ C * Metric.infDist x₀ (V n : Set X) ∧
      ‖(x : X) - x₀‖ ≤ r ∧
      (∀ z : V n, ‖(z : X) - x₀‖ ≤ r → (∀ v : V n, S z v + N z z v = f v) → z = x) ∧
      ∀ z : V n, (∀ v : V n, S z v + N x z v + N z x v = 0) → z = 0 := by
  simpa only [zero_apply, zero_add, add_assoc] using
    existsUnique_bStable_quadraticGalerkin_withLinearPart S N 0
      (by simpa only [zero_apply, zero_add] using heq)
      (by simpa only [zero_add] using hK) (by simpa only [zero_add] using hJ)
      V hV hγ hB

end NonlinearGalerkin
