/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MixedPZero
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mixed P₀ KKT Jacobian blocks
-/

open scoped RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
local notation "V" => EuclideanSpace ℝ ι
local notation "W" => V × X × U

/-- The inequality-multiplier block of the KKT Jacobian. -/
noncomputable def kktMultiplierBlock (G : X →ₗ[ℝ] V) :
    (ι → ℝ) →ₗ[ℝ] W :=
  ((0 : V →ₗ[ℝ] V).prod (G.adjoint.prod 0)).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- The inequality-slack block of the KKT Jacobian. -/
noncomputable def kktSlackBlock : (ι → ℝ) →ₗ[ℝ] W :=
  ((LinearMap.id : V →ₗ[ℝ] V).prod 0).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- The primal and equality-multiplier block of the KKT Jacobian. -/
noncomputable def kktFreeBlock (G : X →ₗ[ℝ] V) (J : X →ₗ[ℝ] X) (H : X →ₗ[ℝ] U) :
    (X × U) →ₗ[ℝ] W :=
  (G.comp (LinearMap.fst ℝ X U)).prod
    (((J.comp (LinearMap.fst ℝ X U)) + H.adjoint.comp (LinearMap.snd ℝ X U)).prod
      (H.comp (LinearMap.fst ℝ X U)))

/-- The KKT positive-definiteness condition on the corresponding null spaces. -/
def KKTPositiveDefiniteness (G : X →ₗ[ℝ] V) (J : X →ₗ[ℝ] X) (H : X →ₗ[ℝ] U) : Prop :=
  (∀ x, H x = 0 → 0 ≤ ⟪x, J x⟫) ∧
  ∀ x, H x = 0 → G x = 0 → x ≠ 0 → 0 < ⟪x, J x⟫

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ U] in
/-- A positive-definite test on the full space also proves the KKT
positive-definiteness condition on the two null spaces. -/
theorem KKTPositiveDefiniteness.of_nonneg_of_pos
    {G : X →ₗ[ℝ] V} {J : X →ₗ[ℝ] X} {H : X →ₗ[ℝ] U}
    (hn : ∀ x, 0 ≤ ⟪x, J x⟫) (hp : ∀ x ≠ 0, 0 < ⟪x, J x⟫) :
    KKTPositiveDefiniteness G J H :=
  ⟨fun x _ => hn x, fun x _ _ hx => hp x hx⟩

private theorem pairing_identity
    (G : X →ₗ[ℝ] V) (J : X →ₗ[ℝ] X) (H : X →ₗ[ℝ] U)
    {u v : V} {x : X} {μ : U}
    (h₁ : v + G x = 0) (h₂ : G.adjoint u + (J x + H.adjoint μ) = 0) (h₃ : H x = 0) :
    ⟪u, v⟫ = ⟪x, J x⟫ := by
  have hv : v = -G x := eq_neg_of_add_eq_zero_left h₁
  have ht := congrArg (fun y : X => ⟪x, y⟫) h₂
  rw [inner_add_right, inner_add_right, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_right, h₃, inner_zero_left, add_zero, inner_zero_right] at ht
  rw [hv, inner_neg_right]
  rw [real_inner_comm u (G x)] at ht
  linarith only [ht]

/-- The positive-definiteness condition and injectivity of the adjoint of
the equality gradients imply the mixed P₀ property of the KKT blocks. -/
theorem isMixedPZero_kktBlocks
    (G : X →ₗ[ℝ] V) (J : X →ₗ[ℝ] X) (H : X →ₗ[ℝ] U)
    (hPD : KKTPositiveDefiniteness G J H) (hLI : Function.Injective H.adjoint) :
    IsMixedPZero (kktMultiplierBlock (U := U) G) (kktSlackBlock (ι := ι) (X := X) (U := U))
      (kktFreeBlock G J H) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have hG : G d.1 = 0 := congrArg Prod.fst hd
    have hH : H d.1 = 0 := congrArg (fun y : W => y.2.2) hd
    have hJ : J d.1 + H.adjoint d.2 = 0 := congrArg (fun y : W => y.2.1) hd
    have he : ⟪d.1, J d.1⟫ = 0 := by
      have hh := congrArg (fun y : X => ⟪d.1, y⟫) hJ
      rwa [inner_add_right, LinearMap.adjoint_inner_right, hH, inner_zero_left,
        add_zero, inner_zero_right] at hh
    have hx : d.1 = 0 := by
      by_contra hx
      exact (hPD.2 _ hH hG hx).ne' he
    refine Prod.ext hx (hLI ?_)
    change H.adjoint d.2 = H.adjoint 0
    simpa only [hx, map_zero, zero_add] using hJ
  · intro u v d he hne
    let u₀ : V := WithLp.toLp 2 u
    let v₀ : V := WithLp.toLp 2 v
    have h₁ := congrArg Prod.fst he
    change 0 + v₀ + G d.1 = 0 at h₁
    rw [zero_add] at h₁
    have h₂ := congrArg (fun y : W => y.2.1) he
    change G.adjoint u₀ + 0 + (J d.1 + H.adjoint d.2) = 0 at h₂
    rw [add_zero] at h₂
    have h₃ := congrArg (fun y : W => y.2.2) he
    change 0 + 0 + H d.1 = 0 at h₃
    simp only [zero_add] at h₃
    have hnonneg : 0 ≤ ∑ i, u i * v i := by
      have hz := hPD.1 _ h₃
      rw [← pairing_identity G J H h₁ h₂ h₃] at hz
      simpa only [PiLp.inner_apply, Real.inner_apply] using hz
    by_contra! hn
    have hrow (i : ι) : u i * v i ≤ 0 := by
      by_cases hi : u i ≠ 0 ∨ v i ≠ 0
      · exact (hn i hi).le
      · push Not at hi
        simp [hi.1]
    have hex : ∃ i, u i ≠ 0 ∨ v i ≠ 0 := by
      by_contra! hn'
      exact hne (Prod.ext (funext fun i => (hn' i).1) (funext fun i => (hn' i).2))
    obtain ⟨i, hi⟩ := hex
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hrow j)
      ⟨i, Finset.mem_univ i, hn i hi⟩
    simp only [Finset.sum_const_zero] at hlt
    exact hlt.not_ge hnonneg

end Complementarity.InteriorPoint
