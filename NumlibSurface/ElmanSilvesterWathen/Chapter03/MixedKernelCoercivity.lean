/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Coercivity on the discrete velocity kernel

The discussion following §3.5 of [elman2014finite] requires coercivity
only on the velocity nullspace. For nonsymmetric pressure coupling the
two off-diagonal maps have separate rank conditions. The remaining
velocity problem maps the divergence kernel into the quotient by the
discrete gradient range.
-/

namespace ElmanSilvesterWathen.Chapter03

open LinearMap Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

/-- The discrete velocities annihilated by every discrete pressure test. -/
def stokesDiscreteDivergenceFree {n : ℕ} (Ω : Opens (FlowSpace n))
    (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω)) :
    Submodule ℝ X :=
  ⨅ q : Q, LinearMap.ker ((stokesPressureForm Ω q).toLinearMap.comp X.subtype)

/-- A discrete velocity lies in the divergence kernel exactly when it kills all pressure tests. -/
@[simp]
theorem mem_stokesDiscreteDivergenceFree {n : ℕ} (Ω : Opens (FlowSpace n))
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)} {v : X} :
    v ∈ stokesDiscreteDivergenceFree Ω X Q ↔ ∀ q : Q, stokesPressureForm Ω q v = 0 := by
  simp [stokesDiscreteDivergenceFree]

variable {U P : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup P] [Module ℝ P]

/-- The block operator with velocity block $A$, discrete gradient $G$, and
discrete divergence $B$. -/
def mixedSaddleOperator (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P) (G : P →ₗ[ℝ] U) :
    U × P →ₗ[ℝ] U × P :=
  ((A.comp (LinearMap.fst ℝ U P)) + G.comp (LinearMap.snd ℝ U P)).prod
    (B.comp (LinearMap.fst ℝ U P))

/-- Restriction of the velocity block to the divergence kernel, tested modulo
the discrete gradient range. -/
def mixedVelocityKernelOperator (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P) (G : P →ₗ[ℝ] U) :
    B.ker →ₗ[ℝ] U ⧸ G.range :=
  G.range.mkQ.comp (A.comp B.ker.subtype)

private theorem mixedSaddleOperator_apply (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P)
    (G : P →ₗ[ℝ] U) (z : U × P) :
    mixedSaddleOperator A B G z = (A z.1 + G z.2, B z.1) := rfl

private theorem mixedVelocityKernelOperator_apply (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P)
    (G : P →ₗ[ℝ] U) (v : B.ker) :
    mixedVelocityKernelOperator A B G v = G.range.mkQ (A v.val) := rfl

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ P]

private theorem mixedSaddleOperator_bijective_of_kernels (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P)
    (G : P →ₗ[ℝ] U) (hG : Function.Injective G)
    (hA : Function.Injective (mixedVelocityKernelOperator A B G)) :
    Function.Bijective (mixedSaddleOperator A B G) := by
  have hinj : Function.Injective (mixedSaddleOperator A B G) := by
    apply LinearMap.ker_eq_bot.mp
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro ⟨v, p⟩ hv
    have he : (A v + G p, B v) = (0, 0) := hv
    rw [Prod.mk.injEq] at he
    let w : B.ker := ⟨v, he.2⟩
    have hAp : A v = -(G p) := eq_neg_of_add_eq_zero_left he.1
    have hw : mixedVelocityKernelOperator A B G w = 0 := by
      rw [mixedVelocityKernelOperator_apply]
      change G.range.mkQ (A v) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hAp]
      exact G.range.neg_mem (LinearMap.mem_range_self G p)
    have hv₀ : v = 0 := congrArg Subtype.val
      (hA (hw.trans (map_zero (mixedVelocityKernelOperator A B G)).symm))
    have hp₀ : p = 0 := hG (by simpa [hv₀] using he.1)
    exact Prod.ext hv₀ hp₀
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The finite dimensional nonsymmetric mixed system is invertible exactly
when divergence is onto, the discrete gradient is injective, and the
velocity operator between the two kernel spaces is invertible. -/
theorem mixedSaddleOperator_bijective_iff (A : U →ₗ[ℝ] U) (B : U →ₗ[ℝ] P)
    (G : P →ₗ[ℝ] U) :
    Function.Bijective (mixedSaddleOperator A B G) ↔
      Function.Surjective B ∧ Function.Injective G ∧
        Function.Bijective (mixedVelocityKernelOperator A B G) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨⟨v, p⟩, hv⟩ := h.2 (0, q)
      exact ⟨v, congrArg Prod.snd hv⟩
    · apply LinearMap.ker_eq_bot.mp
      refine (Submodule.eq_bot_iff _).mpr fun p hp => ?_
      have he : mixedSaddleOperator A B G (0, p) = mixedSaddleOperator A B G 0 := by
        have hz : G p = 0 := hp
        simp [mixedSaddleOperator_apply, hz]
      exact congrArg Prod.snd (h.1 he)
    · apply LinearMap.ker_eq_bot.mp
      refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
      have he : G.range.mkQ (A v.val) = 0 := hv
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
      obtain ⟨p, hp⟩ := he
      have hq : mixedSaddleOperator A B G (v.val, -p) = mixedSaddleOperator A B G 0 := by
        have hz : B v.val = 0 := v.property
        simp [mixedSaddleOperator_apply, hz, hp]
      exact Subtype.ext (congrArg Prod.fst (h.1 hq))
    · intro q
      obtain ⟨f, hf⟩ := G.range.mkQ_surjective q
      obtain ⟨⟨v, p⟩, hv⟩ := h.2 (f, 0)
      rw [mixedSaddleOperator_apply, Prod.mk.injEq] at hv
      refine ⟨⟨v, hv.2⟩, ?_⟩
      have hg : G.range.mkQ (G p) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self G p
      rw [mixedVelocityKernelOperator_apply, ← hf]
      change G.range.mkQ (A v) = G.range.mkQ f
      have he : A v + G p = f := hv.1
      rw [← he, map_add, hg, add_zero]
  · rintro ⟨_, hG, hA⟩
    exact mixedSaddleOperator_bijective_of_kernels A B G hG hA.1

section Symmetric

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem linearMap_injective_of_norm_lowerBound (G : F →ₗ[ℝ] E)
    {c : ℝ} (hc : 0 < c) (hG : ∀ q, c * ‖q‖ ≤ ‖G q‖) : Function.Injective G := by
  apply LinearMap.ker_eq_bot.mp
  refine (Submodule.eq_bot_iff _).mpr fun p hp => ?_
  have hz : G p = 0 := hp
  have hle := hG p
  rw [hz, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg _))

/-- Two separate inf–sup bounds, for the gradient and for the adjoint of
divergence, and invertibility of the kernel velocity map imply unique
solvability of the nonsymmetric mixed system. -/
theorem mixedSaddleOperator_bijective_of_two_infSup
    (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] E)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hB : ∀ q, β * ‖q‖ ≤ ‖B.adjoint q‖) (hG : ∀ q, γ * ‖q‖ ≤ ‖G q‖)
    (hA : Function.Bijective (mixedVelocityKernelOperator A B G)) :
    Function.Bijective (mixedSaddleOperator A B G) := by
  have hsurj : Function.Surjective B := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [LinearMap.orthogonal_range, LinearMap.ker_eq_bot]
    exact linearMap_injective_of_norm_lowerBound B.adjoint hβ hB
  exact (mixedSaddleOperator_bijective_iff A B G).mpr
    ⟨hsurj, linearMap_injective_of_norm_lowerBound G hγ hG, hA⟩

/-- The discrete Brezzi solvability result for adjoint pressure coupling.
A positive pressure inf–sup bound and coercivity on the discrete velocity
kernel suffice to solve the finite dimensional system uniquely. -/
theorem mixedKernelCoercivity (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] F)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v ∈ B.ker, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hb : ∀ q, β * ‖q‖ ≤ ‖B.adjoint q‖) :
    Function.Bijective (mixedSaddleOperator A B B.adjoint) := by
  refine mixedSaddleOperator_bijective_of_kernels A B B.adjoint
    (linearMap_injective_of_norm_lowerBound B.adjoint hβ hb) ?_
  apply LinearMap.ker_eq_bot.mp
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have he : B.adjoint.range.mkQ (A v.val) = 0 := hv
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨p, hp⟩ := he
  have hz : B v.val = 0 := v.property
  have hinner : ⟪A v.val, v.val⟫_ℝ = 0 := by
    rw [← hp, LinearMap.adjoint_inner_left, hz, inner_zero_right]
  have hn := ha v.val v.property
  rw [hinner] at hn
  by_contra hne
  have hp : 0 < α * ‖v.val‖ ^ 2 :=
    mul_pos hα (pow_pos (norm_pos_iff.mpr (fun h => hne (Subtype.ext h))) 2)
  exact (not_lt_of_ge hn) hp

end Symmetric

end

end ElmanSilvesterWathen.Chapter03
