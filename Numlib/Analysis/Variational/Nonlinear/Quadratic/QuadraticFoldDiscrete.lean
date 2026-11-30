/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticFoldGalerkin

/-!
# Nondegeneracy of a discrete quadratic fold

An injective discrete augmented derivative certifies the kernel dimension,
transversality, and quadratic curvature of the restricted state equation.
-/

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "T" => FoldState X
local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]

/-- The state component as an element of the trial subspace. -/
def foldTrialState {V : Submodule ℝ X} (z : foldTrial V) : V :=
  ⟨z.val.2.1, (mem_foldTrial.mp z.property).1⟩

/-- The null-vector component as an element of the trial subspace. -/
def foldTrialNull {V : Submodule ℝ X} (z : foldTrial V) : V :=
  ⟨z.val.2.2, (mem_foldTrial.mp z.property).2⟩

/-- Bundle a parameter and the two trial vectors into the augmented subspace. -/
def foldTrialMk {V : Submodule ℝ X} (s : ℝ) (x k : V) : foldTrial V :=
  ⟨(s, x.val, k.val), mem_foldTrial.mpr ⟨x.property, k.property⟩⟩

private theorem dual_surjective_of_injective {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {J : Y →L[ℝ] Dual[Y]} (hJ : Function.Injective J) : Function.Surjective J := by
  let e : Module.Dual ℝ Y ≃ₗ[ℝ] Dual[Y] := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ Dual[Y] := e.finiteDimensional
  have hd : Module.finrank ℝ Y = Module.finrank ℝ Dual[Y] :=
    Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J.toLinearMap) hd).mp hJ

/-- The state Jacobian restricted to the same conforming velocity and
pressure tests used for the normalized fold equation. -/
def restrictedFoldStateJacobian (A D : Form) (B : X →L[ℝ] Form)
    (V : Submodule ℝ X) (z : foldTrial V) : V →L[ℝ] Dual[V] :=
  (foldStateJacobian A D B z.val.1 z.val.2.1).bilinearComp V.subtypeL V.subtypeL

/-- The discrete state Jacobian has a one-dimensional kernel and cokernel,
with nonzero transverse parameter derivative and nonzero quadratic curvature. -/
def IsDiscreteSimpleQuadraticFold (A D : Form) (B : X →L[ℝ] Form) (l : Dual[X])
    (V : Submodule ℝ X) (z : foldTrial V) : Prop :=
  IsSimpleQuadraticFold (restrictedFoldStateJacobian A D B V z)
    ((D z.val.2.1).comp V.subtypeL)
    ((B z.val.2.2 z.val.2.2 + B z.val.2.2 z.val.2.2).comp V.subtypeL)
    (l.comp V.subtypeL) (foldTrialNull z)

/-- Injectivity of the normalized augmented derivative on the discrete
mixed tests implies the full geometric simple quadratic fold conditions. -/
theorem isDiscreteSimpleQuadraticFold_of_injective
    (A D : Form) (B : X →L[ℝ] Form) (f l : Dual[X])
    (V : Submodule ℝ X) [FiniteDimensional ℝ V] (z : foldTrial V)
    (hz : IsGalerkinFold A D B f l V z)
    (hi : ∀ d : foldTrial V, (∀ w : foldTrial V, foldJacobian A D B l z d w = 0) → d = 0) :
    IsDiscreteSimpleQuadraticFold A D B l V z := by
  let W := foldTrial V
  let J := restrictedFoldStateJacobian A D B V z
  let k := foldTrialNull z
  let lₕ := l.comp V.subtypeL
  let a := (D z.val.2.1).comp V.subtypeL
  let b := (D z.val.2.2).comp V.subtypeL
  let K : V →L[ℝ] Dual[V] := (B.flip z.val.2.2 + B z.val.2.2).bilinearComp V.subtypeL V.subtypeL
  let G := (foldJacobian A D B l z).bilinearComp W.subtypeL W.subtypeL
  have hG : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro d hd
    exact hi d fun w => DFunLike.congr_fun hd w
  have hrow (s : ℝ) (v w : V) (test : W) :
      G (foldTrialMk s v w) test =
        lₕ w * test.val.1 + (J v + s • a) (foldTrialState test) +
          (J w + K v + s • b) (foldTrialNull test) := by
    change foldJacobian A D B l z (s, v.val, w.val) test = _
    rw [foldJacobian_rows, foldLoad_apply]
    rfl
  have hk : J k = 0 := ContinuousLinearMap.ext fun v => hz.2.2 v
  have hn : lₕ k = 1 := hz.1
  have hspan (g : Dual[V]) : ∃ (s : ℝ) (v : V), J v + s • a = g := by
    let px : W →L[ℝ] V :=
      ((fst ℝ X X).comp ((snd ℝ ℝ (X × X)).comp W.subtypeL)).codRestrict V
        (fun w => (mem_foldTrial.mp w.property).1)
    obtain ⟨d, hd⟩ := dual_surjective_of_injective hG (g.comp px)
    let v := foldTrialState d
    let w := foldTrialNull d
    have hd' : foldTrialMk d.val.1 v w = d := rfl
    refine ⟨d.val.1, v, ContinuousLinearMap.ext fun y => ?_⟩
    have he := DFunLike.congr_fun hd (foldTrialMk 0 y 0)
    rw [← hd', hrow] at he
    change lₕ w * 0 + (J v + d.val.1 • a) y +
      (J w + K v + d.val.1 • b) 0 = g y at he
    simpa only [mul_zero, map_zero, zero_add, add_zero] using he
  have hnormalized (v : V) : lₕ (v - lₕ v • k) = 0 := by
    rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]
  have hcurv : K k ∉ LinearMap.range J.toLinearMap := by
    rintro ⟨v, hv⟩
    change J v = K k at hv
    let w := -(v - lₕ v • k)
    have hw : J w = -(K k) := by
      simp only [w, map_neg, map_sub, map_smul, hk, smul_zero, sub_zero, hv]
    have hlw : lₕ w = 0 := by rw [show lₕ w = -lₕ (v - lₕ v • k) from map_neg _ _, hnormalized,
      neg_zero]
    have hd : foldTrialMk (V := V) 0 k w = 0 := by
      apply hi
      intro test
      change G (foldTrialMk 0 k w) test = 0
      rw [hrow]
      simp only [hlw, zero_mul, hk, zero_smul, add_zero, zero_apply, hw, neg_add_cancel]
    have hzero : k = 0 := congrArg foldTrialState hd
    have hfalse := hn
    rw [hzero, map_zero] at hfalse
    exact zero_ne_one hfalse
  refine ⟨hk, hn, ?_, ?_, hcurv, hspan⟩
  · intro v hv
    let w := v - lₕ v • k
    have hw : J w = 0 := by
      simp only [w, map_sub, map_smul, hk, smul_zero, sub_zero]
      exact hv
    have hd : foldTrialMk (V := V) 0 0 w = 0 := by
      apply hi
      intro test
      change G (foldTrialMk 0 0 w) test = 0
      rw [hrow]
      have hlw : lₕ w = 0 := hnormalized v
      simp only [hlw, zero_mul, map_zero, hw, zero_smul, add_zero, zero_apply]
    exact sub_eq_zero.mp (congrArg foldTrialNull hd)
  · rintro ⟨v, hv⟩
    change J v = a at hv
    obtain ⟨s, w, hw⟩ := hspan (K k)
    apply hcurv
    refine ⟨w + s • v, ?_⟩
    change J (w + s • v) = K k
    rwa [map_add, map_smul, hv]

end
end NonlinearGalerkin
