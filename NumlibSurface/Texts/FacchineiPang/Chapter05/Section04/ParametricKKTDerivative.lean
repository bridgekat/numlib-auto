/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.DifferentiateParametricKKT
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.DirectionalKKT
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQParametricBranch

/-!
# Directional derivatives of the primal-dual KKT branch
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

/-- The directional KKT system in **Theorem 5.4.15(b)** of [facchinei2003finite],
with inactive multiplier derivatives recorded as zero. -/
def IsParametricDirectionalKKT (F : E × P → E) (g : ι → E × P → ℝ)
    (q : E × P) (ell : M) (dp : P) (d : E × M) : Prop :=
  let b := fun i => fderiv ℝ (g i) q (d.1, dp)
  (fderiv ℝ (fun w => F w + ∑ i, ell i • partialGradient (g i) w) q (d.1, dp) +
    ∑ i, d.2 i • partialGradient (g i) q = 0) ∧
  (∀ i, 0 < ell i → b i = 0) ∧
  (∀ i, ell i = 0 → g i q = 0 → 0 ≤ d.2 i ∧ b i ≤ 0 ∧ d.2 i * b i = 0) ∧
  (∀ i, g i q < 0 → d.2 i = 0)

private theorem split_derivative {g : E × P → ℝ} {x : E} {p₀ : P}
    (hg : DifferentiableAt ℝ g (x, p₀)) (u : E) (dp : P) :
    fderiv ℝ g (x, p₀) (u, dp) =
      ⟪u, partialGradient g (x, p₀)⟫ + fderiv ℝ g (x, p₀) (0, dp) := by
  have h := hg.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const p₀ x))
  have he : fderiv ℝ (fun y : E => g (y, p₀)) x u = fderiv ℝ g (x, p₀) (u, 0) :=
    congrArg (fun D : E →L[ℝ] ℝ => D u) h.fderiv
  rw [real_inner_comm (partialGradient g (x, p₀)) u, partialGradient, inner_gradient_left, he,
    ← map_add]
  simp

set_option maxHeartbeats 700000 in
-- The split active set is used only to identify the unique affine KKT pair.
private theorem directional_kkt_subsingleton
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hg : ∀ i, DifferentiableAt ℝ (g i) (x, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀)))
    (dp : P) : (Set.ofPred (IsParametricDirectionalKKT F g (x, p₀) ell dp)).Subsingleton := by
  classical
  let A := Finset.univ.filter (fun i => g i (x, p₀) = 0)
  let a (i : ι) := partialGradient (g i) (x, p₀)
  let b (i : ι) := fderiv ℝ (g i) (x, p₀) (0, dp)
  let S := multiplierSupport ell
  let T := A \ S
  let D := fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (x, p₀)
  have hA : (A : Set ι) = {i | g i (x, p₀) = 0} := by ext i; simp [A]
  have hSA : S ⊆ A := by
    intro i hi
    have hne := mem_multiplierSupport.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mul_eq_zero.mp (hK.2 i).2.2).resolve_left hne⟩
  have hindA : LinearIndependent ℝ (fun i : A => a i) := by
    let f (i : A) : {i // g i (x, p₀) = 0} := ⟨i, (Finset.mem_filter.mp i.2).2⟩
    exact hind.comp f fun i j he => Subtype.ext
      (congrArg (fun w : {i // g i (x, p₀) = 0} => w.val) he)
  have hell : ell ∈ inequalityMultiplierSet A a (F (x, p₀)) := by
    refine ⟨fun i => (hK.2 i).1, fun i hi => ?_, hK.1⟩
    exact not_not.mp fun he => hi (hSA (mem_multiplierSupport.mpr he))
  have hs (i : S) : 0 < ell i := lt_of_le_of_ne (hK.2 i).1
    (mem_multiplierSupport.mp i.2).symm
  let embed : S ⊕ T → A := Sum.elim (fun i => ⟨i, hSA i.2⟩)
    (fun i => ⟨i, (Finset.mem_sdiff.mp i.2).1⟩)
  have hembed : Function.Injective embed := by
    intro i j he
    have hval := congrArg (fun k : A => k.val) he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subtype.ext hval)
      | inr j => exact ((Finset.mem_sdiff.mp j.2).2 (hval ▸ i.2)).elim
    | inr i =>
      cases j with
      | inl j => exact ((Finset.mem_sdiff.mp i.2).2 (hval.symm ▸ j.2)).elim
      | inr j => exact congrArg Sum.inr (Subtype.ext hval)
  have hAI : LinearIndependent ℝ (Sum.elim (fun i : S => a i) (fun i : T => a i)) := by
    convert hindA.comp embed hembed using 1
    funext i
    cases i <;> rfl
  have hor : HasStrongCoherentOrientation A a (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀)) := hA.symm ▸ hscoc
  have hL (v : E) : D (v, dp) = D (0, dp) +
      (parametricLagrangianPrimalJacobian F g (x, p₀) ell).toEuclideanLin v := by
    have hJ := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
      (D.comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap) v
    change (parametricLagrangianPrimalJacobian F g (x, p₀) ell).toEuclideanLin v = D (v, 0) at hJ
    rw [hJ, ← map_add]
    simp
  have hVI := theorem_5_4_12_unique_avi_of_licq_scoc A a (F (x, p₀))
    (parametricLagrangianPrimalJacobian F g (x, p₀)) ell hell hindA hor b (D (0, dp))
  have hEq : (fun v => D (0, dp) +
      (parametricLagrangianPrimalJacobian F g (x, p₀) ell).toEuclideanLin v) =
      fun v => D (v, dp) := funext fun v => (hL v).symm
  change ∃! v, IsVariationalInequalitySolution (fun v => D (0, dp) +
      (parametricLagrangianPrimalJacobian F g (x, p₀) ell).toEuclideanLin v)
    0 0 {v | (∀ i : S, ⟪v, a i⟫ + b i = 0) ∧ ∀ i : T, ⟪v, a i⟫ + b i ≤ 0} v at hVI
  rw [hEq] at hVI
  obtain ⟨z, _, hz⟩ := theorem_5_4_15_unique_directional_KKT_of_unique_avi
    (fun v => D (v, dp)) (fun i : S => a i) (fun i : T => a i) (fun i => b i)
    (fun i => b i) hAI hVI
  let R (d : E × M) : E × (S → ℝ) × (T → ℝ) :=
    (d.1, fun i => d.2 i, fun i => d.2 i)
  have hneg (i : ι) (hi : i ∉ A) : g i (x, p₀) < 0 :=
    lt_of_le_of_ne (hK.2 i).2.1 (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hR {d : E × M} (hd : IsParametricDirectionalKKT F g (x, p₀) ell dp d) :
      IsDirectionalVIKKTPoint (fun v => D (v, dp)) (fun i : S => a i) (fun i : T => a i)
        (fun i => b i) (fun i => b i) (R d).1 (R d).2.1 (R d).2.2 := by
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · rw [← split_derivative (hg i)]
      exact hd.2.1 i (hs i)
    · rw [← split_derivative (hg i)]
      have hzero : ell i = 0 := not_not.mp fun h =>
        (Finset.mem_sdiff.mp i.2).2 (mem_multiplierSupport.mpr h)
      exact hd.2.2.1 i hzero (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.2).1).2
    · have hsum : ∑ i, d.2 i • a i = (∑ i : S, d.2 i • a i) + ∑ i : T, d.2 i • a i := by
        rw [Finset.sum_coe_sort S (fun i => d.2 i • a i),
          Finset.sum_coe_sort T (fun i => d.2 i • a i), add_comm, Finset.sum_sdiff hSA]
        exact (Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
          by rw [hd.2.2.2 i (hneg i hi), zero_smul]).symm
      rw [add_assoc]
      change D (d.1, dp) + ((∑ i : S, d.2 i • a i) + ∑ i : T, d.2 i • a i) = 0
      rw [← hsum]
      exact hd.1
  intro d hd e he
  have hr : R d = R e := (hz _ (hR hd)).trans (hz _ (hR he)).symm
  refine Prod.ext (congrArg (fun w : E × (S → ℝ) × (T → ℝ) => w.1) hr) (PiLp.ext fun i => ?_)
  by_cases hiS : i ∈ S
  · exact congrArg (fun w : E × (S → ℝ) × (T → ℝ) => w.2.1 ⟨i, hiS⟩) hr
  by_cases hiA : i ∈ A
  · exact congrArg (fun w : E × (S → ℝ) × (T → ℝ) =>
      w.2.2 ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hiS⟩⟩) hr
  · exact (hd.2.2.2 i (hneg i hiA)).trans (he.2.2.2 i (hneg i hiA)).symm

/-- **Theorem 5.4.15(b)** of [facchinei2003finite]. The derivative of the
actual local primal-dual branch is the unique solution of the directional
KKT system, including the inactive multiplier derivatives. -/
theorem theorem_5_4_15_b
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    {z : P → E × M} {W : Set P} {k : ℕ} {B : Fin k → P → E × M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀)))
    (hW : IsOpen W) (hpW : p₀ ∈ W) (hz : z p₀ = (x, ell)) (hPC : IsPiecewiseC1WithOn z B W)
    (hbranch : ∀ p ∈ W, IsShiftedParametricKKT F g (0, p) (z p)) :
    HasBouligandDerivativeAt z (bouligandDerivative z p₀) p₀ ∧
      ∀ (dp : P) (d : E × M),
        IsParametricDirectionalKKT F g (x, p₀) ell dp d ↔ d = bouligandDerivative z p₀ dp := by
  have hJ (i : Fin k) := ((hPC.2 i).contDiffAt (hW.mem_nhds hpW)).differentiableAt one_ne_zero
  have hD := (hPC.hasBouligandDerivativeAt hW hpW (fun i => (hJ i).hasFDerivAt)).1
  refine ⟨hD, fun dp d => ?_⟩
  let v := bouligandDerivative z p₀ dp
  let u (p : P) := (z p).1
  let l (i : ι) (p : P) := (z p).2 i
  have h₀ : (u p₀, p₀) = (x, p₀) := by simp [u, hz]
  have heu (i : ι) : l i p₀ = ell i := by simp [l, hz]
  have hd : HasDerivWithinAt (fun t : ℝ => z (p₀ + t • dp)) v (Ici 0) 0 := hD.2 dp
  have hdu : HasRightLineDerivAt u v.1 p₀ dp := hd.fst
  have hdl (i : ι) : HasRightLineDerivAt (l i) (v.2 i) p₀ dp := by
    let L : M →L[ℝ] ℝ := EuclideanSpace.proj i
    exact L.hasFDerivAt.comp_hasDerivWithinAt 0 hd.snd
  have hk (p : P) (h : IsShiftedParametricKKT F g (0, p) (z p)) :
      (∀ i, 0 ≤ l i p ∧ g i (u p, p) ≤ 0 ∧ l i p * g i (u p, p) = 0) ∧
      F (u p, p) + ∑ i, l i p • partialGradient (g i) (u p, p) = 0 := ⟨h.2, h.1⟩
  have W_near : ∀ᶠ p in 𝓝 p₀, p ∈ W := hW.mem_nhds hpW
  have hv : IsParametricDirectionalKKT F g (x, p₀) ell dp v := by
    have hv' := theorem_5_4_15_right_derivatives_solve_directional_kkt
      (by rw [h₀]; exact hF.differentiableAt one_ne_zero)
      (fun i => by rw [h₀]; exact (hg i).differentiableAt (by decide))
      (fun i => by
        rw [h₀]
        exact (contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero)
      hdu hdl (hk p₀ (hbranch _ hpW)) (W_near.mono (fun p hp => hk p (hbranch p hp)))
    simpa only [IsParametricDirectionalKKT, h₀, heu] using hv'
  exact ⟨fun h => directional_kkt_subsingleton (fun i => (hg i).differentiableAt (by decide))
    hK hind hscoc dp h hv, fun he => he.symm ▸ hv⟩

end FacchineiPang.Chapter05
