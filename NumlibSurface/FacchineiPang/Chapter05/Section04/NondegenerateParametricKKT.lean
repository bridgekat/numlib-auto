/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# The implicit KKT branch under strict complementarity
-/

open Constrained ContinuousLinearMap Filter Set Topology

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Finite ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- Stationarity and the active constraint equalities in primal-dual coordinates. -/
noncomputable def activeKKT (J : Finset ι)
    (g : ι → E × P → ℝ) (F : E × P → E) :
    P × (E × EuclideanSpace ℝ J) → E × EuclideanSpace ℝ J :=
  fun q => (F (q.2.1, q.1) + ∑ i : J, q.2.2 i • partialGradient (g i) (q.2.1, q.1),
    WithLp.toLp 2 (fun i : J => g i (q.2.1, q.1)))

set_option maxHeartbeats 700000 in
-- The active KKT map combines two product maps and two finite families of derivatives.
/-- The smooth, strictly complementary case of **Theorem 5.4.15** of
[facchinei2003finite]. Invertibility of the active KKT derivative is
explicit. Multipliers are recorded on the base active set; their inactive
coordinates are zero. -/
theorem theorem_5_4_15_smooth_strictly_complementary
    {J : Finset ι} {g : ι → E × P → ℝ} {F : E × P → E}
    {x : E} {p₀ : P} {ell : EuclideanSpace ℝ J}
    (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, p₀))
    (hgrad : ∀ i : J, ContDiffAt ℝ 1 (partialGradient (g i)) (x, p₀))
    (hstrict : ∀ i, 0 < ell i)
    (hslack : ∀ i ∉ J, g i (x, p₀) < 0)
    (hK : activeKKT J g F (p₀, x, ell) = 0)
    (hInv : ((fderiv ℝ (activeKKT J g F) (p₀, x, ell)).comp
      (ContinuousLinearMap.inr ℝ P (E × EuclideanSpace ℝ J))).IsInvertible) :
    ∃ z : P → E × EuclideanSpace ℝ J,
      z p₀ = (x, ell) ∧ ContDiffAt ℝ 1 z p₀ ∧
      (∀ᶠ p in 𝓝 p₀, activeKKT J g F (p, z p) = 0 ∧
        (∀ i : J, 0 < (z p).2 i) ∧ ∀ i ∉ J, g i ((z p).1, p) < 0) ∧
      (∀ᶠ q in 𝓝 (p₀, x, ell), activeKKT J g F q = 0 ↔ z q.1 = q.2) := by
  let := Fintype.ofFinite ι
  let T (q : P × (E × EuclideanSpace ℝ J)) : E × P := (q.2.1, q.1)
  have hT : ContDiff ℝ 1 T := by dsimp only [T]; fun_prop
  have hstationary : ContDiffAt ℝ 1
      (fun q : P × (E × EuclideanSpace ℝ J) =>
        F (T q) + ∑ i : J, q.2.2 i • partialGradient (g i) (T q)) (p₀, x, ell) := by
    refine (hF.comp (p₀, x, ell) hT.contDiffAt).add (ContDiffAt.sum fun i _ => ?_)
    have hproj : ContDiffAt ℝ 1 (fun q : P × (E × EuclideanSpace ℝ J) => q.2.2 i)
        (p₀, x, ell) :=
      (contDiffAt_piLp_apply 2).comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    exact hproj.smul (ContDiffAt.comp (f := T) (p₀, x, ell) (hgrad i) hT.contDiffAt)
  have hactive : ContDiffAt ℝ 1
      (fun q : P × (E × EuclideanSpace ℝ J) => WithLp.toLp 2 (fun i : J => g i (T q)))
      (p₀, x, ell) := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    exact ContDiffAt.comp (f := T) (p₀, x, ell) (hg i) hT.contDiffAt
  have hC : ContDiffAt ℝ 1 (activeKKT J g F) (p₀, x, ell) := hstationary.prodMk hactive
  let z := hC.implicitFunction one_ne_zero hInv
  have hz : z p₀ = (x, ell) := hC.implicitFunction_apply_self one_ne_zero hInv
  have hzc : ContDiffAt ℝ 1 z p₀ := hC.contDiffAt_implicitFunction one_ne_zero hInv
  refine ⟨z, hz, hzc, ?_, ?_⟩
  · have hpos : ∀ᶠ p in 𝓝 p₀, ∀ i : J, 0 < (z p).2 i := by
      rw [eventually_all]
      intro i
      have hh : ContinuousAt (fun p => (z p).2 i) p₀ :=
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) i).continuousAt.comp hzc.continuousAt.snd
      exact continuousAt_const.eventually_lt hh (by simpa only [hz] using hstrict i)
    have hneg : ∀ᶠ p in 𝓝 p₀, ∀ i ∉ J, g i ((z p).1, p) < 0 := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ J
      · exact Eventually.of_forall fun _ hn => (hn hi).elim
      have hh : ContinuousAt (fun p => g i ((z p).1, p)) p₀ := by
        refine (hg i).continuousAt.comp_of_eq (hzc.continuousAt.fst.prodMk
          continuousAt_id) ?_
        rw [hz]
      exact (hh.eventually_lt continuousAt_const (by simpa only [hz] using hslack i hi)).mono
        fun _ h _ => h
    filter_upwards [hC.eventually_apply_implicitFunction one_ne_zero hInv, hpos, hneg]
      with p hroot hp hn
    exact ⟨hroot.trans hK, hp, hn⟩
  · have hh := hC.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
    simpa only [hK] using hh

end FacchineiPang.Chapter05
