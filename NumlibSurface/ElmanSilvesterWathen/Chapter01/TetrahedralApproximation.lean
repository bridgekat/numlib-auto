/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces

/-! # Global gradient approximation on affine tetrahedral meshes -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem tetraSeminorm_sq_eq_sum {Ω : Opens V} {I J : Type*} [Fintype I] [Finite J]
    (M : AffineCellPartition Ω I J) {m : ℕ} {u : V → ℝ} (hu : MemSobolev u m 2 Ω volume) :
    (sobolevSeminorm u m 2 Ω volume).toReal ^ 2 =
      ∑ i, (sobolevSeminorm u m 2 (M.cell i) volume).toReal ^ 2 := by
  have h := sobolevSeminorm_rpow_eq_sum ENNReal.ofNat_ne_top M.cell_le M.cell_disjoint
    M.iUnion_cell_ae_eq hu
  have hr : sobolevSeminorm u m 2 Ω volume ^ (2 : ℕ) =
      ∑ i, sobolevSeminorm u m 2 (M.cell i) volume ^ (2 : ℕ) := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast]
      using h
  have hreal := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top)] at hreal
  simpa only [ENNReal.toReal_pow] using hreal

private theorem tetraCombine_gradient {Ω : Opens V} {I J : Type*} [Fintype I] [Finite J]
    (M : AffineCellPartition Ω I J) {m : ℕ} (hm : 1 ≤ m)
    {u v : V → ℝ} (hu : MemSobolev u m 2 Ω volume) (hv : MemSobolev v 1 2 Ω volume)
    (localInterp : I → V → ℝ)
    (he : ∀ i, EqOn v (localInterp i) (M.cell i : Set V)) {A : ℝ} (hA : 0 ≤ A)
    (hloc : ∀ i, sobolevSeminorm (u - localInterp i) 1 2 (M.cell i) volume ≤
      ENNReal.ofReal A * sobolevSeminorm u m 2 (M.cell i) volume) :
    (sobolevSeminorm (u - v) 1 2 Ω volume).toReal ≤
      A * (sobolevSeminorm u m 2 Ω volume).toReal := by
  have hw : MemSobolev (u - v) 1 2 Ω volume := (hu.mono_order (by exact_mod_cast hm)).sub hv
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [tetraSeminorm_sq_eq_sum M hw, mul_pow, tetraSeminorm_sq_eq_sum M hu, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : (u - v) =ᵐ[volume.restrict (M.cell i : Set V)] u - localInterp i := by
    filter_upwards [ae_restrict_mem (M.cell i).isOpen.measurableSet] with x hx
    change u x - v x = u x - localInterp i x
    rw [he i hx]
  have hl := hloc i
  rw [← sobolevSeminorm_congr_ae ha] at hl
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hreal
  simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2

private theorem tetraCell_coeff_le {k : ℕ} (C h β d ρ : ℝ)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hρ : 0 < ρ)
    (hh : d ≤ h) (hβ : d ≤ β * ρ) :
    C * d ^ (k + 1) / ρ ≤ C * β * h ^ k := by
  have hb : 0 ≤ β := (div_nonneg hd hρ.le).trans ((div_le_iff₀ hρ).2 hβ)
  have h₁ : d / ρ ≤ β := (div_le_iff₀ hρ).2 hβ
  have h₂ : d ^ k ≤ h ^ k := pow_le_pow_left₀ hd hh _
  calc
    _ = C * (d / ρ * d ^ k) := by rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ C * (β * h ^ k) := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (pow_nonneg hd _) hb) hC
    _ = _ := by ring

namespace PoissonTetrahedralMesh

variable {Ω : Opens V} {I : Type*}

/-- The global affine tetrahedral $P_1$ interpolant has first-order
gradient accuracy under a common diameter bound and shape-ratio bound. -/
theorem p1Interpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u 2 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - M.p1Interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h * (sobolevSeminorm u 2 2 Ω volume).toReal := by
  obtain ⟨C, hC, h₁⟩ := poissonTetrahedronP1Interpolate_affine_bound (m := 1) (by decide)
  refine ⟨C, hC, ?_⟩
  intro M _ h β hh hβ c ρ hρ hb hd hs u hu hcont
  let g (i : I) := poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) u
  refine tetraCombine_gradient M.partition (by decide) hu (M.p1Interpolate_memSobolev u 2) g
    (fun i => (M.p1Interpolate_eqOn u i).mono subset_closure) (by positivity) fun i => ?_
  have hloc := h₁ (M.linear i) (M.origin i) (M.partition.cell i)
    (poissonAffineTetrahedron_image (M.linear i) (M.origin i)) (hρ i) (hb i) u
    (hu.mono_set (M.cell_le i))
    (hcont.mono (closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))))
  have hcoef := tetraCell_coeff_le (k := 1) C h β (Metric.diam (M.partition.cell i : Set V))
    (ρ i) hC Metric.diam_nonneg (hρ i) (hd i) (hs i)
  exact hloc.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hcoef)) le_rfl)

/-- The global affine tetrahedral $P_2$ interpolant has second-order
gradient accuracy under a common diameter bound and shape-ratio bound. -/
theorem p2Interpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u 3 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - M.p2Interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h ^ 2 * (sobolevSeminorm u 3 2 Ω volume).toReal := by
  obtain ⟨C, hC, h₁⟩ := poissonTetrahedronP2Interpolate_affine_bound (m := 1) (by decide)
  refine ⟨C, hC, ?_⟩
  intro M _ h β hh hβ c ρ hρ hb hd hs u hu hcont
  let g (i : I) := poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) u
  refine tetraCombine_gradient M.partition (by decide) hu (M.p2Interpolate_memSobolev u 2) g
    (fun i => (M.p2Interpolate_eqOn u i).mono subset_closure) (by positivity) fun i => ?_
  have hloc := h₁ (M.linear i) (M.origin i) (M.partition.cell i)
    (poissonAffineTetrahedron_image (M.linear i) (M.origin i)) (hρ i) (hb i) u
    (hu.mono_set (M.cell_le i))
    (hcont.mono (closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))))
  have hcoef := tetraCell_coeff_le (k := 2) C h β (Metric.diam (M.partition.cell i : Set V))
    (ρ i) hC Metric.diam_nonneg (hρ i) (hd i) (hs i)
  exact hloc.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hcoef)) le_rfl)

end PoissonTetrahedralMesh

end
end ElmanSilvesterWathen.Chapter01
