/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicGalerkinApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SpatialSobolevBoundary

/-! # The homogeneous weak Poisson problem on the cubic mesh -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace SobolevMultiIndex

noncomputable section

local notation "V" => FlowSpace 3
local notation "B" => (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))

private theorem poissonBrickDomain_regularOpen (n : ℕ) {h : ℝ} (hh : 0 < h) :
    interior (closure (poissonUniformBrickDomain n h : Set V)) =
      (poissonUniformBrickDomain n h : Set V) := by
  let a : Fin 3 → ℝ := fun _ => 0
  let b : Fin 3 → ℝ := fun _ => ((n : ℝ) + 1) * h
  change interior (closure (axisBox a b : Set V)) = (axisBox a b : Set V)
  have hpos (i : Fin 3) : a i < b i := by dsimp [a, b]; positivity
  refine ((convex_axisBox a b).interior_closure_eq_interior_of_nonempty_interior ?_).trans
    (axisBox a b).isOpen.interior_eq
  rw [(axisBox a b).isOpen.interior_eq]
  exact ⟨WithLp.toLp 2 (fun i => (a i + b i) / 2), mem_axisBox.2 (fun i => by
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
    constructor <;> linarith only [hpos i])⟩

/-- Every cubic-grid $H^2$ function in the homogeneous energy space has a
continuous representative that vanishes on the full physical boundary. -/
theorem poissonBrickH2_continuous_zeroBoundary (n : ℕ) {h : ℝ} (hh : 0 < h)
    (u : SobolevEuclidean 3 2 2 (poissonUniformBrickDomain n h))
    (hu : poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h)) :
    ∃ v : V → ℝ, Continuous v ∧
      fn u =ᵐ[volume.restrict (poissonUniformBrickDomain n h : Set V)] v ∧
      EqOn v 0 (frontier (poissonUniformBrickDomain n h : Set V)) := by
  let D := poissonUniformBrickDomain n h
  have hExt : IsSobolevExtensionDomainAll 3 D :=
    isSobolevExtensionDomainAll_axisBox (fun _ => 0) (fun _ => ((n : ℝ) + 1) * h)
      (fun _ => by positivity)
  exact poissonH2_continuous_zeroBoundary (poissonBrickDomain_regularOpen n hh) hExt u hu

set_option maxHeartbeats 650000 in
-- The energy-space coercions and the tensor seminorm comparison elaborate together.
/-- Uniform first-order error for the cubic $Q_1$ Galerkin solution of
the homogeneous weak Poisson problem with an $H^2$ solution. -/
theorem poissonBrickQ1Galerkin_weak_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (hh : 0 < h),
      let D := poissonUniformBrickDomain n h
      ∀ (f : Lp ℝ 2 (volume.restrict (D : Set V))) (u : SobolevEuclidean 3 2 2 D)
        (uh : poissonBrickQ1NodalSpace n hh),
        poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 D →
        Elliptic.IsWeakSolution (Elliptic.dirichletForm D) (SobolevEuclideanZero 3 1 2 D)
          (poissonH2InEnergy u) f →
        (∀ z : poissonBrickQ1NodalSpace n hh,
          Elliptic.dirichletForm D uh.val.val z.val.val = Elliptic.load D f z.val.val) →
        gradNorm (poissonH2InEnergy u - uh.val.val) ≤ C * h * ‖u‖ := by
  obtain ⟨C, hC, hG⟩ := poissonBrickQ1Galerkin_gradient_bound
  let K : ℝ := ∑ m : Fin 2 → Fin 3, ‖basisCoordProd B m‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C * K, mul_nonneg hC hK, fun n h hh => ?_⟩
  intro D f u uh hu hw hh'
  obtain ⟨v, hv, hae, hz⟩ := poissonBrickH2_continuous_zeroBoundary n hh u hu
  have hO (z : poissonBrickQ1NodalSpace n hh) :
      Elliptic.dirichletForm D (poissonH2InEnergy u - uh.val.val) z.val.val = 0 := by
    have hexact : Elliptic.dirichletForm D (poissonH2InEnergy u) z.val.val =
        Elliptic.load D f z.val.val := hw z.val.val z.val.property
    rw [map_sub, sub_apply, hexact, hh' z, sub_self]
  have hM : MemSobolev v 2 2 D volume := (memSobolev_fn u).congr_ae hae
  have hgrad := hG n h hh v hM hv.continuousOn hz (poissonH2InEnergy u) hae uh hO
  have hsemi : (sobolevSeminorm v 2 2 D volume).toReal ≤ K * ‖u‖ := by
    rw [← sobolevSeminorm_congr_ae hae]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (sobolevSeminorm_fn_le u (n := 2) le_rfl)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
      ENNReal.toReal_ofReal (norm_nonneg u), K] using hb
  exact hgrad.trans (by
    calc C * h * (sobolevSeminorm v 2 2 D volume).toReal ≤ C * h * (K * ‖u‖) :=
          mul_le_mul_of_nonneg_left hsemi (mul_nonneg hC hh.le)
      _ = C * K * h * ‖u‖ := by ring)

end
end ElmanSilvesterWathen.Chapter02
