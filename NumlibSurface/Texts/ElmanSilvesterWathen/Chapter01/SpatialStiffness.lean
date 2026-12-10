/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonMatrixRayleigh
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.SpatialNodalInverse

/-!
# Elman, Silvester and Wathen, Chapter 1: Stiffness scaling on tetrahedral and brick meshes

This module accompanies Chapter 1 of [elman2014finite]. Rayleigh and condition number bounds for a
homogeneous spatial stiffness matrix.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Rayleigh and condition number bounds for a homogeneous spatial stiffness matrix. -/
structure SpatialStiffnessBounds {N : Type*} [Fintype N] [DecidableEq N]
    (c C h : ℝ) (A : Matrix N N ℝ) : Prop where
  posDef : A.PosDef
  quadratic : ∀ a : N → ℝ, c * h ^ 3 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (A *ᵥ a) ∧
    a ⬝ᵥ (A *ᵥ a) ≤ C * h * (a ⬝ᵥ a)
  conditionNumber : Nonempty N → poissonMatrixConditionNumber A ≤ (C / c) * h⁻¹ ^ 2

variable {Ω : Opens V}
local notation "H₀" => SobolevEuclideanZero 3 1 2 Ω
local notation "H" => SobolevEuclidean 3 1 2 Ω

private theorem spatialPoincare_volume {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set V) ⊆ Metric.ball 0 R) (u : H₀) :
    ‖poissonVolumeValue u.val‖ ≤ Real.sqrt (1 + (2 * R) ^ 2) * gradNorm u.val := by
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))
  have hu : ‖poissonVolumeValue u.val‖ ≤ ‖u.val‖ := norm_fnL_apply_le _
  have hp := Elliptic.norm_sq_le_dirichletForm_self hR hΩ u.property
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at hp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hp

/-- Spatial stiffness scaling follows from the physical mass inequalities,
a uniform inverse estimate, and homogeneous Poincaré coercivity. -/
theorem spatialStiffnessBounds_of_inverse {N : Type*} [Fintype N] [DecidableEq N]
    {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S)
    (F : (N → ℝ) →ₗ[ℝ] H₀) (hB : ∀ i, (B i).val = F (Pi.single i 1))
    {c C h k R : ℝ} (hc : 0 < c) (hC : 0 < C) (hh : 0 < h)
    (hR : 0 ≤ R) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 R)
    (hMass : SpatialMassBounds c C h (poissonHomogeneousMassMatrix B))
    (hInv : ∀ a : N → ℝ, gradNorm (F a).val ^ 2 ≤
      (k / h) ^ 2 * ‖poissonVolumeValue (F a).val‖ ^ 2) :
    SpatialStiffnessBounds (c / (1 + (2 * R) ^ 2)) (max (k ^ 2) 1 * C) h
      (poissonStiffness (poissonHomogeneousBasis B)) := by
  let B' := poissonHomogeneousBasis B
  let p := Real.sqrt (1 + (2 * R) ^ 2)
  have hpp : 0 < p := Real.sqrt_pos.2 (by positivity)
  have hP (u : H₀) : ‖poissonVolumeValue u.val‖ ≤ p * gradNorm u.val :=
    spatialPoincare_volume hR hΩ u
  have hPD : (poissonStiffness B').PosDef :=
    poissonStiffness_posDef_of_poincare B' p fun u => by
      obtain ⟨v, hv, he⟩ := Submodule.mem_map.1 u.property
      rw [← he]
      exact hP v
  have hq (a : N → ℝ) :
      ((c / (1 + (2 * R) ^ 2)) * h ^ 3 * (a ⬝ᵥ a)) ≤ a ⬝ᵥ (poissonStiffness B' *ᵥ a) ∧
        a ⬝ᵥ (poissonStiffness B' *ᵥ a) ≤ (max (k ^ 2) 1 * C) * h * (a ⬝ᵥ a) := by
    have he : (∑ i, a i • (B' i : H)) = (F a).val :=
      poissonHomogeneousBasis_sum B F hB a
    rw [poissonStiffness_quadratic, he]
    have hm := hMass a
    rw [poissonHomogeneousMassMatrix, poissonMassMatrix_quadratic, he] at hm
    have hn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
    constructor
    · have hp := pow_le_pow_left₀ (norm_nonneg _) (hP (F a)) 2
      have hpsq : p ^ 2 = 1 + (2 * R) ^ 2 := Real.sq_sqrt (by positivity)
      rw [mul_pow, hpsq] at hp
      calc
        _ = (c * h ^ 3 * (a ⬝ᵥ a)) / (1 + (2 * R) ^ 2) := by ring
        _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by
          rw [mul_comm _ (1 + (2 * R) ^ 2)]
          exact hm.1.trans hp)
    · refine (hInv a).trans ((mul_le_mul_of_nonneg_left hm.2 (sq_nonneg _)).trans ?_)
      have hcancel : (k / h) ^ 2 * (C * h ^ 3 * (a ⬝ᵥ a)) =
          k ^ 2 * C * h * (a ⬝ᵥ a) := by field_simp [hh.ne']
      rw [hcancel]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC.le) hh.le) hn
  refine ⟨hPD, hq, fun hn => ?_⟩
  let _ := hn
  refine (poissonMatrixConditionNumber_le_of_rayleigh hPD (by positivity) (by positivity)
    hq).trans_eq ?_
  field_simp [hc.ne', hh.ne']

universe u

namespace PoissonTetrahedralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

/-- The Dirichlet stiffness matrix in the physical free linear tetrahedral basis. -/
def p1Stiffness [Finite I] :
    Matrix (M.freeNodes SimplexLagrange.p1Node) (M.freeNodes SimplexLagrange.p1Node) ℝ :=
  poissonStiffness (poissonHomogeneousBasis M.p1NodalBasis)

/-- The Dirichlet stiffness matrix in the physical free quadratic tetrahedral basis. -/
def p2Stiffness [Finite I] :
    Matrix (M.freeNodes SimplexLagrange.p2Node) (M.freeNodes SimplexLagrange.p2Node) ℝ :=
  poissonStiffness (poissonHomogeneousBasis M.p2NodalBasis)

end PoissonTetrahedralMesh

namespace PoissonBrickMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)
  {k : ℕ} (F : PoissonBrickNodalFamily k)

local notation "N" => AffineNodalAssembly.freeNodes (M.nodalAssembly F)

/-- The Dirichlet stiffness matrix in the physical free brick basis. -/
def stiffness [Finite I] : Matrix N N ℝ :=
  poissonStiffness (poissonHomogeneousBasis ((M.nodalAssembly F).basis (by decide)))

end PoissonBrickMesh

private theorem spatialInverse_mono {h x y k K : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hK : k ≤ K) (hy : 0 ≤ y) (hi : x ≤ (k / h) ^ 2 * y) :
    x ≤ (K / h) ^ 2 * y :=
  hi.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hk hh.le) (div_le_div_of_nonneg_right hK hh.le) 2) hy)

set_option maxHeartbeats 1200000 in
-- The four mesh-dependent bases carry independent finite index instances.
/-- **Remark 1.35** of [elman2014finite]. On a shape-regular quasi-uniform
spatial mesh, the Dirichlet stiffness matrix has Rayleigh bounds of orders
$h^3$ and $h$, and its spectral condition number grows at most like $h^{-2}$. -/
theorem remark_1_35 {θ R : ℝ} (hθ : 0 < θ) (hR : 0 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I) [Fintype I]
        [Fintype (M.freeNodes SimplexLagrange.p1Node)]
        [Fintype (M.freeNodes SimplexLagrange.p2Node)]
        [DecidableEq (M.freeNodes SimplexLagrange.p1Node)]
        [DecidableEq (M.freeNodes SimplexLagrange.p2Node)] {h : ℝ},
        (Ω : Set V) ⊆ Metric.ball 0 R → SpatialMeshScale M.partition θ h →
          SpatialStiffnessBounds c C h M.p1Stiffness ∧
            SpatialStiffnessBounds c C h M.p2Stiffness) ∧
      (∀ {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I) [Finite I]
        [Fintype (M.nodalAssembly poissonQ1BrickFamily).freeNodes]
        [Fintype (M.nodalAssembly poissonQ2BrickFamily).freeNodes]
        [DecidableEq (M.nodalAssembly poissonQ1BrickFamily).freeNodes]
        [DecidableEq (M.nodalAssembly poissonQ2BrickFamily).freeNodes] {h : ℝ},
        (Ω : Set V) ⊆ Metric.ball 0 R → SpatialMeshScale M.partition θ h →
          SpatialStiffnessBounds c C h (M.stiffness poissonQ1BrickFamily) ∧
            SpatialStiffnessBounds c C h (M.stiffness poissonQ2BrickFamily)) := by
  obtain ⟨c, C, hc, hC, hmT, hmB⟩ := quasiUniformMassBounds_spatial.{u} hθ
  obtain ⟨k₁, hk₁, hi₁⟩ := poissonTetrahedralP1Expansion_inverse.{u} hθ
  obtain ⟨k₂, hk₂, hi₂⟩ := poissonTetrahedralP2Expansion_inverse.{u} hθ
  obtain ⟨k₃, hk₃, hi₃⟩ := poissonBrickExpansion_inverse.{u} poissonQ1BrickFamily hθ
  obtain ⟨k₄, hk₄, hi₄⟩ := poissonBrickExpansion_inverse.{u} poissonQ2BrickFamily hθ
  let K := max (max k₁ k₂) (max k₃ k₄)
  have hk₁' : k₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk₂' : k₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk₃' : k₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₄' : k₄ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c / (1 + (2 * R) ^ 2), max (K ^ 2) 1 * C, by positivity,
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hC, ?_, ?_⟩
  · intro Ω I M _ _ _ _ _ h hΩ hs
    exact ⟨spatialStiffnessBounds_of_inverse M.p1NodalBasis M.p1FreeExpansion M.p1NodalBasis_apply
        hc hC hs.positive hR hΩ (hmT M hs).1
        (fun a => spatialInverse_mono hs.positive hk₁ hk₁' (sq_nonneg _) (hi₁ M hs a)),
      spatialStiffnessBounds_of_inverse M.p2NodalBasis M.p2FreeExpansion M.p2NodalBasis_apply
        hc hC hs.positive hR hΩ (hmT M hs).2
        (fun a => spatialInverse_mono hs.positive hk₂ hk₂' (sq_nonneg _) (hi₂ M hs a))⟩
  · intro Ω I M _ _ _ _ _ h hΩ hs
    let E₁ := M.nodalAssembly poissonQ1BrickFamily
    let E₂ := M.nodalAssembly poissonQ2BrickFamily
    exact ⟨spatialStiffnessBounds_of_inverse (E₁.basis (by decide))
        (E₁.freeExpansion (by decide))
        (E₁.basis_apply (by decide)) hc hC hs.positive hR hΩ (hmB M hs).1
        (fun a => spatialInverse_mono hs.positive hk₃ hk₃' (sq_nonneg _) (hi₃ M hs a)),
      spatialStiffnessBounds_of_inverse (E₂.basis (by decide)) (E₂.freeExpansion (by decide))
        (E₂.basis_apply (by decide)) hc hC hs.positive hR hΩ (hmB M hs).2
        (fun a => spatialInverse_mono hs.positive hk₄ hk₄' (sq_nonneg _) (hi₄ M hs a))⟩

end
end ElmanSilvesterWathen.Chapter01
