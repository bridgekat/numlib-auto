/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.PiLp
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinCoarseInverse

/-! # Galerkin coarse inverse estimates on conforming rectangular meshes -/

open Matrix MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V} {E I : Type*} [Fintype E] [Nonempty E] [Fintype I]

local notation "H" => SobolevEuclidean 2 1 2 Ω

/-- The geometric quasi-uniform mass bound remains valid on the actual
free nodal block of a conforming rectangular mesh. -/
theorem coarseFineInverseDifference_rectangular_mass
    (M : PoissonRectangleQ1Mesh Ω E) (free : I ↪ M.Vertex)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hsize : ∀ e, ρ * M.meshSize ≤ (M.cells e).size)
    (hshape : ∀ e, (M.cells e).aspect ≤ β) (x : I → ℝ) :
    let φ (i : I) : H := poissonQ1MassBasis M (free i)
    let c := (1 / (36 * β)) * ρ ^ 2
    c * M.meshSize ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ (convectionDiffusionMassMatrix Ω φ *ᵥ x) := by
  classical
  have hmesh : 0 < M.meshSize := by
    let e : E := Classical.choice inferInstance
    exact (M.cells e).width_pos.trans_le ((le_max_left _ _).trans (M.size_le_meshSize e))
  let Q := poissonMassMatrix (poissonQ1MassBasis M)
  have hQ (z : M.Vertex → ℝ) :
      (1 / (36 * β)) * (ρ * M.meshSize) ^ 2 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z) ∧
        z ⬝ᵥ (Q *ᵥ z) ≤ M.meshSize ^ 2 * (z ⬝ᵥ z) :=
    proposition_1_30_rectangular M hβ (mul_nonneg hρ.le hmesh.le) hsize hshape z
  have h := (planarMassScaling_submatrix Q free hQ x).1
  have hm : convectionDiffusionMassMatrix Ω (fun i : I => (poissonQ1MassBasis M (free i) : H)) =
      Q.submatrix free free := by
    ext i j
    rfl
  dsimp only
  rw [hm, ← dotProduct_self_eq_norm_sq]
  convert h using 1
  ring

/-- Every fine-grid coefficient load is the pairing with a physical
$L^2$ load in the free finite element span. Its $L^2$ norm obeys the
geometric form of Lemma 2.8. -/
theorem coarseFineInverseDifference_rectangular_volume_load
    (M : PoissonRectangleQ1Mesh Ω E) (free : I ↪ M.Vertex)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hsize : ∀ e, ρ * M.meshSize ≤ (M.cells e).size)
    (hshape : ∀ e, (M.cells e).aspect ≤ β) (y : I → ℝ) :
    let c := (1 / (36 * β)) * ρ ^ 2
    ∃ f : poissonL2 Ω,
      (∀ i, ⟪f, poissonVolumeValue (poissonQ1MassBasis M (free i) : H)⟫_ℝ = y i) ∧
      M.meshSize * ‖f‖ ≤ ‖WithLp.toLp 2 y‖ / Real.sqrt c := by
  classical
  intro c
  let b := poissonFreeNodalBasis (poissonQ1MassBasis M) free
  let Q := poissonMassMatrix b
  let a := Q⁻¹ *ᵥ y
  let f := poissonVolumeValue (∑ j, a j • (b j : H))
  have hb (j : I) : (b j : H) = (poissonQ1MassBasis M (free j) : H) :=
    Module.Basis.coe_span_apply _ j
  have hQ : Q = convectionDiffusionMassMatrix Ω
      (fun i : I => (poissonQ1MassBasis M (free i) : H)) := by
    ext i j
    change ⟪poissonVolumeValue (b j : H), poissonVolumeValue (b i : H)⟫_ℝ = _
    rw [hb, hb]
    rfl
  have hm (x : I → ℝ) :
      c * M.meshSize ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    rw [hQ]
    exact coarseFineInverseDifference_rectangular_mass M free hβ hρ hsize hshape x
  have hmesh : 0 < M.meshSize := by
    let e : E := Classical.choice inferInstance
    exact (M.cells e).width_pos.trans_le ((le_max_left _ _).trans (M.size_le_meshSize e))
  have hc : 0 < c := by dsimp [c]; positivity
  have hunit := (isUnit_iff_isUnit_det Q).mp (poissonMassMatrix_posDef b).isUnit
  have hy : Q *ᵥ a = y := by
    rw [show a = Q⁻¹ *ᵥ y from rfl, mulVec_mulVec, mul_nonsing_inv Q hunit, one_mulVec]
  have hload (i : I) : ⟪f, poissonVolumeValue (b i : H)⟫_ℝ = y i := by
    have h := poissonMassMatrix_bilinear b a (Pi.single i (1 : ℝ))
    simpa [f, dotProduct, Pi.single_apply, show poissonMassMatrix b *ᵥ a = y from hy] using h.symm
  refine ⟨f, fun i => hb i ▸ hload i, ?_⟩
  simpa only [f, hload] using Chapter02.poissonMass_to_load b hc hmesh hm a

variable {E' J : Type*} [Fintype E'] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 1200000 in
-- Both fitted bases share the trace, but their coefficients and matrix dimensions differ.
/-- **Section 7.3.4** of [elman2014finite]. The Galerkin inverse bound
on nested rectangular spaces uses the geometric mass constant and
Poincaré on the physical homogeneous trace space. -/
theorem coarseFineInverseDifference_rectangular
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (M : PoissonRectangleQ1Mesh Ω E) (Mc : PoissonRectangleQ1Mesh Ω E')
    (free : I ↪ M.Vertex) (freec : J ↪ Mc.Vertex)
    (F : Matrix I I ℝ) (Fc : Matrix J J ℝ) (P : Matrix I J ℝ)
    {β ρ L : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hsize : ∀ e, ρ * M.meshSize ≤ (M.cells e).size)
    (hshape : ∀ e, (M.cells e).aspect ≤ β)
    (u lift : H) (y : I → ℝ) :
    let φ (i : I) : H := poissonQ1MassBasis M (free i)
    let ψ (j : J) : H := poissonQ1MassBasis Mc (freec j)
    let C := (1 / (36 * β)) * ρ ^ 2
    let tr := poissonBoundaryTrace T Γ
    let uf := lift + convectionDiffusionReconstruct φ (F⁻¹ *ᵥ y)
    let uc := lift + convectionDiffusionReconstruct ψ (Fc⁻¹ *ᵥ (Pᵀ *ᵥ y))
    (∀ j, ψ j = convectionDiffusionReconstruct φ (fun i => P i j)) →
    (∀ i, φ i ∈ tr.ker) →
    (∀ z : tr.ker, ‖poissonVolumeValue (z : H)‖ ≤ L * gradNorm (z : H)) →
    ‖WithLp.toLp 2 ((F⁻¹ - P * Fc⁻¹ * Pᵀ) *ᵥ y)‖ ≤
      L * (Real.sqrt (C * M.meshSize ^ 2))⁻¹ *
        (gradNorm (uf - u) + gradNorm (uc - u)) := by
  intro φ ψ C tr uf uc hP hφ hPoincare
  have hmesh : 0 < M.meshSize := by
    let e : E := Classical.choice inferInstance
    exact (M.cells e).width_pos.trans_le ((le_max_left _ _).trans (M.size_le_meshSize e))
  have hC : 0 < C * M.meshSize ^ 2 := by dsimp [C]; positivity
  have hrec (x : I → ℝ) : convectionDiffusionReconstruct φ x ∈ tr.ker := by
    change (∑ i, x i • φ i) ∈ tr.ker
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)
  have hm : uf - uc ∈ tr.ker := by
    change lift + convectionDiffusionReconstruct φ (F⁻¹ *ᵥ y) -
      (lift + convectionDiffusionReconstruct ψ (Fc⁻¹ *ᵥ (Pᵀ *ᵥ y))) ∈ tr.ker
    rw [add_sub_add_left_eq_sub,
      ← convectionDiffusionReconstruct_prolongation φ ψ P hP]
    exact Submodule.sub_mem _ (hrec _) (hrec _)
  exact coarseFineInverseDifference_bound Ω φ ψ F Fc P hP hC hL
    (fun x => coarseFineInverseDifference_rectangular_mass M free hβ hρ hsize hshape x)
    u lift y (hPoincare ⟨uf - uc, hm⟩)

end
end ElmanSilvesterWathen.Chapter07
