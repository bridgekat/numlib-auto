/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareLevelPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLinePencil
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03

/-! # Physical streamline level matrices on the dyadic unit square -/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "h[" m "," l "]" => poissonSquareLevelWidth m l 1

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The actual uniform cell width goes to zero under dyadic refinement. -/
theorem squareStreamlineLevelWidth_tendsto (m : ℕ) :
    Tendsto (fun l => h[m,l]) atTop (𝓝 0) := by
  have h (l : ℕ) : h[m,l] = h[m,0] * (1 / 2 : ℝ) ^ l := by
    induction l with
    | zero => rw [pow_zero, mul_one]
    | succ l ih =>
      rw [show h[m,l + 1] = h[m,l] / 2 from poissonSquareLevelSize_meshWidth m l 1,
        ih, pow_succ]
      ring
  have ht : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  simpa only [← h, mul_zero] using ht.const_mul h[m,0]

/-- Ordering the actual horizontal lines by their vertical coordinate is
exactly the ascending second tensor index of the square nodal basis. -/
theorem squareStreamlineLevel_horizontalOrder (m l : ℕ) (i j : N[m,l]) :
    ((squareLevelMesh m l).interiorEmbedding i).val 1 <
      ((squareLevelMesh m l).interiorEmbedding j).val 1 ↔ i.2 < j.2 := by
  rw [(squareLevelMesh m l).interiorEmbedding_val, (squareLevelMesh m l).interiorEmbedding_val]
  change ((i.2 : ℝ) + 1) * h[m,l] < ((j.2 : ℝ) + 1) * h[m,l] ↔ i.2 < j.2
  rw [mul_lt_mul_iff_left₀ (poissonSquareLevelWidth_pos m l), add_lt_add_iff_right]
  exact_mod_cast (Iff.rfl : (i.2 : ℕ) < (j.2 : ℕ) ↔ i.2 < j.2)

/-- The physical square level matrix with uniform streamline coefficient.
The wind points in the first coordinate direction when the speed is positive. -/
def squareStreamlineLevelMatrix (m l : ℕ) (ε speed δ : ℝ) : Matrix N[m,l] N[m,l] ℝ :=
  ε • poissonSquareQ1Stencil (poissonSquareLevelSize m l) +
    squareQ1TransportStencil (poissonSquareLevelSize m l) h[m,l] (planeVector speed 0) δ

private theorem squareStreamline_gram_aux {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (ε δ : ℝ) (w : V) :
    let Ω := poissonUniformSquareDomain n h
    let φ (i : Fin n × Fin n) : H[Ω] := poissonQ1MassBasis M.mesh (M.interiorEmbedding i)
    (uniformStreamlineForm (constantTransportWind Ω w) ε δ).gramMatrix φ =
      ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w δ := by
  intro Ω φ
  let W := constantTransportWind Ω w
  have hW : (W : V → V) =ᵐ[volume.restrict (Ω : Set V)] fun _ => w :=
    MemLp.coeFn_toLp (memLp_top_const w)
  rw [← Chapter06.PoissonUniformSquareMesh.streamlineMatrix_eq_stencil M ε δ w W hW]
  let P := streamlineRectangularDirichletPartition M.mesh.toPoissonRectanglePartition
  ext i j
  simp only [SesqForm.gramMatrix_apply, uniformStreamlineForm_apply, streamlineDiffusionMatrix,
    Matrix.add_apply, convectionDiffusionMatrix, streamlineDiffusionStabilization,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 2
  exact (streamlineCellSource_sum_inner P (windDerivative Ω W (φ j))
    (windDerivative Ω W (φ i))).symm

/-- The tensor stencil at each constructed square level is the actual
uniform streamline form in its physical nodal basis. -/
theorem squareStreamlineLevelMatrix_gram (m l : ℕ) (ε speed δ : ℝ) :
    squareStreamlineLevelMatrix m l ε speed δ =
      (uniformStreamlineForm (constantTransportWind G (planeVector speed 0)) ε δ).gramMatrix
        (fun i => (poissonSquareLevelBasis m l i).val) := by
  let n := poissonSquareLevelSize m l
  let h := h[m,l]
  let M := squareLevelMesh m l
  let w := planeVector speed 0
  let Ω := poissonUniformSquareDomain n h
  have aux (X : Opens V) (he : Ω = X) :
      (uniformStreamlineForm (constantTransportWind X w) ε δ).gramMatrix
        (fun i : Fin n × Fin n => (he ▸
          (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) : H[Ω]))) =
        ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w δ := by
    subst X
    exact squareStreamline_gram_aux M ε δ w
  rw [squareStreamlineLevelMatrix, ← aux G (poissonSquareLevel_domain m l)]
  simp only [poissonSquareLevelBasis_val]
  rfl

/-- The common physical uniform streamline form is Galerkin compatible on
successive levels. This includes nonzero weights shared across the levels. -/
theorem squareStreamlineLevelMatrix_galerkin (m l : ℕ) (ε speed δ : ℝ) :
    let P := poissonSquareLevelProlong m l
    squareStreamlineLevelMatrix m l ε speed δ =
      Pᵀ * squareStreamlineLevelMatrix m (l + 1) ε speed δ * P := by
  intro P
  let b := poissonSquareLevelBasis m (l + 1)
  let c := poissonSquareLevelBasis m l
  let incl := Submodule.inclusion (poissonSquareLevelSpace_le_succ m l)
  let a := uniformStreamlineForm (constantTransportWind G (planeVector speed 0)) ε δ
  have hP (j : N[m,l]) : (c j).val = ∑ i, P i j • (b i).val := by
    have hcol (i : N[m,l + 1]) : P i j = b.repr (incl (c j)) i := by
      have hEq : P = poissonBasisProlongation c b incl :=
        (poissonSquareLevelBasis_prolong m l).symm
      rw [hEq, poissonBasisProlongation, LinearMap.toMatrix_apply]
    simp only [hcol, ← Submodule.coe_smul, ← Submodule.coe_sum, b.sum_repr]
    rfl
  have hg := galerkinCoarse_eq_rediscretization a.toLinearMap₁₂ (fun i => (b i).val) P
  simp_rw [← hP] at hg
  rw [squareStreamlineLevelMatrix_gram, squareStreamlineLevelMatrix_gram]
  exact hg

/-- The clipped physical streamline coefficient on a square level. Each
cell has this same coefficient for the constant horizontal wind. -/
def squareStreamlineLevelWeight (m l : ℕ) (ε speed : ℝ) : ℝ :=
  streamlineDiffusionParameter speed h[m,l] ε

/-- The scalar used on the whole square level is the physical centroid
coefficient (6.44) on each of its cells. -/
theorem squareStreamlineLevelWeight_cell (m l : ℕ) (ε speed : ℝ)
    (e : Fin (poissonSquareLevelSize m l + 1) × Fin (poissonSquareLevelSize m l + 1)) :
    let R := (poissonSquareLevelMesh m l).cells e
    let w := planeVector speed 0
    squareStreamlineLevelWeight m l ε speed =
      streamlineDiffusionParameter ‖w‖ (rectangleStreamlineLength R.width R.height w) ε := by
  intro R w
  have hw₀ : w 0 = speed := planeVector_zero_coord _ _
  have hw₁ : w 1 = 0 := planeVector_one_coord _ _
  have hn : ‖w‖ = |speed| := by
    simp [w, planeVector, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
  by_cases hs : speed = 0
  · simp only [squareStreamlineLevelWeight, hn, hs, abs_zero,
      streamlineDiffusionParameter_zero_wind]
  · have hlen : rectangleStreamlineLength R.width R.height w = h[m,l] := by
      rw [rectangleStreamlineLength, hw₀, hw₁, ite_eq_right hs,
        ite_eq_left (rfl : (0 : ℝ) = 0), hn, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hs)]
      change ((poissonSquareLevelMesh m l).cells e).width = _
      rw [poissonSquareLevelMesh_cells]
      rfl
    rw [squareStreamlineLevelWeight, hn, hlen]
    simp [streamlineDiffusionParameter, meshPecletNumber, AdvectionDiffusion.localPeclet, abs_abs]

/-- At fixed diffusivity the clipped coefficients vanish on all
sufficiently fine levels of the actual dyadic hierarchy. -/
theorem squareStreamlineLevelWeight_eventually_zero (m : ℕ) (ε speed : ℝ) :
    ∀ᶠ l in atTop, squareStreamlineLevelWeight m l ε speed = 0 := by
  have h : Tendsto (fun l => |speed| * h[m,l] / (2 * ε)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((squareStreamlineLevelWidth_tendsto m).const_mul |speed|).div_const (2 * ε)
  filter_upwards [h.eventually_lt_const zero_lt_one] with l hl
  change streamlineDiffusionParameter speed h[m,l] ε = 0
  unfold streamlineDiffusionParameter
  apply ite_eq_right
  exact not_lt_of_ge (show meshPecletNumber speed h[m,l] ε ≤ 1 from hl.le)

/-- At zero stabilization the level matrix is the physical Galerkin stencil. -/
theorem squareStreamlineLevelMatrix_zero (m l : ℕ) (ε speed : ℝ) :
    squareStreamlineLevelMatrix m l ε speed 0 =
      squareQ1LineMatrix (poissonSquareLevelSize m l) h[m,l] ε (planeVector speed 0) := rfl

/-- Every physical uniform streamline level has a strictly positive
coefficient quadratic form when diffusivity is positive and the
stabilization coefficient is nonnegative. -/
theorem squareStreamlineLevelMatrix_dotProduct_pos (m l : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (speed : ℝ) (x : N[m,l] → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (squareStreamlineLevelMatrix m l ε speed δ *ᵥ x) := by
  let φ (i : N[m,l]) : H[G] := (poissonSquareLevelBasis m l i).val
  let w := constantTransportWind G (planeVector speed 0)
  have hbase := squareQ1UnitSquareMatrix_dotProduct_pos (squareLevelMesh m l)
    (poissonSquareLevel_domain m l) hε (planeVector speed 0) x hx
  rw [← squareStreamlineLevelMatrix_zero, squareStreamlineLevelMatrix_gram] at hbase
  rw [squareStreamlineLevelMatrix_gram]
  change 0 < x ⬝ᵥ ((uniformStreamlineForm w ε δ).gramMatrix φ *ᵥ x)
  change 0 < x ⬝ᵥ ((uniformStreamlineForm w ε 0).gramMatrix φ *ᵥ x) at hbase
  rw [SesqForm.dotProduct_gramMatrix_mulVec_real, uniformStreamlineForm_apply,
    real_inner_self_eq_norm_sq]
  rw [SesqForm.dotProduct_gramMatrix_mulVec_real, uniformStreamlineForm_apply,
    zero_mul, add_zero] at hbase
  exact hbase.trans_le (le_add_of_nonneg_right (mul_nonneg hδ (sq_nonneg _)))

end

end ElmanSilvesterWathen.Chapter07
