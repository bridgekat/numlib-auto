/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil
import NumlibSurface.ElmanSilvesterWathen.Chapter06.RectangularTransportAssembly

/-!
# Elman, Silvester and Wathen, Chapter 6: Physical constant-wind square-grid stencils for streamline diffusion

This module accompanies Chapter 6 of [elman2014finite]. For constant wind, the physical rectangular
transport block has the one-dimensional mass, stiffness, and convection factors in (6.71).
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter02 Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 2

private def rectangleAxisFactor (d : Bool) (i : Fin 2) (c w : ℝ) (x : ℝ) : ℝ :=
  if d then rectangleAxisSlope i / w else rectangleAxisHat i c w x

private def rectangleAxisMoment (d e : Bool) (w : ℝ) (i j : Fin 2) : ℝ :=
  match d, e with
  | false, false => q1IntervalMass w i j
  | false, true => q1IntervalConvection i j
  | true, false => q1IntervalConvection j i
  | true, true => q1IntervalStiffness w i j

private theorem rectangleAxisFactor_translate (d : Bool) (i : Fin 2) (c w x : ℝ) :
    rectangleAxisFactor d i c w x =
      if d then deriv (q1PhysicalHat w i) (x - (c - w / 2))
      else q1PhysicalHat w i (x - (c - w / 2)) := by
  cases d
  · simp only [rectangleAxisFactor, Bool.false_eq_true, ite_false, rectangleAxisHat,
      q1PhysicalHat, poissonUnitIntervalHat_affine, q1ReferenceHat, rectangleAxisSlope]
    by_cases hi : i = 0 <;> simp [hi, sub_eq_add_neg]
  · simp only [rectangleAxisFactor, ite_true,
      (q1PhysicalHat_hasDerivAt w i _).deriv, rectangleAxisSlope, q1ReferenceSlope]

private theorem rectangleAxisMoment_eq (d e : Bool) (i j : Fin 2) (c w : ℝ) (hw : 0 < w) :
    (∫ x in c - w / 2..c + w / 2,
      rectangleAxisFactor d i c w x * rectangleAxisFactor e j c w x) =
      rectangleAxisMoment d e w i j := by
  simp_rw [rectangleAxisFactor_translate]
  let f : ℝ → ℝ := fun x =>
    (if d then deriv (q1PhysicalHat w i) x else q1PhysicalHat w i x) *
    (if e then deriv (q1PhysicalHat w j) x else q1PhysicalHat w j x)
  change (∫ x in c - w / 2..c + w / 2, f (x - (c - w / 2))) = _
  rw [intervalIntegral.integral_comp_sub_right, sub_self,
    show c + w / 2 - (c - w / 2) = w by ring]
  cases d <;> cases e
  · exact (q1IntervalMass_eq_integral hw.ne' i j).symm
  · exact (q1IntervalConvection_eq_integral hw.ne' i j).symm
  · simpa only [f, rectangleAxisMoment, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false,
      mul_comm] using (q1IntervalConvection_eq_integral hw.ne' j i).symm
  · exact (q1IntervalStiffness_eq_integral hw.ne' i j).symm

private def rectangleQ1DifferentialSlot (R : PoissonRectangle) (i : Fin 4) (d : Fin 3)
    (x : V) : ℝ :=
  ![rectangleQ1Shape R i x,
    fderiv ℝ (rectangleQ1Shape R i) x (EuclideanSpace.single 0 1),
    fderiv ℝ (rectangleQ1Shape R i) x (EuclideanSpace.single 1 1)] d

private theorem rectangleQ1DifferentialSlot_factor (R : PoissonRectangle) (i : Fin 4)
    (d : Fin 3) (x : V) :
    rectangleQ1DifferentialSlot R i d x =
      rectangleAxisFactor (decide (d = 1)) (poissonSquareCorner i).1 (R.center 0) R.width (x 0) *
      rectangleAxisFactor (decide (d = 2)) (poissonSquareCorner i).2
        (R.center 1) R.height (x 1) := by
  fin_cases d
  · rw [rectangleQ1DifferentialSlot, rectangleQ1Shape_eq_product]
    rfl
  · exact (rectangleQ1Shape_partials R i x).1
  · exact (rectangleQ1Shape_partials R i x).2

private theorem rectangleQ1DifferentialSlot_continuous (R : PoissonRectangle)
    (i : Fin 4) (d : Fin 3) :
    Continuous (rectangleQ1DifferentialSlot R i d) := by
  have he (a : Bool) (j : Fin 2) (c w : ℝ) : Continuous (rectangleAxisFactor a j c w) := by
    cases a
    · exact rectangleAxisHat_continuous j c w
    · exact continuous_const
  rw [show rectangleQ1DifferentialSlot R i d = _ from
    funext (rectangleQ1DifferentialSlot_factor R i d)]
  exact ((he _ _ _ _).comp (EuclideanSpace.proj 0).continuous).mul
    ((he _ _ _ _).comp (EuclideanSpace.proj 1).continuous)

private theorem rectangleQ1Moment_tensor (R : PoissonRectangle) (i j : Fin 4) (d e : Fin 3) :
    (∫ x in (R.cell : Set V),
      rectangleQ1DifferentialSlot R i d x * rectangleQ1DifferentialSlot R j e x) =
      rectangleAxisMoment (decide (d = 1)) (decide (e = 1)) R.width
        (poissonSquareCorner i).1 (poissonSquareCorner j).1 *
      rectangleAxisMoment (decide (d = 2)) (decide (e = 2)) R.height
        (poissonSquareCorner i).2 (poissonSquareCorner j).2 := by
  let p (x : ℝ) := rectangleAxisFactor (decide (d = 1))
    (poissonSquareCorner i).1 (R.center 0) R.width x *
    rectangleAxisFactor (decide (e = 1)) (poissonSquareCorner j).1 (R.center 0) R.width x
  let q (y : ℝ) := rectangleAxisFactor (decide (d = 2))
    (poissonSquareCorner i).2 (R.center 1) R.height y *
    rectangleAxisFactor (decide (e = 2)) (poissonSquareCorner j).2 (R.center 1) R.height y
  calc
    _ = ∫ x in (R.cell : Set V), p (x 0) * q (x 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change rectangleQ1DifferentialSlot R i d x * rectangleQ1DifferentialSlot R j e x =
          p (x 0) * q (x 1)
        rw [rectangleQ1DifferentialSlot_factor, rectangleQ1DifferentialSlot_factor]
        dsimp only [p, q]
        ring
    _ = _ := by
      rw [rectangle_integral_product]
      dsimp only [p, q]
      rw [rectangleAxisMoment_eq _ _ _ _ _ _ R.width_pos,
        rectangleAxisMoment_eq _ _ _ _ _ _ R.height_pos]

/-- For constant wind, the physical rectangular transport block has the
one-dimensional mass, stiffness, and convection factors in (6.71). -/
theorem rectangleQ1Transport_tensor (R : PoissonRectangle) (w : V) (δ : ℝ) (i j : Fin 4) :
    let a := poissonSquareCorner i
    let b := poissonSquareCorner j
    let mx := q1IntervalMass R.width a.1 b.1
    let my := q1IntervalMass R.height a.2 b.2
    let kx := q1IntervalStiffness R.width a.1 b.1
    let ky := q1IntervalStiffness R.height a.2 b.2
    let cx := q1IntervalConvection a.1 b.1
    let cy := q1IntervalConvection a.2 b.2
    let tx := q1IntervalConvection b.1 a.1
    let ty := q1IntervalConvection b.2 a.2
    rectangularQ1Transport R (fun _ => w) δ i j =
      w 0 * cx * my + w 1 * mx * cy +
        δ * (w 0 ^ 2 * kx * my + w 1 ^ 2 * mx * ky + w 0 * w 1 * (cx * ty + tx * cy)) := by
  dsimp only
  let U := rectangleQ1DifferentialSlot R j
  let Z := rectangleQ1DifferentialSlot R i
  have hUI (a b : Fin 3) :
      IntegrableOn (fun x => Z a x * U b x) (R.cell : Set V) :=
    integrableOn_rectangle R
      ((rectangleQ1DifferentialSlot_continuous R i a).mul
        (rectangleQ1DifferentialSlot_continuous R j b))
  let t (c : ℝ) (a b : Fin 3) (x : V) := c * (Z a x * U b x)
  let fA := t (w 0) 0 1
  let fB := t (w 1) 0 2
  let fC := t (δ * w 0 ^ 2) 1 1
  let fD := t (δ * w 1 ^ 2) 2 2
  let fE := t (δ * w 0 * w 1) 2 1
  let fG := t (δ * w 0 * w 1) 1 2
  let F := fA + fB + fC + fD + fE + fG
  have he : rectangularQ1Transport R (fun _ => w) δ i j = ∫ x in (R.cell : Set V), F x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [rectangularQ1WindDerivative, Fin.sum_univ_two, F, U, Z,
        Pi.add_apply, fA, fB, fC, fD, fE, fG, t, rectangleQ1DifferentialSlot,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
  rw [he]
  have hF (c : ℝ) (a b : Fin 3) :
      IntegrableOn (fun x => c * (Z a x * U b x)) (R.cell : Set V) := (hUI a b).const_mul c
  have hA : IntegrableOn fA (R.cell : Set V) := hF (w 0) 0 1
  have hB : IntegrableOn fB (R.cell : Set V) := hF (w 1) 0 2
  have hC : IntegrableOn fC (R.cell : Set V) := hF (δ * w 0 ^ 2) 1 1
  have hD : IntegrableOn fD (R.cell : Set V) := hF (δ * w 1 ^ 2) 2 2
  have hE : IntegrableOn fE (R.cell : Set V) := hF (δ * w 0 * w 1) 2 1
  have hG : IntegrableOn fG (R.cell : Set V) := hF (δ * w 0 * w 1) 1 2
  dsimp only [F]
  rw [integral_add' ((((hA.add hB).add hC).add hD).add hE) hG,
    integral_add' (((hA.add hB).add hC).add hD) hE,
    integral_add' ((hA.add hB).add hC) hD, integral_add' (hA.add hB) hC, integral_add' hA hB]
  simp only [fA, fB, fC, fD, fE, fG, t, integral_const_mul, U, Z, rectangleQ1Moment_tensor,
    Fin.reduceEq, decide_true, decide_false, rectangleAxisMoment]
  ring


private def q1LocalMass (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (q1IntervalMass h)

private def q1LocalStiffness (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (q1IntervalStiffness h)

private def q1LocalConvection : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of q1IntervalConvection

private def q1SquareTransportBlock (h : ℝ) (w : V) (δ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  let M := q1LocalMass h
  let K := q1LocalStiffness h
  let C := q1LocalConvection
  w 0 • (C ⊗ₖ M) + w 1 • (M ⊗ₖ C) +
    (δ * w 0 ^ 2) • (K ⊗ₖ M) + (δ * w 1 ^ 2) • (M ⊗ₖ K) +
    (δ * w 0 * w 1) • (C ⊗ₖ Cᵀ) + (δ * w 0 * w 1) • (Cᵀ ⊗ₖ C)

private theorem q1SquareTransportBlock_physical (R : PoissonRectangle) {h : ℝ}
    (hw : R.width = h) (hh : R.height = h) (w : V) (δ : ℝ) :
    rectangularQ1Transport R (fun _ => w) δ =
      (q1SquareTransportBlock h w δ).submatrix poissonSquareCorner poissonSquareCorner := by
  ext i j
  rw [rectangleQ1Transport_tensor, Matrix.submatrix_apply]
  dsimp only
  rw [hw, hh]
  simp only [q1SquareTransportBlock, q1LocalMass, q1LocalStiffness, q1LocalConvection,
    Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

private def q1AssembleAxis (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * A * (poissonInteriorAxisScatter n c)ᵀ

private theorem q1AssembleAxis_eq (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    q1AssembleAxis n A = tridiagonalToeplitz n (A 1 0) (A 0 0 + A 1 1) (A 0 1) := by
  ext i j
  rw [q1AssembleAxis, poissonAxisScatter_entry, tridiagonalToeplitz_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | ring

private theorem q1AssembleAxis_mass (n : ℕ) (h : ℝ) :
    q1AssembleAxis n (q1LocalMass h) = tridiagonalToeplitz n (h / 6) (2 * h / 3) (h / 6) := by
  rw [q1AssembleAxis_eq]
  simp only [q1LocalMass, Matrix.of_apply, q1IntervalMass_apply]
  norm_num
  congr <;> ring

private theorem q1AssembleAxis_stiffness (n : ℕ) (h : ℝ) :
    q1AssembleAxis n (q1LocalStiffness h) = tridiagonalToeplitz n (-1 / h) (2 / h) (-1 / h) := by
  rw [q1AssembleAxis_eq]
  simp only [q1LocalStiffness, Matrix.of_apply, q1IntervalStiffness_apply, q1ReferenceSlope]
  norm_num
  congr
  ring

private theorem q1AssembleAxis_convection (n : ℕ) :
    q1AssembleAxis n q1LocalConvection = tridiagonalToeplitz n (-1 / 2) 0 (1 / 2) := by
  rw [q1AssembleAxis_eq]
  norm_num [q1LocalConvection, q1IntervalConvection_apply, q1ReferenceSlope]

private theorem q1AssembleAxis_transpose (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    q1AssembleAxis n Aᵀ = (q1AssembleAxis n A)ᵀ := by
  ext i j
  simp only [q1AssembleAxis, transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← transpose_apply (_ * _ * _) i j, transpose_mul, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc]

/-- The constant-wind transport part on the free square grid is the tensor
combination of the one-dimensional tridiagonal matrix rows. -/
def squareQ1TransportStencil (n : ℕ) (h : ℝ) (w : V) (δ : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let M := tridiagonalToeplitz n (h / 6) (2 * h / 3) (h / 6)
  let K := tridiagonalToeplitz n (-1 / h) (2 / h) (-1 / h)
  let C := tridiagonalToeplitz n (-1 / 2) 0 (1 / 2)
  w 0 • (C ⊗ₖ M) + w 1 • (M ⊗ₖ C) +
    (δ * w 0 ^ 2) • (K ⊗ₖ M) + (δ * w 1 ^ 2) • (M ⊗ₖ K) +
    (δ * w 0 * w 1) • (C ⊗ₖ Cᵀ) + (δ * w 0 * w 1) • (Cᵀ ⊗ₖ C)

private theorem q1SquareTransportBlock_scatter (n : ℕ) (h : ℝ) (w : V) (δ : ℝ) :
    (∑ e : Fin (n + 1) × Fin (n + 1),
      let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
      S * q1SquareTransportBlock h w δ * Sᵀ) = squareQ1TransportStencil n h w δ := by
  have hTensor (A B : Matrix (Fin 2) (Fin 2) ℝ) :=
    poissonSquareQ1Assemble_tensor n A B
  change ∀ A B, _ = q1AssembleAxis n A ⊗ₖ q1AssembleAxis n B at hTensor
  simp only [q1SquareTransportBlock, squareQ1TransportStencil,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib,
    ← Finset.smul_sum, hTensor,
    q1AssembleAxis_mass, q1AssembleAxis_stiffness, q1AssembleAxis_transpose,
    q1AssembleAxis_convection]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 2200000 in
-- Identify the physical cell wind and then use the fitted mesh connectivity.
/-- **Equations (6.67) and (6.71)–(6.72)** of [elman2014finite].
The physical conforming constant-wind square-grid matrix, with boundary
nodes prescribed, has the exact tridiagonal tensor factors of the stencil. -/
theorem PoissonUniformSquareMesh.streamlineMatrix_eq_stencil {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (ε δ : ℝ) (w : V) (W : Lp V ⊤ (volume.restrict (poissonUniformSquareDomain n h : Set V)))
    (hW : (W : V → V) =ᵐ[volume.restrict (poissonUniformSquareDomain n h : Set V)] fun _ => w) :
    streamlineDiffusionMatrix ε W (fun _ => δ) (rectangularQ1CellWindDerivative M.mesh W)
      (fun i => ((poissonQ1MassBasis M.mesh) (M.interiorEmbedding i) :
        SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h))) =
      ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w δ := by
  classical
  rw [rectangularQ1_streamlineDiffusion_free_assembly]
  have hLoc (e : Fin (n + 1) × Fin (n + 1)) :
      rectangularQ1Transport (M.mesh.cells e) W δ =
        (q1SquareTransportBlock h w δ).submatrix poissonSquareCorner poissonSquareCorner := by
    have hEq : rectangularQ1Transport (M.mesh.cells e) W δ =
        rectangularQ1Transport (M.mesh.cells e) (fun _ => w) δ := by
      ext i j
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono (M.mesh.cell_le e) le_rfl) hW] with x hx
      simp only [rectangularQ1WindDerivative, hx]
    exact hEq.trans (q1SquareTransportBlock_physical _ (by rw [M.cells_eq]; rfl)
      (by rw [M.cells_eq]; rfl) w δ)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.submatrix_add, Matrix.submatrix_smul]
  rw [← poissonQ1Stiffness_assembly]
  have hphys : (poissonStiffness (poissonQ1MassBasis M.mesh)).submatrix
      M.interiorEmbedding M.interiorEmbedding = poissonSquareQ1Stencil n := by
    rw [← poissonFreeNodalStiffness_eq_submatrix]
    exact M.poissonSquarePhysicalStiffness_eq
  change ε • (poissonStiffness (poissonQ1MassBasis M.mesh)).submatrix
    M.interiorEmbedding M.interiorEmbedding + _ = _
  rw [hphys]
  simp_rw [hLoc]
  rw [M.submatrix_scatter_eq, q1SquareTransportBlock_scatter]


private theorem tridiagonalToeplitz_apply_offset {n : ℕ} {i j : Fin n} {d : Fin 3}
    (hd : (i : ℕ) + (d : ℕ) = (j : ℕ) + 1) (a b c : ℝ) :
    tridiagonalToeplitz n a b c i j = ![a, b, c] d := by
  rw [tridiagonalToeplitz_apply]
  fin_cases d
  · change (i : ℕ) + 0 = (j : ℕ) + 1 at hd
    split_ifs <;> first | rfl | omega
  · change (i : ℕ) + 1 = (j : ℕ) + 1 at hd
    split_ifs <;> first | rfl | omega
  · change (i : ℕ) + 2 = (j : ℕ) + 1 at hd
    split_ifs <;> first | rfl | omega

private theorem q1AssembledConvection_transpose (n : ℕ) :
    (tridiagonalToeplitz n (-1 / 2) 0 (1 / 2))ᵀ = -tridiagonalToeplitz n (-1 / 2) 0 (1 / 2) := by
  rw [tridiagonalToeplitz_transpose]
  ext i j
  simp only [tridiagonalToeplitz_apply, Matrix.neg_apply]
  split_ifs <;> norm_num

private theorem poissonSquareQ1Stencil_offset {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    {i j : Fin n × Fin n} {x y : Fin 3}
    (hx : (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1)
    (hy : (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1) :
    poissonSquareQ1Stencil n i j =
      intervalInteriorRow (q1IntervalStiffness h) x * intervalInteriorRow (q1IntervalMass h) y +
      intervalInteriorRow (q1IntervalMass h) x * intervalInteriorRow (q1IntervalStiffness h) y := by
  simp only [poissonSquareQ1Stencil, symmTridiagonalToeplitz_eq_tridiagonalToeplitz,
    Matrix.add_apply, Matrix.kroneckerMap_apply, tridiagonalToeplitz_apply_offset hx,
    tridiagonalToeplitz_apply_offset hy, intervalInteriorRow_stiffness, intervalInteriorRow_mass]
  fin_cases x <;> fin_cases y <;> norm_num <;> field_simp [hh] <;> ring

/-- **Figure 6.16** of [elman2014finite]. Each entry of the free square
matrix at offset $(x-1,y-1)$ is the source molecule coefficient at $(x,y)$. -/
theorem squareQ1TransportStencil_offset {n : ℕ} {h : ℝ} (hh : h ≠ 0) (ε δ : ℝ) (w : V)
    {i j : Fin n × Fin n} {x y : Fin 3}
    (hx : (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1)
    (hy : (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1) :
    (ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w δ) i j =
      convectionDiffusionMolecule h ε (w 0) (w 1) δ x y := by
  simp only [squareQ1TransportStencil, q1AssembledConvection_transpose,
    Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, smul_eq_mul,
    poissonSquareQ1Stencil_offset hh hx hy, tridiagonalToeplitz_apply_offset hx,
    tridiagonalToeplitz_apply_offset hy, convectionDiffusionMolecule, intervalInteriorRow_mass,
    intervalInteriorRow_stiffness, intervalInteriorRow_convection]
  ring


end
end ElmanSilvesterWathen.Chapter06
