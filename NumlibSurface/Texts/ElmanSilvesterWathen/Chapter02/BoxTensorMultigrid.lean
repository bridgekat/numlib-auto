/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Kronecker.Spectral
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BrickPhysicalStiffness

/-!
# Elman, Silvester and Wathen, Chapter 2: Physical brick tensor assembly on a box

The spacings in the three coordinate directions are independent. Local integration gives the
physical directional stiffness weights and the volume mass weight. Simultaneous dyadic refinement
uses the same trilinear prolongation in index coordinates. This material accompanies Chapter 2 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix MeasureTheory Set EuclideanSpace Multigrid
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "Corner" => (Fin 2 × Fin 2 × Fin 2)

/-- The physical brick centered at $c$ with a separate width on each coordinate axis. -/
def poissonBoxQ1Cell (c : V) (w : Fin 3 → ℝ) : Set V :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun k : Fin 3 => Icc (c k - w k / 2) (c k + w k / 2))

/-- The physical trilinear nodal hat for one of the eight corners. -/
def poissonBoxQ1Shape (c : V) (w : Fin 3 → ℝ) (i : Corner) (x : V) : ℝ :=
  rectangleAxisHat i.1 (c 0) (w 0) (x 0) *
    (rectangleAxisHat i.2.1 (c 1) (w 1) (x 1) * rectangleAxisHat i.2.2 (c 2) (w 2) (x 2))

private theorem boxShape_partials (c : V) (w : Fin 3 → ℝ) (i : Corner) (x : V) :
    fderiv ℝ (poissonBoxQ1Shape c w i) x (EuclideanSpace.single 0 1) =
      (rectangleAxisSlope i.1 / w 0) *
        (rectangleAxisHat i.2.1 (c 1) (w 1) (x 1) * rectangleAxisHat i.2.2 (c 2) (w 2) (x 2)) ∧
    fderiv ℝ (poissonBoxQ1Shape c w i) x (EuclideanSpace.single 1 1) =
      rectangleAxisHat i.1 (c 0) (w 0) (x 0) *
        ((rectangleAxisSlope i.2.1 / w 1) * rectangleAxisHat i.2.2 (c 2) (w 2) (x 2)) ∧
    fderiv ℝ (poissonBoxQ1Shape c w i) x (EuclideanSpace.single 2 1) =
      rectangleAxisHat i.1 (c 0) (w 0) (x 0) *
        (rectangleAxisHat i.2.1 (c 1) (w 1) (x 1) * (rectangleAxisSlope i.2.2 / w 2)) := by
  have h₀ := rectangleAxisHat_hasFDerivAt i.1 (c 0) (w 0) 0 x
  have h₁ := rectangleAxisHat_hasFDerivAt i.2.1 (c 1) (w 1) 1 (x : V)
  have h₂ := rectangleAxisHat_hasFDerivAt i.2.2 (c 2) (w 2) 2 (x : V)
  have hd := (h₀.mul (h₁.mul h₂)).fderiv
  change fderiv ℝ (poissonBoxQ1Shape c w i) x = _ at hd
  rw [hd]
  constructor
  · simp [EuclideanSpace.single, mul_comm]
  · constructor <;> simp [EuclideanSpace.single, mul_comm]

private theorem box_integral_product (c : V) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    (f₀ f₁ f₂ : ℝ → ℝ) :
    (∫ x in poissonBoxQ1Cell c w, f₀ (x 0) * (f₁ (x 1) * f₂ (x 2))) =
      (∫ x in c 0 - w 0 / 2..c 0 + w 0 / 2, f₀ x) *
        ((∫ x in c 1 - w 1 / 2..c 1 + w 1 / 2, f₁ x) *
         (∫ x in c 2 - w 2 / 2..c 2 + w 2 / 2, f₂ x)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let f : Fin 3 → ℝ → ℝ := ![f₀, f₁, f₂]
  let S (k : Fin 3) := Icc (c k - w k / 2) (c k + w k / 2)
  have hS (k : Fin 3) : c k - w k / 2 ≤ c k + w k / 2 := by linarith [hw k]
  change (∫ x in e ⁻¹' Set.univ.pi S, f₀ (x 0) * (f₁ (x 1) * f₂ (x 2))) = _
  refine ((PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => f₀ (y 0) * (f₁ (y 1) * f₂ (y 2))) (Set.univ.pi S)).trans ?_
  change (∫ x, _ ∂((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
    (Set.univ.pi S))) = _
  rw [Measure.restrict_pi_pi]
  have he (x : Fin 3 → ℝ) : f₀ (x 0) * (f₁ (x 1) * f₂ (x 2)) = ∏ k, f k (x k) := by
    simp [Fin.prod_univ_three, f, mul_assoc]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f]
  have hinterval (k : Fin 3) :
      (∫ t in S k, f k t) = ∫ t in c k - w k / 2..c k + w k / 2, f k t := by
    change (∫ t in Icc (c k - w k / 2) (c k + w k / 2), f k t) = _
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hS k)]
  change (∏ k, ∫ t in S k, f k t) = _
  simp_rw [hinterval]
  simp only [Fin.prod_univ_three, mul_assoc]
  rfl

private theorem isCompact_boxCell (c : V) (w : Fin 3 → ℝ) : IsCompact (poissonBoxQ1Cell c w) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  change IsCompact (e ⁻¹' Set.univ.pi (fun k => Icc (c k - w k / 2) (c k + w k / 2)))
  rw [← e.image_symm]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The local mass matrix obtained by integrating products of physical
trilinear shape functions. -/
def poissonBoxQ1ElementMass (c : V) (w : Fin 3 → ℝ) : Matrix Corner Corner ℝ :=
  fun i j => ∫ x in poissonBoxQ1Cell c w,
    poissonBoxQ1Shape c w i x * poissonBoxQ1Shape c w j x

/-- The local Galerkin stiffness matrix from the physical gradients of the
trilinear shape functions. -/
def poissonBoxQ1ElementStiffness (c : V) (w : Fin 3 → ℝ) : Matrix Corner Corner ℝ :=
  fun i j => ∫ x in poissonBoxQ1Cell c w,
    ∑ k : Fin 3, fderiv ℝ (poissonBoxQ1Shape c w i) x (EuclideanSpace.single k 1) *
      fderiv ℝ (poissonBoxQ1Shape c w j) x (EuclideanSpace.single k 1)

/-- The local mass factors into the three exact interval mass matrices. -/
theorem poissonBoxQ1ElementMass_tensor (c : V) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    poissonBoxQ1ElementMass c w = (w 0 * w 1 * w 2) • (M ⊗ₖ (M ⊗ₖ M)) := by
  dsimp only
  ext i j
  let f (a b : Fin 2) (k : Fin 3) (t : ℝ) :=
    rectangleAxisHat a (c k) (w k) t * rectangleAxisHat b (c k) (w k) t
  have he : poissonBoxQ1ElementMass c w i j = ∫ x in poissonBoxQ1Cell c w,
    f i.1 j.1 0 (x 0) * (f i.2.1 j.2.1 1 (x 1) * f i.2.2 j.2.2 2 (x 2)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [poissonBoxQ1Shape, f]; ring
  rw [he, box_integral_product c hw]
  simp only [f, rectangleAxisHat_mass _ _ _ _ (hw _), Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  ring

/-- Each direction contributes the transverse physical area divided
by the spacing in the differentiated direction. -/
theorem poissonBoxQ1ElementStiffness_tensor (c : V) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
    let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    poissonBoxQ1ElementStiffness c w =
      (w 1 * w 2 / w 0) • (K ⊗ₖ (M ⊗ₖ M)) +
      (w 0 * w 2 / w 1) • (M ⊗ₖ (K ⊗ₖ M)) +
      (w 0 * w 1 / w 2) • (M ⊗ₖ (M ⊗ₖ K)) := by
  dsimp only
  ext i j
  let f (a b : Fin 2) (k : Fin 3) (t : ℝ) :=
    rectangleAxisHat a (c k) (w k) t * rectangleAxisHat b (c k) (w k) t
  let d (a b : Fin 2) (k : Fin 3) := rectangleAxisSlope a / w k * (rectangleAxisSlope b / w k)
  let f₀ := f i.1 j.1 0
  let f₁ := f i.2.1 j.2.1 1
  let f₂ := f i.2.2 j.2.2 2
  let d₀ := d i.1 j.1 0
  let d₁ := d i.2.1 j.2.1 1
  let d₂ := d i.2.2 j.2.2 2
  let G₀ (x : V) := d₀ * (f₁ (x 1) * f₂ (x 2))
  let G₁ (x : V) := f₀ (x 0) * (d₁ * f₂ (x 2))
  let G₂ (x : V) := f₀ (x 0) * (f₁ (x 1) * d₂)
  have hf (a b : Fin 2) (k : Fin 3) : Continuous (fun x : V => f a b k (x k)) :=
    ((rectangleAxisHat_continuous _ _ _).mul (rectangleAxisHat_continuous _ _ _)).comp
      (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous
  have hint {g : V → ℝ} (hg : Continuous g) : IntegrableOn g (poissonBoxQ1Cell c w) :=
    hg.continuousOn.integrableOn_compact (isCompact_boxCell c w)
  have h₀ : IntegrableOn G₀ (poissonBoxQ1Cell c w) :=
    hint (continuous_const.mul ((hf _ _ 1).mul (hf _ _ 2)))
  have h₁ : IntegrableOn G₁ (poissonBoxQ1Cell c w) :=
    hint ((hf _ _ 0).mul (continuous_const.mul (hf _ _ 2)))
  have h₂ : IntegrableOn G₂ (poissonBoxQ1Cell c w) :=
    hint ((hf _ _ 0).mul ((hf _ _ 1).mul continuous_const))
  have he : poissonBoxQ1ElementStiffness c w i j =
      ∫ x in poissonBoxQ1Cell c w, G₀ x + (G₁ x + G₂ x) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨hi₀, hi₁, hi₂⟩ := boxShape_partials c w i x
    obtain ⟨hj₀, hj₁, hj₂⟩ := boxShape_partials c w j x
    simp only [Fin.sum_univ_three, hi₀, hi₁, hi₂, hj₀, hj₁, hj₂,
      G₀, G₁, G₂, f₀, f₁, f₂, f, d₀, d₁, d₂, d]
    ring
  have hd (a b : Fin 2) (k : Fin 3) :
      (∫ _ in c k - w k / 2..c k + w k / 2, d a b k) =
        symmTridiagonalToeplitz 2 (-1 : ℝ) 1 a b / w k := by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show c k + w k / 2 - (c k - w k / 2) = w k by ring, ← rectangleAxisSlope_mul]
    dsimp only [d]
    field_simp [(hw k).ne']
  have hs₀ : (∫ x in poissonBoxQ1Cell c w, G₀ x + (G₁ x + G₂ x)) =
      (∫ x in poissonBoxQ1Cell c w, G₀ x) +
        ∫ x in poissonBoxQ1Cell c w, G₁ x + G₂ x :=
    integral_add h₀ (h₁.add h₂)
  rw [he, hs₀, integral_add h₁ h₂]
  dsimp only [G₀, G₁, G₂, d₀, d₁, d₂, f₀, f₁, f₂]
  rw [box_integral_product c hw (fun _ => d i.1 j.1 0) (f i.2.1 j.2.1 1) (f i.2.2 j.2.2 2),
    box_integral_product c hw (f i.1 j.1 0) (fun _ => d i.2.1 j.2.1 1) (f i.2.2 j.2.2 2),
    box_integral_product c hw (f i.1 j.1 0) (f i.2.1 j.2.1 1) (fun _ => d i.2.2 j.2.2 2)]
  simp only [hd, f, rectangleAxisHat_mass _ _ _ _ (hw _), Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.kroneckerMap_apply]
  field_simp [(hw 0).ne', (hw 1).ne', (hw 2).ne']
  ring


private theorem boxAssemble_tensor (n : ℕ) (K L M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1),
      let S := poissonBrickCellScatter n k
      S * (K ⊗ₖ (L ⊗ₖ M)) * Sᵀ) =
      (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * K *
        (poissonInteriorAxisScatter n c)ᵀ) ⊗ₖ
      ((∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * L *
          (poissonInteriorAxisScatter n c)ᵀ) ⊗ₖ
        (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * M *
          (poissonInteriorAxisScatter n c)ᵀ)) := by
  simp only [poissonBrickCellScatter, ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  let x (a : Fin (n + 1)) :=
    (poissonInteriorAxisScatter n a * K * (poissonInteriorAxisScatter n a)ᵀ) i.1 j.1
  let y (b : Fin (n + 1)) :=
    (poissonInteriorAxisScatter n b * L * (poissonInteriorAxisScatter n b)ᵀ) i.2.1 j.2.1
  let z (c : Fin (n + 1)) :=
    (poissonInteriorAxisScatter n c * M * (poissonInteriorAxisScatter n c)ᵀ) i.2.2 j.2.2
  change (∑ a, ∑ b, ∑ c, x a * (y b * z c)) = (∑ a, x a) * ((∑ b, y b) * ∑ c, z c)
  calc
    _ = ∑ a, ∑ b, x a * (y b * ∑ c, z c) := by simp only [Finset.mul_sum]
    _ = ∑ a, x a * ((∑ b, y b) * ∑ c, z c) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := (Finset.sum_mul ..).symm

local notation "Nodes[" n "]" => Fin n × Fin n × Fin n
local notation "L" => Matrix.toEuclideanLin
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)

/-- The three directional factors are transverse area divided by the
differentiated axis spacing. -/
def poissonBoxDirectionalWeights (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![w 1 * w 2 / w 0, w 0 * w 2 / w 1, w 0 * w 1 / w 2]

/-- Tensor stiffness on the free interior vertices of a brick grid. -/
def poissonBoxTensorStencil (n : ℕ) (r : Fin 3 → ℝ) : Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  r 0 • (K[n] ⊗ₖ (M[n] ⊗ₖ M[n])) + r 1 • (M[n] ⊗ₖ (K[n] ⊗ₖ M[n])) +
  r 2 • (M[n] ⊗ₖ (M[n] ⊗ₖ K[n]))

/-- The physical cell center with independent positive axis spacings. -/
def poissonBoxCellCenter (n : ℕ) (w : Fin 3 → ℝ) (k : Nodes[n + 1]) : V :=
  WithLp.toLp 2 ![(((k.1 : ℕ) : ℝ) + 1 / 2) * w 0,
    (((k.2.1 : ℕ) : ℝ) + 1 / 2) * w 1, (((k.2.2 : ℕ) : ℝ) + 1 / 2) * w 2]

/-- Physical gradient integrals scattered to the interior Dirichlet nodes. -/
def poissonBoxPhysicalStiffness (n : ℕ) (w : Fin 3 → ℝ) :
    Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  ∑ k, let S := poissonBrickCellScatter n k
       S * poissonBoxQ1ElementStiffness (poissonBoxCellCenter n w k) w * Sᵀ

/-- The exact assembled physical stiffness has the directional tensor form. -/
theorem poissonBoxPhysicalStiffness_eq (n : ℕ) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    poissonBoxPhysicalStiffness n w =
      poissonBoxTensorStencil n (poissonBoxDirectionalWeights w) := by
  simp only [poissonBoxPhysicalStiffness, poissonBoxQ1ElementStiffness_tensor _ hw,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, boxAssemble_tensor, poissonAxisScatter_toeplitz,
    poissonBoxTensorStencil, poissonBoxDirectionalWeights]
  norm_num

/-- Physical products of the local trilinear hats scattered to the
same interior nodes. -/
def poissonBoxPhysicalMass (n : ℕ) (w : Fin 3 → ℝ) : Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  ∑ k, let S := poissonBrickCellScatter n k
       S * poissonBoxQ1ElementMass (poissonBoxCellCenter n w k) w * Sᵀ

/-- The physical consistent mass has the exact brick-volume factor. -/
theorem poissonBoxPhysicalMass_eq (n : ℕ) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    poissonBoxPhysicalMass n w = (w 0 * w 1 * w 2) • poissonBrickQ1Mass n 1 := by
  simp only [poissonBoxPhysicalMass, poissonBoxQ1ElementMass_tensor _ hw,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, boxAssemble_tensor,
    poissonAxisScatter_toeplitz, poissonBrickQ1Mass, one_pow, one_smul]
  norm_num

private theorem boxWeights_pos {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) (k : Fin 3) :
    0 < poissonBoxDirectionalWeights w k := by
  fin_cases k <;> simp [poissonBoxDirectionalWeights, hw]

/-- Positive directional coefficients give positive definite stiffness. -/
theorem poissonBoxTensorStencil_posDef (n : ℕ) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) :
    (poissonBoxTensorStencil n r).PosDef := by
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hM : (M[n]).PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  exact (((hK.kronecker (hM.kronecker hM)).smul (hr 0)).add
    ((hM.kronecker (hK.kronecker hM)).smul (hr 1))).add
    ((hM.kronecker (hM.kronecker hK)).smul (hr 2))

/-- Common positive scaling of all spacings scales every stiffness
direction by exactly one power of the scaling factor. -/
theorem poissonBoxDirectionalWeights_smul {t : ℝ} (ht : t ≠ 0) (w : Fin 3 → ℝ) :
    poissonBoxDirectionalWeights (t • w) = t • poissonBoxDirectionalWeights w := by
  have h (a b c : ℝ) : (t * a) * (t * b) / (t * c) = t * (a * b / c) := by
    rw [show (t * a) * (t * b) = t * (t * (a * b)) by ring,
      mul_div_mul_left _ _ ht, mul_div_assoc]
  funext k
  fin_cases k
  · exact h (w 1) (w 2) (w 0)
  · exact h (w 0) (w 2) (w 1)
  · exact h (w 0) (w 1) (w 2)

/-- A diagonal stretch carries the physical interior trilinear hat
to the corresponding unit-spacing cubic hat. -/
def poissonBoxQ1NodalHat (n : ℕ) (w : Fin 3 → ℝ) (j : Nodes[n]) (x : V) : ℝ :=
  poissonBrickQ1NodalHat n 1 j (WithLp.toLp 2 fun k => x k / w k)

/-- The physical coordinates of an interior vertex. -/
def poissonBoxInteriorVertex (n : ℕ) (w : Fin 3 → ℝ) (i : Nodes[n]) : V :=
  WithLp.toLp 2 ![(((i.1 : ℕ) : ℝ) + 1) * w 0,
    (((i.2.1 : ℕ) : ℝ) + 1) * w 1, (((i.2.2 : ℕ) : ℝ) + 1) * w 2]

/-- Trilinear prolongation samples the physical coarse hat at each
fine free node with all three spacings halved. -/
theorem poissonBoxQ1Prolong_physical (n : ℕ) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    (i : Nodes[2 * n + 1]) (j : Nodes[n]) :
    poissonBrickQ1Prolong n i j =
      poissonBoxQ1NodalHat n w j (poissonBoxInteriorVertex (2 * n + 1) (fun k => w k / 2) i) := by
  rw [poissonBrickQ1Prolong_physical n zero_lt_one]
  unfold poissonBoxQ1NodalHat
  congr 1
  apply WithLp.ofLp_injective
  funext k
  have haxis (x y : ℝ) (hy : y ≠ 0) : (x * (y / 2)) / y = x * (1 / 2) := by
    field_simp [hy]
  fin_cases k
  · exact (haxis _ _ (hw 0).ne').symm
  · exact (haxis _ _ (hw 1).ne').symm
  · exact (haxis _ _ (hw 2).ne').symm

private theorem boxStencil_coarse (n : ℕ) (r : Fin 3 → ℝ) :
    poissonCoarseMatrix (poissonBoxTensorStencil (2 * n + 1) ((1 / 2 : ℝ) • r))
      (poissonBrickQ1Prolong n) = poissonBoxTensorStencil n r := by
  have hK := poissonLinear_coarseStencil n
  have hM := poissonLinear_coarseMass n
  unfold poissonCoarseMatrix at hK hM ⊢
  simp only [poissonBrickQ1Prolong, poissonBoxTensorStencil, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul,
    hK, hM, smul_kronecker, kronecker_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- The physical fixed-box level, with side lengths `s` and the same
number of cells in each direction. -/
def poissonBoxLevelMatrix (s : Fin 3 → ℝ) (m l : ℕ) :
    Matrix (poissonBrickLevel m l) (poissonBrickLevel m l) ℝ :=
  poissonBoxPhysicalStiffness (poissonSquareLevelSize m l)
    (poissonSquareLevelWidth m l 1 • s)

private theorem boxLevelWidth_pos (m l : ℕ) : 0 < poissonSquareLevelWidth m l 1 := by
  unfold poissonSquareLevelWidth
  positivity

/-- The number of cells times the spacing in each coordinate is
the prescribed physical side length at every refinement level. -/
theorem poissonBoxLevel_extent (s : Fin 3 → ℝ) (m l : ℕ) (k : Fin 3) :
    ((poissonSquareLevelSize m l : ℝ) + 1) * (poissonSquareLevelWidth m l 1 • s) k = s k := by
  have h : (poissonSquareLevelSize m l : ℝ) + 1 ≠ 0 := by positivity
  change ((poissonSquareLevelSize m l : ℝ) + 1) *
    ((1 / ((poissonSquareLevelSize m l : ℝ) + 1)) * s k) = s k
  rw [← mul_assoc, one_div, mul_inv_cancel₀ h, one_mul]

/-- At each level the normalized directional weights are fixed by the
physical side lengths. The remaining scale is the cube reference width. -/
theorem poissonBoxLevelMatrix_eq {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ) :
    poissonBoxLevelMatrix s m l = poissonBoxTensorStencil (poissonSquareLevelSize m l)
      (poissonSquareLevelWidth m l 1 • poissonBoxDirectionalWeights s) := by
  unfold poissonBoxLevelMatrix
  rw [poissonBoxPhysicalStiffness_eq, poissonBoxDirectionalWeights_smul (boxLevelWidth_pos m l).ne']
  exact fun k => mul_pos (boxLevelWidth_pos m l) (hs k)

/-- The physical coarse box stiffness equals the exact Galerkin matrix
with the same trilinear prolongation as the cube. -/
theorem poissonBoxLevel_galerkin {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ) :
    poissonBoxLevelMatrix s m l =
      poissonCoarseMatrix (poissonBoxLevelMatrix s m (l + 1)) (poissonBrickLevelProlong m l) := by
  rw [poissonBoxLevelMatrix_eq hs, poissonBoxLevelMatrix_eq hs]
  change poissonBoxTensorStencil (poissonSquareLevelSize m l)
      (poissonSquareLevelWidth m l 1 • poissonBoxDirectionalWeights s) =
    poissonCoarseMatrix
      (poissonBoxTensorStencil (2 * poissonSquareLevelSize m l + 1)
        (poissonSquareLevelWidth m (l + 1) 1 • poissonBoxDirectionalWeights s))
      (poissonBrickQ1Prolong (poissonSquareLevelSize m l))
  rw [show poissonSquareLevelWidth m (l + 1) 1 = poissonSquareLevelWidth m l 1 / 2
    from poissonSquareLevelSize_meshWidth m l 1,
    show (poissonSquareLevelWidth m l 1 / 2) • poissonBoxDirectionalWeights s =
      (1 / 2 : ℝ) • (poissonSquareLevelWidth m l 1 • poissonBoxDirectionalWeights s) by
      rw [smul_smul]; congr 1; ring, boxStencil_coarse]

/-- The level-normalized three-dimensional geometric scale in (2.57)–(2.58). -/
def poissonBoxLevelScale (m l : ℕ) : ℝ := Real.sqrt (poissonSquareLevelWidth m l 1)

/-- The fine scale is strictly positive at every level. -/
theorem poissonBoxLevelScale_pos (m l : ℕ) : 0 < poissonBoxLevelScale m l :=
  Real.sqrt_pos.mpr (boxLevelWidth_pos m l)

/-- The physical homogeneous Dirichlet box matrix is positive definite. -/
theorem poissonBoxLevelMatrix_posDef {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ) :
    (poissonBoxLevelMatrix s m l).PosDef := by
  rw [poissonBoxLevelMatrix_eq hs]
  exact poissonBoxTensorStencil_posDef _ fun k =>
    mul_pos (boxLevelWidth_pos m l) (boxWeights_pos hs k)

/-- The physical box stencil equals the cube stencil when all spacings agree. -/
theorem poissonBoxTensorStencil_cube (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBoxTensorStencil n (poissonBoxDirectionalWeights (fun _ => h)) =
      poissonBrickQ1Stencil n h := by
  have he : h * h / h = h := by rw [mul_div_cancel_right₀ _ hh.ne']
  simp only [poissonBoxTensorStencil, poissonBoxDirectionalWeights, poissonBrickQ1Stencil,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, he, smul_add]
  rfl

private theorem boxStencil_norm_le (n : ℕ) {r : Fin 3 → ℝ} (hr : ∀ k, 0 ≤ r k) :
    ‖poissonBoxTensorStencil n r‖ ≤ 4 * (r 0 + r 1 + r 2) := by
  have hc := Real.cos_le_one (Real.pi / ((n : ℝ) + 1))
  have hK : ‖K[n]‖ ≤ 4 := by
    rw [← l2_opNorm_toEuclideanCLM]
    apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num)
    apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2).mono <;>
      norm_num <;> linarith
  have hM : ‖M[n]‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM]
    apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num)
    apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (1 / 6) (2 / 3)).mono <;>
      norm_num <;> linarith
  have hmul : ‖K[n]‖ * ‖M[n]‖ * ‖M[n]‖ ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) * 1 * 1 := by gcongr
      _ = _ := by norm_num
  unfold poissonBoxTensorStencil
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, l2_opNorm_kronecker, Real.norm_eq_abs,
    abs_of_nonneg (hr 0), abs_of_nonneg (hr 1), abs_of_nonneg (hr 2)]
  have h₀ := mul_le_mul_of_nonneg_left hmul (hr 0)
  have h₁ := mul_le_mul_of_nonneg_left hmul (hr 1)
  have h₂ := mul_le_mul_of_nonneg_left hmul (hr 2)
  linarith only [show r 0 * (‖K[n]‖ * (‖M[n]‖ * ‖M[n]‖)) ≤ r 0 * 4 by
      convert h₀ using 1; ring,
    show r 1 * (‖M[n]‖ * (‖K[n]‖ * ‖M[n]‖)) ≤ r 1 * 4 by
      convert h₁ using 1; ring,
    show r 2 * (‖M[n]‖ * (‖M[n]‖ * ‖K[n]‖)) ≤ r 2 * 4 by
      convert h₂ using 1; ring]

private theorem boxStencil_diag (n : ℕ) (r : Fin 3 → ℝ) (i : Nodes[n]) :
    poissonBoxTensorStencil n r i i = (8 / 9 : ℝ) * (r 0 + r 1 + r 2) := by
  norm_num [poissonBoxTensorStencil, Matrix.kroneckerMap_apply,
    symmTridiagonalToeplitz_apply_self]
  ring

/-- A level-independent bound for the Jacobi denominator divided by
the cube reference width. -/
def poissonBoxJacobiConstant (s : Fin 3 → ℝ) : ℝ :=
  4 * ∑ k, poissonBoxDirectionalWeights s k

/-- The scaled point-Jacobi denominator at the physical level. -/
def poissonBoxJacobiDenominator (s : Fin 3 → ℝ) (m l : ℕ) : ℝ :=
  poissonSquareLevelWidth m l 1 * poissonBoxJacobiConstant s

/-- The damping parameter is positive for positive physical side lengths. -/
theorem poissonBoxJacobiDenominator_pos {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ) :
    0 < poissonBoxJacobiDenominator s m l := by
  unfold poissonBoxJacobiDenominator poissonBoxJacobiConstant
  exact mul_pos (boxLevelWidth_pos m l) (mul_pos (by norm_num)
    (Finset.sum_pos (fun k _ => boxWeights_pos hs k) Finset.univ_nonempty))

/-- The Jacobi correction uses a fixed factor $2/9$ of the inverse
of the actual physical stiffness diagonal. -/
theorem poissonBoxJacobiDenominator_eq {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ) :
    (9 / 2 : ℝ) • diagPart (poissonBoxLevelMatrix s m l) =
      poissonBoxJacobiDenominator s m l •
        (1 : Matrix (poissonBrickLevel m l) (poissonBrickLevel m l) ℝ) := by
  rw [poissonBoxLevelMatrix_eq hs]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagPart, Matrix.smul_apply, diagonal_apply_eq, diag_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, boxStencil_diag, Pi.smul_apply,
      poissonBoxJacobiDenominator, poissonBoxJacobiConstant, Fin.sum_univ_three]
    ring
  · simp [diagPart, Matrix.smul_apply, h]

set_option maxHeartbeats 1400000 in
-- Turn an eigenvector of the Jacobi sweep into a stiffness eigenvector.
/-- A common real spectral enclosure for the point-Jacobi sweep on the
actual box stiffness. Its spectrum is nonnegative and strictly below one. -/
theorem poissonBoxLevelJacobi_spectral {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (m l : ℕ)
    (t : ℝ) (ht : Module.End.HasEigenvalue
      (L (1 - (poissonBoxJacobiDenominator s m l)⁻¹ • poissonBoxLevelMatrix s m l)) t) :
    t ∈ Set.Ico 0 1 := by
  let θ := poissonBoxJacobiDenominator s m l
  let A := poissonBoxLevelMatrix s m l
  have hθ := poissonBoxJacobiDenominator_pos hs m l
  have hA := poissonBoxLevelMatrix_posDef hs m l
  have hAnorm : ‖A‖ ≤ θ := by
    rw [show A = poissonBoxLevelMatrix s m l from rfl, poissonBoxLevelMatrix_eq hs]
    refine (boxStencil_norm_le _ (fun k =>
      mul_nonneg (boxLevelWidth_pos m l).le (boxWeights_pos hs k).le)).trans_eq ?_
    simp only [θ, poissonBoxJacobiDenominator,
      poissonBoxJacobiConstant, Fin.sum_univ_three]
    ring
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have he := hv.apply_eq_smul
  change L (1 - θ⁻¹ • A) v = t • v at he
  rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply] at he
  have hvA : L A v = (θ * (1 - t)) • v := calc
    _ = θ • (θ⁻¹ • L A v) := by rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
    _ = θ • (v - t • v) := by rw [← he, sub_sub_cancel]
    _ = _ := by rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hEV : Module.End.HasEigenvalue (L A) (θ * (1 - t)) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr hvA, hv.2⟩
  have hp : 0 < θ * (1 - t) :=
    hA.isSymmetricCoercive_toEuclideanLin.re_pos_of_hasEigenvalue hEV
  have hn := (norm_toEuclideanLin_apply_le A v).trans
    (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg v))
  rw [hvA, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hn
  have hh := le_of_mul_le_mul_right hn (norm_pos_iff.mpr hv.2)
  have ht₀ : 1 - t ≤ 1 := le_of_mul_le_mul_left (by simpa using hh) hθ
  have ht₁ : 0 < 1 - t := pos_of_mul_pos_right hp hθ.le
  exact ⟨by linarith, by linarith⟩

end
end ElmanSilvesterWathen.Chapter02
