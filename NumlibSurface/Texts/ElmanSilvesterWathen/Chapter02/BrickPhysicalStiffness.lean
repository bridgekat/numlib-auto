/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Pi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.CubicMultigrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-!
# Elman, Silvester and Wathen, Chapter 2: Physical cubic $Q_1$ stiffness, mass and prolongation

The local physical gradients are products of interval hats and slopes. Integration and free-vertex
assembly give the cubic stencil in Problems 1.38 and 1.39 of [elman2014finite], the consistent mass,
and the exact physical sampling rule for trilinear prolongation.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix MeasureTheory Set EuclideanSpace
open scoped Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 3
local notation "Corner" => (Fin 2 × Fin 2 × Fin 2)

/-- The Cartesian physical cube of width $h$ centered at $c$. -/
def poissonBrickQ1Cell (c : V) (h : ℝ) : Set V :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun k : Fin 3 => Icc (c k - h / 2) (c k + h / 2))

/-- The physical trilinear nodal hat for one of the eight corners. -/
def poissonBrickQ1Shape (c : V) (h : ℝ) (i : Corner) (x : V) : ℝ :=
  rectangleAxisHat i.1 (c 0) h (x 0) *
    (rectangleAxisHat i.2.1 (c 1) h (x 1) * rectangleAxisHat i.2.2 (c 2) h (x 2))

private theorem brickShape_partials (c : V) (h : ℝ) (i : Corner) (x : V) :
    fderiv ℝ (poissonBrickQ1Shape c h i) x (EuclideanSpace.single 0 1) =
      (rectangleAxisSlope i.1 / h) *
        (rectangleAxisHat i.2.1 (c 1) h (x 1) * rectangleAxisHat i.2.2 (c 2) h (x 2)) ∧
    fderiv ℝ (poissonBrickQ1Shape c h i) x (EuclideanSpace.single 1 1) =
      rectangleAxisHat i.1 (c 0) h (x 0) *
        ((rectangleAxisSlope i.2.1 / h) * rectangleAxisHat i.2.2 (c 2) h (x 2)) ∧
    fderiv ℝ (poissonBrickQ1Shape c h i) x (EuclideanSpace.single 2 1) =
      rectangleAxisHat i.1 (c 0) h (x 0) *
        (rectangleAxisHat i.2.1 (c 1) h (x 1) * (rectangleAxisSlope i.2.2 / h)) := by
  have h₀ := rectangleAxisHat_hasFDerivAt i.1 (c 0) h 0 x
  have h₁ := rectangleAxisHat_hasFDerivAt i.2.1 (c 1) h 1 (x : V)
  have h₂ := rectangleAxisHat_hasFDerivAt i.2.2 (c 2) h 2 (x : V)
  have hd := (h₀.mul (h₁.mul h₂)).fderiv
  change fderiv ℝ (poissonBrickQ1Shape c h i) x = _ at hd
  rw [hd]
  constructor
  · simp [EuclideanSpace.single, mul_comm]
  · constructor <;> simp [EuclideanSpace.single, mul_comm]

private theorem brick_integral_product (c : V) {h : ℝ} (hh : 0 < h) (f₀ f₁ f₂ : ℝ → ℝ) :
    (∫ x in poissonBrickQ1Cell c h, f₀ (x 0) * (f₁ (x 1) * f₂ (x 2))) =
      (∫ x in c 0 - h / 2..c 0 + h / 2, f₀ x) *
        ((∫ x in c 1 - h / 2..c 1 + h / 2, f₁ x) *
         (∫ x in c 2 - h / 2..c 2 + h / 2, f₂ x)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let f : Fin 3 → ℝ → ℝ := ![f₀, f₁, f₂]
  let S (k : Fin 3) := Icc (c k - h / 2) (c k + h / 2)
  have hS (k : Fin 3) : c k - h / 2 ≤ c k + h / 2 := by linarith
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
      (∫ t in S k, f k t) = ∫ t in c k - h / 2..c k + h / 2, f k t := by
    change (∫ t in Icc (c k - h / 2) (c k + h / 2), f k t) = _
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hS k)]
  change (∏ k, ∫ t in S k, f k t) = _
  simp_rw [hinterval]
  simp only [Fin.prod_univ_three, mul_assoc]
  rfl

private theorem isCompact_brickCell (c : V) (h : ℝ) : IsCompact (poissonBrickQ1Cell c h) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  change IsCompact (e ⁻¹' Set.univ.pi (fun k => Icc (c k - h / 2) (c k + h / 2)))
  rw [← e.image_symm]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The local mass matrix obtained by integrating products of physical
trilinear shape functions. -/
def poissonBrickQ1ElementMass (c : V) (h : ℝ) : Matrix Corner Corner ℝ :=
  fun i j => ∫ x in poissonBrickQ1Cell c h,
    poissonBrickQ1Shape c h i x * poissonBrickQ1Shape c h j x

/-- The local Galerkin stiffness matrix from the physical gradients of the
trilinear shape functions. -/
def poissonBrickQ1ElementStiffness (c : V) (h : ℝ) : Matrix Corner Corner ℝ :=
  fun i j => ∫ x in poissonBrickQ1Cell c h,
    ∑ k : Fin 3, fderiv ℝ (poissonBrickQ1Shape c h i) x (EuclideanSpace.single k 1) *
      fderiv ℝ (poissonBrickQ1Shape c h j) x (EuclideanSpace.single k 1)

/-- The local mass factors into the three exact interval mass matrices. -/
theorem poissonBrickQ1ElementMass_tensor (c : V) {h : ℝ} (hh : 0 < h) :
    let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    poissonBrickQ1ElementMass c h = h ^ 3 • (M ⊗ₖ (M ⊗ₖ M)) := by
  dsimp only
  ext i j
  let f (a b : Fin 2) (k : Fin 3) (t : ℝ) :=
    rectangleAxisHat a (c k) h t * rectangleAxisHat b (c k) h t
  have he : poissonBrickQ1ElementMass c h i j = ∫ x in poissonBrickQ1Cell c h,
    f i.1 j.1 0 (x 0) * (f i.2.1 j.2.1 1 (x 1) * f i.2.2 j.2.2 2 (x 2)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [poissonBrickQ1Shape, f]; ring
  rw [he, brick_integral_product c hh]
  simp only [f, rectangleAxisHat_mass _ _ _ _ hh, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  ring

/-- Each direction contributes an interval stiffness times the two
transverse interval masses. The net scale is one power of the cell width. -/
theorem poissonBrickQ1ElementStiffness_tensor (c : V) {h : ℝ} (hh : 0 < h) :
    let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
    let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    poissonBrickQ1ElementStiffness c h =
      h • (K ⊗ₖ (M ⊗ₖ M) + M ⊗ₖ (K ⊗ₖ M) + M ⊗ₖ (M ⊗ₖ K)) := by
  dsimp only
  ext i j
  let f (a b : Fin 2) (k : Fin 3) (t : ℝ) :=
    rectangleAxisHat a (c k) h t * rectangleAxisHat b (c k) h t
  let d (a b : Fin 2) := rectangleAxisSlope a / h * (rectangleAxisSlope b / h)
  let f₀ := f i.1 j.1 0
  let f₁ := f i.2.1 j.2.1 1
  let f₂ := f i.2.2 j.2.2 2
  let d₀ := d i.1 j.1
  let d₁ := d i.2.1 j.2.1
  let d₂ := d i.2.2 j.2.2
  let G₀ (x : V) := d₀ * (f₁ (x 1) * f₂ (x 2))
  let G₁ (x : V) := f₀ (x 0) * (d₁ * f₂ (x 2))
  let G₂ (x : V) := f₀ (x 0) * (f₁ (x 1) * d₂)
  have hf (a b : Fin 2) (k : Fin 3) : Continuous (fun x : V => f a b k (x k)) :=
    ((rectangleAxisHat_continuous _ _ _).mul (rectangleAxisHat_continuous _ _ _)).comp
      (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous
  have hint {g : V → ℝ} (hg : Continuous g) : IntegrableOn g (poissonBrickQ1Cell c h) :=
    hg.continuousOn.integrableOn_compact (isCompact_brickCell c h)
  have h₀ : IntegrableOn G₀ (poissonBrickQ1Cell c h) :=
    hint (continuous_const.mul ((hf _ _ 1).mul (hf _ _ 2)))
  have h₁ : IntegrableOn G₁ (poissonBrickQ1Cell c h) :=
    hint ((hf _ _ 0).mul (continuous_const.mul (hf _ _ 2)))
  have h₂ : IntegrableOn G₂ (poissonBrickQ1Cell c h) :=
    hint ((hf _ _ 0).mul ((hf _ _ 1).mul continuous_const))
  have he : poissonBrickQ1ElementStiffness c h i j =
      ∫ x in poissonBrickQ1Cell c h, G₀ x + (G₁ x + G₂ x) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨hi₀, hi₁, hi₂⟩ := brickShape_partials c h i x
    obtain ⟨hj₀, hj₁, hj₂⟩ := brickShape_partials c h j x
    simp only [Fin.sum_univ_three, hi₀, hi₁, hi₂, hj₀, hj₁, hj₂,
      G₀, G₁, G₂, f₀, f₁, f₂, f, d₀, d₁, d₂, d]
    ring
  have hd (a b : Fin 2) (k : Fin 3) :
      (∫ _ in c k - h / 2..c k + h / 2, d a b) =
        symmTridiagonalToeplitz 2 (-1 : ℝ) 1 a b / h := by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show c k + h / 2 - (c k - h / 2) = h by ring, ← rectangleAxisSlope_mul]
    dsimp only [d]
    field_simp [hh.ne']
  have hs₀ : (∫ x in poissonBrickQ1Cell c h, G₀ x + (G₁ x + G₂ x)) =
      (∫ x in poissonBrickQ1Cell c h, G₀ x) +
        ∫ x in poissonBrickQ1Cell c h, G₁ x + G₂ x :=
    integral_add h₀ (h₁.add h₂)
  rw [he, hs₀, integral_add h₁ h₂]
  dsimp only [G₀, G₁, G₂, d₀, d₁, d₂, f₀, f₁, f₂]
  rw [brick_integral_product c hh (fun _ => d i.1 j.1) (f i.2.1 j.2.1 1) (f i.2.2 j.2.2 2),
    brick_integral_product c hh (f i.1 j.1 0) (fun _ => d i.2.1 j.2.1) (f i.2.2 j.2.2 2),
    brick_integral_product c hh (f i.1 j.1 0) (f i.2.1 j.2.1 1) (fun _ => d i.2.2 j.2.2)]
  simp only [hd, f, rectangleAxisHat_mass _ _ _ _ hh, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.kroneckerMap_apply]
  field_simp [hh.ne']
  ring

/-- Scatter the eight cube corners into the free interior vertex indices. -/
def poissonBrickCellScatter (n : ℕ) (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    Matrix (Fin n × Fin n × Fin n) Corner ℝ :=
  poissonInteriorAxisScatter n k.1 ⊗ₖ
    (poissonInteriorAxisScatter n k.2.1 ⊗ₖ poissonInteriorAxisScatter n k.2.2)

private theorem poissonBrickAssemble_tensor (n : ℕ) (K L M : Matrix (Fin 2) (Fin 2) ℝ) :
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

/-- The physical cell center on a uniform cube with the origin at a corner. -/
def poissonUniformBrickCenter (n : ℕ) (h : ℝ)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : V :=
  WithLp.toLp 2 ![((k.1 : ℕ) + (1 / 2 : ℝ)) * h,
    ((k.2.1 : ℕ) + (1 / 2 : ℝ)) * h, ((k.2.2 : ℕ) + (1 / 2 : ℝ)) * h]


private def brickAxisCorner (c h : ℝ) (p : Fin 2) : ℝ :=
  c - h / 2 + (p : ℕ) * h

/-- The physical position of a trilinear corner. -/
def poissonBrickQ1Vertex (c : V) (h : ℝ) (p : Corner) : V :=
  WithLp.toLp 2 ![brickAxisCorner (c 0) h p.1,
    brickAxisCorner (c 1) h p.2.1, brickAxisCorner (c 2) h p.2.2]

private theorem rectangleAxisHat_brickCorner (c : ℝ) {h : ℝ} (hh : 0 < h) (i p : Fin 2) :
    rectangleAxisHat i c h (brickAxisCorner c h p) = if i = p then 1 else 0 := by
  have ht : (brickAxisCorner c h p - (c - h / 2)) / h = (p : ℕ) := by
    apply (div_eq_iff hh.ne').2
    unfold brickAxisCorner
    ring
  unfold rectangleAxisHat
  rw [ht, poissonUnitIntervalHat_affine]
  fin_cases i <;> fin_cases p <;> norm_num [rectangleAxisSlope, Fin.ext_iff]

/-- The physical hat takes value one at its own corner and zero at the
other seven corners. -/
theorem poissonBrickQ1Shape_vertex (c : V) {h : ℝ} (hh : 0 < h) (i p : Corner) :
    poissonBrickQ1Shape c h i (poissonBrickQ1Vertex c h p) = if i = p then 1 else 0 := by
  change
    rectangleAxisHat i.1 (c 0) h (brickAxisCorner (c 0) h p.1) *
      (rectangleAxisHat i.2.1 (c 1) h (brickAxisCorner (c 1) h p.2.1) *
        rectangleAxisHat i.2.2 (c 2) h (brickAxisCorner (c 2) h p.2.2)) = _
  simp only [rectangleAxisHat_brickCorner _ hh, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The position of a free interior vertex on the uniform cubic grid. -/
def poissonBrickInteriorVertex (n : ℕ) (h : ℝ) (i : Fin n × Fin n × Fin n) : V :=
  WithLp.toLp 2 ![(((i.1 : ℕ) : ℝ) + 1) * h,
    (((i.2.1 : ℕ) : ℝ) + 1) * h, (((i.2.2 : ℕ) : ℝ) + 1) * h]

private theorem brickAxisCorner_uniform_eq_iff {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1)) (p : Fin 2) (i : Fin n) :
    brickAxisCorner ((((k : ℕ) : ℝ) + 1 / 2) * h) h p =
      ((((i : ℕ) : ℝ) + 1) * h) ↔ (k : ℕ) + (p : ℕ) = (i : ℕ) + 1 := by
  rw [show brickAxisCorner ((((k : ℕ) : ℝ) + 1 / 2) * h) h p =
      (((k : ℕ) : ℝ) + (p : ℕ)) * h by dsimp [brickAxisCorner]; ring,
    mul_left_inj' hh.ne']
  exact_mod_cast Iff.rfl

private theorem poissonBrickUniformVertex_eq_iff {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (i : Fin n × Fin n × Fin n)
    (p : Corner) :
    poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p = poissonBrickInteriorVertex n h i ↔
      (k.1 : ℕ) + (p.1 : ℕ) = (i.1 : ℕ) + 1 ∧
        (k.2.1 : ℕ) + (p.2.1 : ℕ) = (i.2.1 : ℕ) + 1 ∧
        (k.2.2 : ℕ) + (p.2.2 : ℕ) = (i.2.2 : ℕ) + 1 := by
  have e (a : Fin 3) {x y : V} (he : x = y) : x a = y a :=
    congrArg (fun x : V => x a) he
  constructor
  · intro he
    exact ⟨(brickAxisCorner_uniform_eq_iff hh k.1 p.1 i.1).1 (e 0 he),
      (brickAxisCorner_uniform_eq_iff hh k.2.1 p.2.1 i.2.1).1 (e 1 he),
      (brickAxisCorner_uniform_eq_iff hh k.2.2 p.2.2 i.2.2).1 (e 2 he)⟩
  · rintro ⟨hx, hy, hz⟩
    ext a
    fin_cases a
    · exact (brickAxisCorner_uniform_eq_iff hh k.1 p.1 i.1).2 hx
    · exact (brickAxisCorner_uniform_eq_iff hh k.2.1 p.2.1 i.2.1).2 hy
    · exact (brickAxisCorner_uniform_eq_iff hh k.2.2 p.2.2 i.2.2).2 hz

/-- The tensor scatter keeps exactly the physically coincident free vertices.
A boundary corner therefore contributes no column to an interior coefficient. -/
theorem poissonBrickCellScatter_apply {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (i : Fin n × Fin n × Fin n)
    (p : Corner) :
    poissonBrickCellScatter n k i p =
      if poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p =
        poissonBrickInteriorVertex n h i then 1 else 0 := by
  simp only [poissonBrickUniformVertex_eq_iff hh, poissonBrickCellScatter,
    Matrix.kroneckerMap_apply, poissonInteriorAxisScatter, of_apply]
  split_ifs <;> simp_all

/-- Assemble the physical gradients over all cells and retain the free
interior vertices for homogeneous Dirichlet conditions. -/
def poissonBrickPhysicalStiffness (n : ℕ) (h : ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  ∑ k, let S := poissonBrickCellScatter n k
       S * poissonBrickQ1ElementStiffness (poissonUniformBrickCenter n h k) h * Sᵀ

/-- Assemble physical products of hats with the same free-vertex scatter. -/
def poissonBrickPhysicalMass (n : ℕ) (h : ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  ∑ k, let S := poissonBrickCellScatter n k
       S * poissonBrickQ1ElementMass (poissonUniformBrickCenter n h k) h * Sᵀ

/-- Problem 1.38 of [elman2014finite]. The uniform cubic Galerkin stiffness
assembled from physical trilinear gradients is the 27-point stencil. -/
theorem poissonBrickPhysicalStiffness_eq (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickPhysicalStiffness n h = poissonBrickQ1Stencil n h := by
  unfold poissonBrickPhysicalStiffness poissonBrickQ1Stencil
  simp only [poissonBrickQ1ElementStiffness_tensor _ hh, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    poissonBrickAssemble_tensor, poissonAxisScatter_toeplitz]
  norm_num

/-- The physical consistent mass used in Lemma 2.13 is the tensor mass in
the cubic hierarchy. -/
theorem poissonBrickPhysicalMass_eq (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickPhysicalMass n h = poissonBrickQ1Mass n h := by
  unfold poissonBrickPhysicalMass poissonBrickQ1Mass
  simp only [poissonBrickQ1ElementMass_tensor _ hh, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, poissonBrickAssemble_tensor, poissonAxisScatter_toeplitz]
  norm_num

private theorem unitIntervalHat_integral (i : Fin 2) :
    (∫ x in (0 : ℝ)..1, poissonUnitIntervalHat i x) = 1 / 2 := by
  let a : ℝ := if i = 0 then 1 else 0
  let b := rectangleAxisSlope i
  let F (t : ℝ) := a * t + (b / 2) * t ^ 2
  have hF (x : ℝ) : HasDerivAt F (poissonUnitIntervalHat i x) x := by
    have h := ((hasDerivAt_id x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul (b / 2))
    refine h.congr_deriv ?_
    rw [poissonUnitIntervalHat_affine]
    change _ = a + b * x
    push_cast
    ring
  have hc : Continuous (poissonUnitIntervalHat i) := by
    change Continuous (fun x : ℝ => a + b * x)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hc.intervalIntegrable _ _)]
  fin_cases i <;> norm_num [F, a, b, rectangleAxisSlope, Fin.ext_iff]

private theorem brickAxisHat_integral (i : Fin 2) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x in c - h / 2..c + h / 2, rectangleAxisHat i c h x) = h / 2 := by
  let F := poissonUnitIntervalHat i
  change (∫ x in c - h / 2..c + h / 2, F ((x - (c - h / 2)) / h)) = _
  rw [show (∫ x in c - h / 2..c + h / 2, F ((x - (c - h / 2)) / h)) =
      ∫ x in (c - h / 2) - (c - h / 2)..(c + h / 2) - (c - h / 2), F (x / h)
    from intervalIntegral.integral_comp_sub_right (fun x => F (x / h)) _]
  rw [sub_self, show c + h / 2 - (c - h / 2) = h by ring,
    intervalIntegral.integral_comp_div F hh.ne', zero_div, div_self hh.ne', smul_eq_mul]
  change h * (∫ x in (0 : ℝ)..1, poissonUnitIntervalHat i x) = _
  rw [unitIntervalHat_integral]
  ring

private theorem brickShape_integral (c : V) {h : ℝ} (hh : 0 < h) (p : Corner) :
    (∫ x in poissonBrickQ1Cell c h, poissonBrickQ1Shape c h p x) = h ^ 3 / 8 := by
  unfold poissonBrickQ1Shape
  rw [brick_integral_product c hh, brickAxisHat_integral _ _ hh,
    brickAxisHat_integral _ _ hh, brickAxisHat_integral _ _ hh]
  ring

/-- The physical load vector from integrating the source against each
trilinear test function and collecting the free vertex coefficients. -/
def poissonBrickPhysicalLoad (n : ℕ) (h : ℝ) (f : V → ℝ) : Fin n × Fin n × Fin n → ℝ :=
  ∑ k, let c := poissonUniformBrickCenter n h k
       poissonBrickCellScatter n k *ᵥ
         (fun p => ∫ x in poissonBrickQ1Cell c h, f x * poissonBrickQ1Shape c h p x)

private theorem brickAxisScatter_sum_vertex (n : ℕ) (i : Fin n) (p : Fin 2) :
    (∑ k : Fin (n + 1), poissonInteriorAxisScatter n k i p) = 1 := by
  have hi := i.isLt
  have hp := p.isLt
  let j : Fin (n + 1) := ⟨(i : ℕ) + 1 - (p : ℕ), by omega⟩
  have he (k : Fin (n + 1)) : ((k : ℕ) + (p : ℕ) = (i : ℕ) + 1) ↔ k = j := by
    rw [Fin.ext_iff]
    dsimp [j]
    omega
  simp [poissonInteriorAxisScatter, he]

private theorem brickCellScatter_sum_vertex (n : ℕ) (i : Fin n × Fin n × Fin n) (p : Corner) :
    (∑ k, poissonBrickCellScatter n k i p) = 1 := by
  simp only [poissonBrickCellScatter, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, brickAxisScatter_sum_vertex, mul_one]

/-- A constant physical source has the exact interior row load $h^3 a$.
In the $h^2 f_{i,j,k}$ convention of Problem 1.38, this corresponds to
$f_{i,j,k}=ha$ for a constant physical source $a$. -/
theorem poissonBrickPhysicalLoad_constant (n : ℕ) {h : ℝ} (hh : 0 < h) (a : ℝ)
    (i : Fin n × Fin n × Fin n) :
    poissonBrickPhysicalLoad n h (fun _ => a) i = h ^ 3 * a := by
  unfold poissonBrickPhysicalLoad
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, integral_const_mul,
    brickShape_integral _ hh]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, brickCellScatter_sum_vertex, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

private def brickAxisNodalHat (h : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |x / h - ((i : ℝ) + 1)|)

/-- The uniform-grid trilinear hat associated with a free interior vertex. -/
def poissonBrickQ1NodalHat (n : ℕ) (h : ℝ) (i : Fin n × Fin n × Fin n) (x : V) : ℝ :=
  brickAxisNodalHat h i.1 (x 0) *
    (brickAxisNodalHat h i.2.1 (x 1) * brickAxisNodalHat h i.2.2 (x 2))

private theorem brickAxisNodalHat_fineVertex {m : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin (2 * m + 1)) (j : Fin m) :
    brickAxisNodalHat h j ((((i : ℕ) : ℝ) + 1) * (h / 2)) =
      Multigrid.linearInterpolation m i j := by
  unfold brickAxisNodalHat
  rw [show (((i : ℕ) : ℝ) + 1) * (h / 2) / h = (((i : ℕ) : ℝ) + 1) / 2 by
    field_simp [hh.ne']]
  rw [Multigrid.linearInterpolation_apply]
  split_ifs with h₀ h₁ h₂
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) + 1 := by exact_mod_cast h₀
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 1 + 1) / 2 - (((j : ℕ) : ℝ) + 1) = 0 by ring]
    norm_num
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) := by exact_mod_cast h₁
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 1) / 2 - (((j : ℕ) : ℝ) + 1) = -1 / 2 by ring]
    norm_num
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) + 2 := by exact_mod_cast h₂
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 2 + 1) / 2 - (((j : ℕ) : ℝ) + 1) = 1 / 2 by ring]
    norm_num
  · have hi : (i : ℕ) + 1 ≤ 2 * (j : ℕ) ∨ 2 * (j : ℕ) + 4 ≤ (i : ℕ) + 1 := by omega
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases hi with h | h
    · have ho : ((i : ℕ) : ℝ) + 1 ≤ 2 * ((j : ℕ) : ℝ) := by exact_mod_cast h
      exact le_trans (by linarith only [ho]) (neg_le_abs _)
    · have ho : 2 * ((j : ℕ) : ℝ) + 4 ≤ ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h
      exact le_trans (by linarith only [ho]) (le_abs_self _)

/-- Each trilinear prolongation entry is the physical coarse hat sampled at
the corresponding fine interior vertex. -/
theorem poissonBrickQ1Prolong_physical (m : ℕ) {h : ℝ} (hh : 0 < h)
    (i : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) (j : Fin m × Fin m × Fin m) :
    poissonBrickQ1Prolong m i j =
      poissonBrickQ1NodalHat m h j (poissonBrickInteriorVertex (2 * m + 1) (h / 2) i) := by
  change Multigrid.linearInterpolation m i.1 j.1 *
      (Multigrid.linearInterpolation m i.2.1 j.2.1 * Multigrid.linearInterpolation m i.2.2 j.2.2) =
    brickAxisNodalHat h j.1 ((((i.1 : ℕ) : ℝ) + 1) * (h / 2)) *
      (brickAxisNodalHat h j.2.1 ((((i.2.1 : ℕ) : ℝ) + 1) * (h / 2)) *
        brickAxisNodalHat h j.2.2 ((((i.2.2 : ℕ) : ℝ) + 1) * (h / 2)))
  rw [brickAxisNodalHat_fineVertex hh i.1 j.1, brickAxisNodalHat_fineVertex hh i.2.1 j.2.1,
    brickAxisNodalHat_fineVertex hh i.2.2 j.2.2]

private theorem brickAxisNodalHat_on_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1)) (i : Fin n) (x : ℝ)
    (hx : x ∈ Icc (((k : ℕ) : ℝ) * h) ((((k : ℕ) : ℝ) + 1) * h)) :
    brickAxisNodalHat h i x =
      ∑ p : Fin 2, poissonInteriorAxisScatter n k i p *
        rectangleAxisHat p ((((k : ℕ) : ℝ) + 1 / 2) * h) h x := by
  let t := x / h
  have hleft : ((k : ℕ) : ℝ) ≤ t := (le_div_iff₀ hh).2 hx.1
  have hright : t ≤ ((k : ℕ) : ℝ) + 1 := (div_le_iff₀ hh).2 hx.2
  have hs : (x - ((((k : ℕ) : ℝ) + 1 / 2) * h - h / 2)) / h =
      t - ((k : ℕ) : ℝ) := by
    dsimp only [t]
    field_simp [hh.ne']
    ring
  unfold brickAxisNodalHat
  simp only [Fin.sum_univ_two, poissonInteriorAxisScatter, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Nat.add_zero, rectangleAxisHat, hs, poissonUnitIntervalHat_affine]
  change max 0 (1 - |t - (((i : ℕ) : ℝ) + 1)|) = _
  by_cases hk : (k : ℕ) = (i : ℕ) + 1
  · have hcast : ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith only [hleft, hcast]),
      max_eq_right (by linarith only [hright, hcast])]
    simp [hk, rectangleAxisSlope]
    linarith only [hcast]
  · by_cases hk' : (k : ℕ) = (i : ℕ)
    · have hval : ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by exact_mod_cast hk'
      have hcast : ((k : ℕ) : ℝ) + 1 = ((i : ℕ) : ℝ) + 1 := congrArg (· + 1) hval
      rw [abs_of_nonpos (by linarith only [hright, hcast]),
        max_eq_right (by linarith only [hleft, hcast])]
      simp [hk', rectangleAxisSlope]
      linarith only [hcast]
    · have ho : (k : ℕ) + 1 ≤ i ∨ (i : ℕ) + 2 ≤ k := by omega
      have habs : 1 ≤ |t - (((i : ℕ) : ℝ) + 1)| := by
        rcases ho with h | h
        · have hc : ((k : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
          exact le_trans (by linarith only [hright, hc]) (neg_le_abs _)
        · have hc : ((i : ℕ) : ℝ) + 2 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
          exact le_trans (by linarith only [hleft, hc]) (le_abs_self _)
      rw [max_eq_left (sub_nonpos.mpr habs)]
      simp [hk, hk']

/-- On each closed physical cube, a free trilinear basis function is exactly
the local nodal combination selected by the physical corner scatter. -/
theorem poissonBrickQ1NodalHat_on_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (i : Fin n × Fin n × Fin n)
    {x : V} (hx : x ∈ poissonBrickQ1Cell (poissonUniformBrickCenter n h k) h) :
    poissonBrickQ1NodalHat n h i x =
      ∑ p, poissonBrickCellScatter n k i p *
        poissonBrickQ1Shape (poissonUniformBrickCenter n h k) h p x := by
  let c := poissonUniformBrickCenter n h k
  have hc (a : Fin 3) : x a ∈ Icc (c a - h / 2) (c a + h / 2) := hx a (Set.mem_univ a)
  have hcoord (a : ℕ) (t : ℝ)
      (ht : t ∈ Icc (((a : ℝ) + 1 / 2) * h - h / 2) (((a : ℝ) + 1 / 2) * h + h / 2)) :
      t ∈ Icc ((a : ℝ) * h) (((a : ℝ) + 1) * h) := by
    constructor
    · linarith only [ht.1]
    · linarith only [ht.2]
  let f (p : Fin 2) := poissonInteriorAxisScatter n k.1 i.1 p * rectangleAxisHat p (c 0) h (x 0)
  let g (p : Fin 2) := poissonInteriorAxisScatter n k.2.1 i.2.1 p * rectangleAxisHat p (c 1) h (x 1)
  let w (p : Fin 2) := poissonInteriorAxisScatter n k.2.2 i.2.2 p * rectangleAxisHat p (c 2) h (x 2)
  have hf := brickAxisNodalHat_on_cell hh k.1 i.1 (x 0) (hcoord k.1 _ (hc 0))
  have hg := brickAxisNodalHat_on_cell hh k.2.1 i.2.1 (x 1) (hcoord k.2.1 _ (hc 1))
  have hw := brickAxisNodalHat_on_cell hh k.2.2 i.2.2 (x 2) (hcoord k.2.2 _ (hc 2))
  change brickAxisNodalHat h i.1 (x 0) *
      (brickAxisNodalHat h i.2.1 (x 1) * brickAxisNodalHat h i.2.2 (x 2)) = _
  rw [hf, hg, hw]
  change (∑ p, f p) * ((∑ q, g q) * ∑ r, w r) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [poissonBrickCellScatter, Matrix.kroneckerMap_apply, poissonBrickQ1Shape, f, g, w, c]
  ring

/-- The matrix used by the cubic cycles at every level is the same matrix
obtained by physical integration and assembly on that level. -/
theorem poissonBrickLevelMatrix_physical (m l : ℕ) :
    poissonBrickLevelMatrix m l =
      poissonBrickPhysicalStiffness (poissonSquareLevelSize m l) (poissonSquareLevelWidth m l 1) :=
  (poissonBrickPhysicalStiffness_eq _ (by unfold poissonSquareLevelWidth; positivity)).symm

end
end ElmanSilvesterWathen.Chapter02
