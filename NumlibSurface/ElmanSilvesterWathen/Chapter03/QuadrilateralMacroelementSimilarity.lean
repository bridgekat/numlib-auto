/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQuadrilateralCompactMacroelement

/-! # Physical similarity transport for fitted quadrilateral macroelements -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Matrix MeasureTheory MvPolynomial Set
  TopologicalSpace
open scoped Gradient InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3

section Cell

private theorem quadrilateralShape_sum_one (x : V) :
    ∑ k : Fin 4, quadrilateralShape k x.ofLp = 1 := by
  have hx : (x.ofLp : Fin 2 → ℝ) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, Fin.sum_univ_four]
  simp [equation_1_26]
  ring

/-- The physical chart of the transformed vertices is the same similarity
applied to the original physical chart. -/
theorem quadrilateralElementMap_similarity (c : V) (s : ℝ) (v : Fin 4 → V) (x : V) :
    quadrilateralElementMap (fun k => c + s • v k) x =
      c + s • quadrilateralElementMap v x := by
  change quadrilateralMap (fun k => c + s • v k) x.ofLp =
    c + s • quadrilateralMap v x.ofLp
  unfold quadrilateralMap
  calc
    _ = (∑ k, quadrilateralShape k x.ofLp • c) +
        ∑ k, s • (quadrilateralShape k x.ofLp • v k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_add, smul_comm (quadrilateralShape k x.ofLp) s]
    _ = _ := by
      rw [← Finset.sum_smul, quadrilateralShape_sum_one, one_smul, Finset.smul_sum]

/-- The physical closed cell is transported by the similarity of its vertices. -/
theorem quadrilateralCell_similarity (c : V) (s : ℝ) (v : Fin 4 → V) :
    quadrilateralCell (fun k => c + s • v k) =
      (fun x => c + s • x) '' quadrilateralCell v := by
  change quadrilateralElementMap (fun k => c + s • v k) '' quadrilateralReferenceCell =
    (fun x => c + s • x) '' (quadrilateralElementMap v '' quadrilateralReferenceCell)
  rw [Set.image_image]
  exact Set.image_congr fun x _ => quadrilateralElementMap_similarity c s v x

/-- Fitted meshes with similar vertices have similar closed patch domains. -/
theorem stokesQuadrilateralPatch_closure_similarity {I : Type*} {D₀ D₁ : Opens V}
    (M₀ : PoissonConvexQuadrilateralMesh D₀ I) (M₁ : PoissonConvexQuadrilateralMesh D₁ I)
    (c : V) (s : ℝ) (hvertices : ∀ e j, M₁.vertex e j = c + s • M₀.vertex e j) :
    closure (D₁ : Set V) = (fun x => c + s • x) '' closure (D₀ : Set V) := by
  rw [M₀.closure_eq, M₁.closure_eq, Set.image_iUnion]
  refine Set.iUnion_congr fun e => ?_
  rw [show M₁.vertex e = fun j => c + s • M₀.vertex e j from funext (hvertices e)]
  exact quadrilateralCell_similarity c s (M₀.vertex e)

set_option maxHeartbeats 800000 in
-- Translation cancels in the derivative of the partition of unity.
/-- The physical Jacobian of the bilinear chart scales by the common dilation factor. -/
theorem quadrilateralJacobian_similarity (c : V) (s : ℝ) (v : Fin 4 → V) (x : V) :
    quadrilateralJacobian (fun k => c + s • v k) x = s • quadrilateralJacobian v x := by
  let f (k : Fin 4) (y : V) := quadrilateralShape k y.ofLp
  have hdiff (k : Fin 4) : DifferentiableAt ℝ (f k) x :=
    (referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex k) 1).differentiable
      (by decide) x
  have hD : ∑ k, fderiv ℝ (f k) x = 0 := by
    rw [← fderiv_fun_sum (fun k _ => hdiff k),
      show (fun y => ∑ k, f k y) = fun _ : V => (1 : ℝ) from
        funext quadrilateralShape_sum_one, fderiv_fun_const]
    rfl
  ext i j
  have hzero : ∑ k, fderiv ℝ (f k) x (EuclideanSpace.single i 1) = 0 := by
    simpa only [sum_apply, zero_apply] using
      congrArg (fun T : V →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) hD
  let D (k : Fin 4) := fderiv ℝ (f k) x (EuclideanSpace.single i 1)
  rw [Matrix.smul_apply, quadrilateralJacobian_apply, quadrilateralJacobian_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (∑ k, (c j + s * v k j) * D k) = s * ∑ k, v k j * D k
  calc
    _ = (c j * ∑ k, D k) + s * ∑ k, v k j * D k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [show (∑ k, D k) = 0 from hzero, mul_zero, zero_add]

private theorem abs_det_similarity (c : V) (s : ℝ) (v : Fin 4 → V) (x : V) :
    |(quadrilateralJacobian (fun k => c + s • v k) x).det| =
      s ^ 2 * |(quadrilateralJacobian v x).det| := by
  rw [quadrilateralJacobian_similarity, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (sq_nonneg s)]

private theorem inverse_similarity (c : V) {s : ℝ} (hs : s ≠ 0) {v : Fin 4 → V}
    (hconv : IsCyclicStrictConvexQuadrilateral v) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    (quadrilateralJacobian (fun k => c + s • v k) x)⁻¹ =
      s⁻¹ • (quadrilateralJacobian v x)⁻¹ := by
  let A := quadrilateralJacobian v x
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (quadrilateralJacobian_det_ne_zero_of_convex_vertices hconv x hx)
  rw [quadrilateralJacobian_similarity]
  change (s • A)⁻¹ = s⁻¹ • A⁻¹
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, mul_smul_comm, Matrix.nonsing_inv_mul A hA, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

private theorem gaussRule_const_mul {n : ℕ} (w z : Fin n → ℝ)
    (r : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    quadrilateralGaussRule w z (fun x => r * f x) = r * quadrilateralGaussRule w z f := by
  simp only [quadrilateralGaussRule_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The actual bilinear pressure mass scales by the physical area factor. -/
theorem stokesBilinearQ1MassGauss_similarity {n : ℕ} (w z : Fin n → ℝ)
    (c : V) (s : ℝ) (v : Fin 4 → V) :
    stokesBilinearQ1MassGauss (fun k => c + s • v k) w z =
      s ^ 2 • stokesBilinearQ1MassGauss v w z := by
  ext i l
  simp only [stokesBilinearQ1MassGauss, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← gaussRule_const_mul]
  congr 1
  funext x
  rw [abs_det_similarity, mul_assoc]

set_option maxHeartbeats 750000 in
-- The physical derivative contributes the reciprocal scale at each quadrature node.
/-- The signed physical divergence block gains one factor of the dilation scale. -/
theorem stokesBilinearQ2Q1DivergenceGauss_similarity {n : ℕ} (w z : Fin n → ℝ)
    (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) (c : V) {s : ℝ} (hs : 0 < s)
    {v : Fin 4 → V} (hconv : IsCyclicStrictConvexQuadrilateral v) (a : Fin 2) :
    stokesBilinearQ2Q1DivergenceGauss (fun k => c + s • v k) a w z =
      s • stokesBilinearQ2Q1DivergenceGauss v a w z := by
  ext i k
  simp only [stokesBilinearQ2Q1DivergenceGauss, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    mul_neg, neg_inj, quadrilateralGaussRule_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  let x : V := WithLp.toLp 2 ![z b, z d]
  have hx : x ∈ quadrilateralReferenceCell := by
    change ∀ i, (![z b, z d] : Fin 2 → ℝ) i ∈ Icc (-1 : ℝ) 1
    intro i
    fin_cases i
    · exact hz b
    · exact hz d
  let f := quadrilateralTensorPolynomial q2Axis k
  have he (A : Matrix (Fin 2) (Fin 2) ℝ) :
      eval x.ofLp (triangleGradientPolynomial (s⁻¹ • A) f a) =
        s⁻¹ * eval x.ofLp (triangleGradientPolynomial A f a) := by
    rw [eval_triangleGradientPolynomial, eval_triangleGradientPolynomial,
      Matrix.toEuclideanLin_smul_apply, PiLp.smul_apply, smul_eq_mul]
  change w b * w d * (|(quadrilateralJacobian (fun j => c + s • v j) x).det| *
    (eval x.ofLp (quadrilateralTensorPolynomial q1Axis i) *
      eval x.ofLp (triangleGradientPolynomial
        (quadrilateralJacobian (fun j => c + s • v j) x)⁻¹ f a))) = _
  rw [abs_det_similarity, inverse_similarity c hs.ne' hconv hx, he]
  change _ = s * (w b * w d * (|(quadrilateralJacobian v x).det| *
    (eval x.ofLp (quadrilateralTensorPolynomial q1Axis i) *
      eval x.ofLp (triangleGradientPolynomial (quadrilateralJacobian v x)⁻¹ f a))))
  field_simp

private theorem energyIntegrand_similarity (c : V) {s : ℝ} (hs : s ≠ 0) {v : Fin 4 → V}
    (hconv : IsCyclicStrictConvexQuadrilateral v) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) (u w : V) :
    |(quadrilateralJacobian (fun k => c + s • v k) x).det| *
      ⟪(quadrilateralJacobian (fun k => c + s • v k) x)⁻¹.toEuclideanLin u,
        (quadrilateralJacobian (fun k => c + s • v k) x)⁻¹.toEuclideanLin w⟫_ℝ =
    |(quadrilateralJacobian v x).det| *
      ⟪(quadrilateralJacobian v x)⁻¹.toEuclideanLin u,
        (quadrilateralJacobian v x)⁻¹.toEuclideanLin w⟫_ℝ := by
  rw [abs_det_similarity, inverse_similarity c hs hconv hx,
    Matrix.toEuclideanLin_smul_apply, Matrix.toEuclideanLin_smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  field_simp

end Cell

section Patch

variable {I ι κ : Type*} [Finite I]
  (π : I → LP → ι) (adjacent : I → κ → LV → Prop)

/-- Label the conforming pressure hats and the chosen velocity hats on a fitted quadrilateral
macroelement. For an enclosed patch the velocity labels are the interior nodes. -/
structure StokesQuadrilateralMacroelementBasis {D : Opens V}
    (M : PoissonConvexQuadrilateralMesh D I) where
  pressureNode : ι ≃ M.q1Assembly.nodes
  velocityNode : κ ↪ M.q2Assembly.nodes
  pressureSpace : Submodule ℝ (StokesPressure D)
  velocitySpace : Submodule ℝ (StokesVelocity D)
  pressureBasis : Module.Basis ι ℝ pressureSpace
  velocityBasis : Module.Basis (Fin 2 × κ) ℝ velocitySpace
  pressureIncidence : ∀ e i, M.q1Assembly.nodeIndex e i = pressureNode (π e i)
  velocityIncidence : ∀ e k r, velocityNode k = M.q2Assembly.nodeIndex e r ↔ adjacent e k r
  pressureBasis_eq : ∀ i, (pressureBasis i : StokesPressure D) =
    stokesQuadrilateralQ1NodalPressure M (pressureNode i)
  velocityBasis_eq : ∀ a k, (velocityBasis (a, k) : StokesVelocity D) =
    PiLp.single 2 a (stokesQuadrilateralQ2NodalVelocity M (velocityNode k))

omit [Finite I] in
private theorem scatterSum_mul {T R : Type*} [Fintype I] [Fintype T] [Fintype R]
    (a : I → T → ℝ) (b : I → R → ℝ) (f : I → T → R → ℝ) (s : ℝ) :
    (∑ e, ∑ r, (∑ t, a e t * (s * f e t r)) * b e r) =
      s * ∑ e, ∑ r, (∑ t, a e t * f e t r) * b e r := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun t _ => by ring

variable {D₀ D₁ : Opens V} {M₀ : PoissonConvexQuadrilateralMesh D₀ I}
  {M₁ : PoissonConvexQuadrilateralMesh D₁ I}
  (B₀ : StokesQuadrilateralMacroelementBasis π adjacent M₀)
  (B₁ : StokesQuadrilateralMacroelementBasis π adjacent M₁)
  [IsFiniteMeasure (volume.restrict (D₀ : Set V))]
  [IsFiniteMeasure (volume.restrict (D₁ : Set V))]

local notation "ψ₀" => fun i => (B₀.pressureBasis i : StokesPressure D₀)
local notation "ψ₁" => fun i => (B₁.pressureBasis i : StokesPressure D₁)
local notation "φ₀" => fun k => (B₀.velocityBasis k : StokesVelocity D₀)
local notation "φ₁" => fun k => (B₁.velocityBasis k : StokesVelocity D₁)

set_option maxHeartbeats 2300000 in
-- The actual physical matrices on the two meshes share their nodal scatter indices.
/-- For two fitted patches related by $x=c+s\hat x$ in common nodal labels, the physical
pressure mean and mass acquire $s^2$, the signed divergence pairing acquires $s$, and the
velocity gradient pairing is unchanged. -/
theorem stokesQuadrilateralMacroelement_basisForms_similarity [Finite ι] {s : ℝ} (hs : 0 < s)
    (c : V) (hvertices : ∀ e j, M₁.vertex e j = c + s • M₀.vertex e j) :
    (∀ i, ⟪stokesConstantPressure D₁, (ψ₁) i⟫_ℝ =
      s ^ 2 * ⟪stokesConstantPressure D₀, (ψ₀) i⟫_ℝ) ∧
    (∀ i l, ⟪(ψ₁) i, (ψ₁) l⟫_ℝ = s ^ 2 * ⟪(ψ₀) i, (ψ₀) l⟫_ℝ) ∧
    (∀ i k, stokesPressureForm D₁ ((ψ₁) i) ((φ₁) k) =
      s * stokesPressureForm D₀ ((ψ₀) i) ((φ₀) k)) ∧
    (∀ k l, stokesVelocityForm D₁ ((φ₁) k) ((φ₁) l) =
      stokesVelocityForm D₀ ((φ₀) k) ((φ₀) l)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨w, z, hQ, hz⟩ := exists_stokesMacroelement_twoPointLegendreRule
  have hverts (e : I) : M₁.vertex e = fun j => c + s • M₀.vertex e j :=
    funext (hvertices e)
  have hm {D : Opens V} {M : PoissonConvexQuadrilateralMesh D I}
      (B : StokesQuadrilateralMacroelementBasis π adjacent M) (i l : ι) :
      ⟪(B.pressureBasis i : StokesPressure D), (B.pressureBasis l : StokesPressure D)⟫_ℝ =
        ∑ e : I, ∑ r : LP, (∑ t : LP, (if i = π e t then 1 else 0) *
            stokesBilinearQ1MassGauss (M.vertex e) w z t r) *
          (if l = π e r then 1 else 0) := by
    simp only [B.pressureBasis_eq]
    exact stokesBilinearMacroelement_pressureMass_eq_gauss
      (fun _ : Unit => M) (fun _ => B.pressureNode) π hQ hz
      (fun _ => B.pressureIncidence) () i l
  have hmass (i l : ι) :
      ⟪(ψ₁) i, (ψ₁) l⟫_ℝ = s ^ 2 * ⟪(ψ₀) i, (ψ₀) l⟫_ℝ := by
    rw [hm B₁, hm B₀]
    simp_rw [hverts, stokesBilinearQ1MassGauss_similarity, Matrix.smul_apply, smul_eq_mul]
    exact scatterSum_mul (fun e t => if i = π e t then 1 else 0)
      (fun e r => if l = π e r then 1 else 0)
      (fun e t r => stokesBilinearQ1MassGauss (M₀.vertex e) w z t r) (s ^ 2)
  have meanSum {D : Opens V} {M : PoissonConvexQuadrilateralMesh D I}
      [IsFiniteMeasure (volume.restrict (D : Set V))]
      (B : StokesQuadrilateralMacroelementBasis π adjacent M) (i : ι) :
      ⟪stokesConstantPressure D, (B.pressureBasis i : StokesPressure D)⟫_ℝ =
        ∑ l, ⟪(B.pressureBasis i : StokesPressure D),
          (B.pressureBasis l : StokesPressure D)⟫_ℝ := by
    let : Fintype M.q1Assembly.nodes := Fintype.ofFinite _
    simp only [B.pressureBasis_eq, stokesQuadrilateralQ1NodalPressure_mean_eq_mass_row]
    exact (B.pressureNode.sum_comp (fun j =>
      stokesPressureMass (stokesQuadrilateralQ1NodalPressure M) (B.pressureNode i) j)).symm
  refine ⟨fun i => ?_, hmass, ?_, ?_⟩
  · simp only [meanSum B₁, meanSum B₀, hmass, Finset.mul_sum]
  · rintro i ⟨a, k⟩
    have hb {D : Opens V} {M : PoissonConvexQuadrilateralMesh D I}
        (B : StokesQuadrilateralMacroelementBasis π adjacent M) :
        stokesPressureForm D (B.pressureBasis i) (B.velocityBasis (a, k)) =
          -(∑ e : I, ∑ r : LV, (∑ t : LP, (if i = π e t then 1 else 0) *
              stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z t r) *
            (if adjacent e k r then 1 else 0)) := by
      simp only [B.pressureBasis_eq, B.velocityBasis_eq]
      exact stokesBilinearMacroelement_pressureDivergence_eq_gauss
        (fun _ : Unit => M) (fun _ => B.pressureNode) (fun _ => B.velocityNode) π adjacent
        hQ hz (fun _ => B.pressureIncidence) (fun _ => B.velocityIncidence) () a i k
    have he (e : I) : stokesBilinearQ2Q1DivergenceGauss (M₁.vertex e) a w z =
        s • stokesBilinearQ2Q1DivergenceGauss (M₀.vertex e) a w z := by
      rw [hverts]
      exact stokesBilinearQ2Q1DivergenceGauss_similarity w z hz c hs (M₀.strictConvex e) a
    rw [hb B₁, hb B₀]
    simp_rw [he, Matrix.smul_apply, smul_eq_mul]
    rw [mul_neg]
    exact congrArg Neg.neg (scatterSum_mul (fun e t => if i = π e t then 1 else 0)
      (fun e r => if adjacent e k r then 1 else 0)
      (fun e t r => stokesBilinearQ2Q1DivergenceGauss (M₀.vertex e) a w z t r) s)
  · rintro ⟨a, k⟩ ⟨b, l⟩
    simp only [B₀.velocityBasis_eq, B₁.velocityBasis_eq, stokesVelocityForm_single]
    by_cases hh : a = b
    · simp only [ite_eq_left hh]
      rw [stokesBilinearMacroelement_velocityEnergy_eq_reference
          (fun _ : Unit => M₁) (fun _ => B₁.velocityNode) adjacent
          (fun _ => B₁.velocityIncidence) () k l,
        stokesBilinearMacroelement_velocityEnergy_eq_reference
          (fun _ : Unit => M₀) (fun _ => B₀.velocityNode) adjacent
          (fun _ => B₀.velocityIncidence) () k l]
      refine Finset.sum_congr rfl fun e _ => ?_
      apply setIntegral_congr_fun isCompact_quadrilateralReferenceCell.isClosed.measurableSet
      intro x hx
      rw [hverts]
      exact energyIntegrand_similarity c hs.ne' (M₀.strictConvex e) hx _ _
    · simp only [ite_eq_right hh]

end Patch

section Transport

private def basisTransfer {ι E F : Type*} [Finite ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : Module.Basis ι ℝ E) (f : Module.Basis ι ℝ F) : E ≃ₗ[ℝ] F :=
  e.equivFun.trans f.equivFun.symm

private theorem basisTransfer_apply {ι E F : Type*} [Finite ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : Module.Basis ι ℝ E) (f : Module.Basis ι ℝ F) (i : ι) :
    basisTransfer e f (e i) = f i := by
  classical
  apply f.equivFun.injective
  rw [basisTransfer, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext j
  rw [e.equivFun_self, f.equivFun_self]

private theorem bilinear_eq_scaled_of_basis {ι κ E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ F)
    (U : E →ₗ[ℝ] E') (W : F →ₗ[ℝ] F') (s : ℝ)
    (B : E →L[ℝ] F →L[ℝ] ℝ) (B' : E' →L[ℝ] F' →L[ℝ] ℝ)
    (h : ∀ i k, B' (U (e i)) (W (f k)) = s * B (e i) (f k))
    (p : E) (v : F) : B' (U p) (W v) = s * B p v := by
  have h₁ (i : ι) :
      (B' (U (e i))).toLinearMap.comp W = s • (B (e i)).toLinearMap :=
    f.ext (h i)
  have h₂ : (B'.flip (W v)).toLinearMap.comp U = s • (B.flip v).toLinearMap :=
    e.ext fun i => LinearMap.congr_fun (h₁ i) v
  exact LinearMap.congr_fun h₂ p

private theorem gradientNorm_smul_of_nonneg {D : Opens V}
    {s : ℝ} (hs : 0 ≤ s) (v : StokesVelocity D) :
    stokesVelocityGradientNorm (s • v) = s * stokesVelocityGradientNorm v := by
  have he : stokesVelocityGradientNorm (s • v) ^ 2 =
      (s * stokesVelocityGradientNorm v) ^ 2 := by
    rw [mul_pow, ← stokesVelocityForm_self_eq_gradientNorm_sq D (s • v),
      ← stokesVelocityForm_self_eq_gradientNorm_sq D v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hs (Real.sqrt_nonneg _))).mp he

variable {I ι κ : Type*} [Finite I] [Finite ι] [Finite κ]
  {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
  {D₀ D₁ : Opens V} {M₀ : PoissonConvexQuadrilateralMesh D₀ I}
  {M₁ : PoissonConvexQuadrilateralMesh D₁ I}
  (B₀ : StokesQuadrilateralMacroelementBasis π adjacent M₀)
  (B₁ : StokesQuadrilateralMacroelementBasis π adjacent M₁)
  [IsFiniteMeasure (volume.restrict (D₀ : Set V))]
  [IsFiniteMeasure (volume.restrict (D₁ : Set V))]

set_option maxHeartbeats 5000000 in
-- The four form identities are extended from the basis vectors to all discrete fields.
/-- The matching physical nodal bases induce exact pressure and velocity transport.
The pressure norm scales by $s$, its physical integral by $s^2$, and the
gradient seminorm is invariant. The signed pressure work scales by $s$. -/
theorem stokesQuadrilateralMacroelement_similarityForms {s : ℝ} (hs : 0 < s)
    (c : V) (hvertices : ∀ e j, M₁.vertex e j = c + s • M₀.vertex e j) :
    ∃ (P : B₀.pressureSpace ≃ₗ[ℝ] B₁.pressureSpace)
      (U : B₀.velocitySpace ≃ₗ[ℝ] B₁.velocitySpace),
      (∀ q, ‖P q‖ = s * ‖q‖) ∧
      (∀ q, (∫ x in (D₁ : Set V), (P q : StokesPressure D₁) x) =
        s ^ 2 * (∫ x in (D₀ : Set V), (q : StokesPressure D₀) x)) ∧
      (∀ v, stokesVelocityGradientNorm (U v : StokesVelocity D₁) =
        stokesVelocityGradientNorm (v : StokesVelocity D₀)) ∧
      (∀ q v, stokesPressureForm D₁ (P q : StokesPressure D₁) (U v) =
        s * stokesPressureForm D₀ (q : StokesPressure D₀) v) := by
  obtain ⟨hmean, hmass, hb, ha⟩ :=
    stokesQuadrilateralMacroelement_basisForms_similarity π adjacent B₀ B₁ hs c hvertices
  let P := basisTransfer B₀.pressureBasis B₁.pressureBasis
  let U := basisTransfer B₀.velocityBasis B₁.velocityBasis
  have hp (i : ι) : P (B₀.pressureBasis i) = B₁.pressureBasis i :=
    basisTransfer_apply _ _ i
  have hu (k : Fin 2 × κ) : U (B₀.velocityBasis k) = B₁.velocityBasis k :=
    basisTransfer_apply _ _ k
  let L₀ := (innerSL ℝ (stokesConstantPressure D₀)).comp B₀.pressureSpace.subtypeL
  let L₁ := (innerSL ℝ (stokesConstantPressure D₁)).comp B₁.pressureSpace.subtypeL
  let M₀' := (innerSL ℝ (E := StokesPressure D₀)).bilinearComp
    B₀.pressureSpace.subtypeL B₀.pressureSpace.subtypeL
  let M₁' := (innerSL ℝ (E := StokesPressure D₁)).bilinearComp
    B₁.pressureSpace.subtypeL B₁.pressureSpace.subtypeL
  let A₀ := (stokesVelocityForm D₀).bilinearComp
    B₀.velocitySpace.subtypeL B₀.velocitySpace.subtypeL
  let A₁ := (stokesVelocityForm D₁).bilinearComp
    B₁.velocitySpace.subtypeL B₁.velocitySpace.subtypeL
  let C₀ := (stokesPressureForm D₀).bilinearComp
    B₀.pressureSpace.subtypeL B₀.velocitySpace.subtypeL
  let C₁ := (stokesPressureForm D₁).bilinearComp
    B₁.pressureSpace.subtypeL B₁.velocitySpace.subtypeL
  refine ⟨P, U, ?_, ?_, ?_, ?_⟩
  · intro q
    have h (i l : ι) : M₁' (P (B₀.pressureBasis i)) (P (B₀.pressureBasis l)) =
        s ^ 2 * M₀' (B₀.pressureBasis i) (B₀.pressureBasis l) := by
      rw [hp, hp]
      exact hmass i l
    have he := bilinear_eq_scaled_of_basis B₀.pressureBasis B₀.pressureBasis
      P.toLinearMap P.toLinearMap (s ^ 2) M₀' M₁' h q q
    change ⟪(P q : StokesPressure D₁), (P q : StokesPressure D₁)⟫_ℝ =
      s ^ 2 * ⟪(q : StokesPressure D₀), (q : StokesPressure D₀)⟫_ℝ at he
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _))).mp he
  · intro q
    have he : L₁.toLinearMap.comp P.toLinearMap = s ^ 2 • L₀.toLinearMap :=
      B₀.pressureBasis.ext fun i => by
        change L₁ (P (B₀.pressureBasis i)) = s ^ 2 * L₀ (B₀.pressureBasis i)
        rw [hp]
        exact hmean i
    have hq := LinearMap.congr_fun he q
    change ⟪stokesConstantPressure D₁, (P q : StokesPressure D₁)⟫_ℝ =
      s ^ 2 * ⟪stokesConstantPressure D₀, (q : StokesPressure D₀)⟫_ℝ at hq
    simpa only [stokesConstantPressure_inner] using hq
  · intro v
    have h (k l : Fin 2 × κ) : A₁ (U (B₀.velocityBasis k)) (U (B₀.velocityBasis l)) =
        1 * A₀ (B₀.velocityBasis k) (B₀.velocityBasis l) := by
      rw [hu, hu, one_mul]
      exact ha k l
    have he := bilinear_eq_scaled_of_basis B₀.velocityBasis B₀.velocityBasis
      U.toLinearMap U.toLinearMap 1 A₀ A₁ h v v
    change stokesVelocityForm D₁ (U v) (U v) = 1 * stokesVelocityForm D₀ v v at he
    have heA : stokesVelocityForm D₁ (U v) (U v) = stokesVelocityForm D₀ v v :=
      he.trans (one_mul _)
    have hg : stokesVelocityGradientNorm (U v : StokesVelocity D₁) ^ 2 =
        stokesVelocityGradientNorm (v : StokesVelocity D₀) ^ 2 := by
      calc
        _ = stokesVelocityForm D₁ (U v) (U v) :=
          (stokesVelocityForm_self_eq_gradientNorm_sq D₁ (U v)).symm
        _ = stokesVelocityForm D₀ v v := heA
        _ = _ := stokesVelocityForm_self_eq_gradientNorm_sq D₀ v
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hg
  · intro q v
    have h (i : ι) (k : Fin 2 × κ) : C₁ (P (B₀.pressureBasis i)) (U (B₀.velocityBasis k)) =
        s * C₀ (B₀.pressureBasis i) (B₀.velocityBasis k) := by
      rw [hp, hu]
      change stokesPressureForm D₁ (B₁.pressureBasis i) (B₁.velocityBasis k) =
        s * stokesPressureForm D₀ (B₀.pressureBasis i) (B₀.velocityBasis k)
      exact hb i k
    have he := bilinear_eq_scaled_of_basis B₀.pressureBasis B₀.velocityBasis
      P.toLinearMap U.toLinearMap s C₀ C₁ h q v
    change stokesPressureForm D₁ (P q) (U v) =
      s * stokesPressureForm D₀ q v at he
    exact he

set_option maxHeartbeats 1100000 in
-- The gauge and pressure norm use the volume scaling, while the velocity uses the energy scaling.
/-- A physical similarity transports the local divergence test with the same constant. -/
theorem stokesQuadrilateralMacroelement_localDivergenceTest_of_similarity {s β : ℝ}
    (hs : 0 < s) (c : V) (hvertices : ∀ e j, M₁.vertex e j = c + s • M₀.vertex e j)
    (hlocal : ∀ q : ↥(B₀.pressureSpace ⊓ stokesMeanZeroPressure D₀),
      ∃ v : B₀.velocitySpace,
        stokesVelocityGradientNorm (v : StokesVelocity D₀) ≤ ‖q‖ ∧
        β * ‖q‖ ^ 2 ≤ stokesPressureForm D₀ (q : StokesPressure D₀) v)
    (q₁ : ↥(B₁.pressureSpace ⊓ stokesMeanZeroPressure D₁)) :
    ∃ v : B₁.velocitySpace,
      stokesVelocityGradientNorm (v : StokesVelocity D₁) ≤ ‖q₁‖ ∧
      β * ‖q₁‖ ^ 2 ≤ stokesPressureForm D₁ (q₁ : StokesPressure D₁) v := by
  obtain ⟨P, U, hp, hmean, hgrad, hb⟩ :=
    stokesQuadrilateralMacroelement_similarityForms B₀ B₁ hs c hvertices
  let p₁ : B₁.pressureSpace := ⟨q₁.val, q₁.property.1⟩
  let p₀ := P.symm p₁
  have hP : P p₀ = p₁ := P.apply_symm_apply p₁
  have hzero := hmean p₀
  rw [hP] at hzero
  have hg₁ := (mem_stokesMeanZeroPressure D₁ q₁.val).mp q₁.property.2
  change (∫ x in (D₁ : Set V), q₁.val x) =
    s ^ 2 * (∫ x in (D₀ : Set V), (p₀ : StokesPressure D₀) x) at hzero
  rw [hg₁] at hzero
  have hg₀ : (p₀ : StokesPressure D₀) ∈ stokesMeanZeroPressure D₀ :=
    (mem_stokesMeanZeroPressure D₀ _).mpr
      ((mul_eq_zero.mp hzero.symm).resolve_left (pow_ne_zero _ hs.ne'))
  let q₀ : ↥(B₀.pressureSpace ⊓ stokesMeanZeroPressure D₀) :=
    ⟨p₀, p₀.property, hg₀⟩
  obtain ⟨v, hv, hvb⟩ := hlocal q₀
  have hn := hp p₀
  rw [hP] at hn
  change ‖q₁‖ = s * ‖q₀‖ at hn
  refine ⟨s • U v, ?_, ?_⟩
  · change stokesVelocityGradientNorm (s • (U v : StokesVelocity D₁)) ≤ ‖q₁‖
    rw [gradientNorm_smul_of_nonneg hs.le, hgrad, hn]
    exact mul_le_mul_of_nonneg_left hv hs.le
  · have he := hb p₀ v
    rw [hP] at he
    change β * ‖q₁‖ ^ 2 ≤
      stokesPressureForm D₁ q₁.val (s • (U v : StokesVelocity D₁))
    rw [map_smul, smul_eq_mul, he, hn]
    calc
      _ = s ^ 2 * (β * ‖q₀‖ ^ 2) := by ring
      _ ≤ s ^ 2 * stokesPressureForm D₀ q₀.val v :=
        mul_le_mul_of_nonneg_left hvb (sq_nonneg s)
      _ = _ := by ring

end Transport

section Family

variable {J K I ι κ : Type*} [TopologicalSpace J] [T2Space J] [FirstCountableTopology J]
  [Finite I] [Finite ι] [Finite κ] {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
  {D₀ : J → Opens V} {D₁ : K → Opens V}
  {M₀ : ∀ j, PoissonConvexQuadrilateralMesh (D₀ j) I}
  {M₁ : ∀ k, PoissonConvexQuadrilateralMesh (D₁ k) I}
  (B₀ : ∀ j, StokesQuadrilateralMacroelementBasis π adjacent (M₀ j))
  (B₁ : ∀ k, StokesQuadrilateralMacroelementBasis π adjacent (M₁ k))
  [∀ j, IsFiniteMeasure (volume.restrict (D₀ j : Set V))]
  [∀ k, IsFiniteMeasure (volume.restrict (D₁ k : Set V))]

set_option maxHeartbeats 1400000 in
-- The compact result uses labeled hats, and the physical families use the same incidence.
/-- **Lemma 3.7** of [elman2014finite] for a fitted family normalized by translation
and a common positive dilation on each patch. One constant works on the compact
normalized family and on all physical patches represented by it. The physical
translations and scales may vary over an arbitrary index type. -/
theorem stokesQuadrilateralMacroelement_uniform_localDivergenceTest_of_normalizedFamily
    (S : Set J) (hS : IsCompact S)
    (hvertex : ∀ e, ContinuousOn (fun j => (M₀ j).vertex e) S)
    (hstable : ∀ j ∈ S,
      macroelementStability (D₀ j) (B₀ j).velocitySpace (B₀ j).pressureSpace)
    (normalized : K → J) (hnormalized : ∀ k, normalized k ∈ S)
    (center : K → V) (scale : K → ℝ) (hscale : ∀ k, 0 < scale k)
    (hphysical : ∀ k e i, (M₁ k).vertex e i =
      center k + scale k • (M₀ (normalized k)).vertex e i) :
    ∃ β > 0,
      (∀ j ∈ S, ∀ q : ↥((B₀ j).pressureSpace ⊓ stokesMeanZeroPressure (D₀ j)),
        ∃ v : (B₀ j).velocitySpace,
          stokesVelocityGradientNorm (v : StokesVelocity (D₀ j)) ≤ ‖q‖ ∧
          β * ‖q‖ ^ 2 ≤ stokesPressureForm (D₀ j) (q : StokesPressure (D₀ j)) v) ∧
      (∀ k, ∀ q : ↥((B₁ k).pressureSpace ⊓ stokesMeanZeroPressure (D₁ k)),
        ∃ v : (B₁ k).velocitySpace,
          stokesVelocityGradientNorm (v : StokesVelocity (D₁ k)) ≤ ‖q‖ ∧
          β * ‖q‖ ^ 2 ≤ stokesPressureForm (D₁ k) (q : StokesPressure (D₁ k)) v) := by
  obtain ⟨β, hβ, hlocal⟩ := stokesBilinearMacroelement_uniform_localDivergenceTest M₀
    (fun j => (B₀ j).pressureNode) (fun j => (B₀ j).velocityNode) π adjacent hS hvertex
    (fun j => (B₀ j).pressureIncidence) (fun j => (B₀ j).velocityIncidence)
    (fun j => (B₀ j).velocitySpace) (fun j => (B₀ j).pressureSpace)
    (fun j => (B₀ j).velocityBasis) (fun j => (B₀ j).pressureBasis)
    (fun j => (B₀ j).pressureBasis_eq) (fun j => (B₀ j).velocityBasis_eq) hstable
  exact ⟨β, hβ, hlocal, fun k =>
    stokesQuadrilateralMacroelement_localDivergenceTest_of_similarity
      (B₀ (normalized k)) (B₁ k) (hscale k) (center k) (hphysical k)
      (hlocal (normalized k) (hnormalized k))⟩

end Family

end
end ElmanSilvesterWathen.Chapter03
