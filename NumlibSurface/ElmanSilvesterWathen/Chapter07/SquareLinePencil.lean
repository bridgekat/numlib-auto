/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1WeakMultiplication
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1DirichletApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareDirichletNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineRegular
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeightedSquareSine
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationAsymptotic
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError
import Numlib.Analysis.Sobolev.Compactness

/-! # The physical constant-wind square line pencil -/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "H" => SobolevEuclidean 2 1 2 G
local notation "H₀" => SobolevEuclideanZero 2 1 2 G
local notation "D[" n "," h "]" => poissonUniformSquareDomain n h

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The physical weak form paired with two nodal vectors is the assembled
constant-wind matrix pairing when no streamline stabilization is used. -/
theorem squareQ1LineMatrix_weakForm {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) {Ω : Opens V} (d : D[n,h] = Ω)
    (ε : ℝ) (w : V) (x y : Fin n × Fin n → ℝ) :
    let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω :=
      d ▸ squareQ1DirichletNodalMap M
    ((convectionDiffusionForm Ω ε (constantTransportWind Ω w)).restrict
      (SobolevEuclideanZero 2 1 2 Ω)) (U x) (U y) =
      (squareQ1LineMatrix n h ε w *ᵥ x) ⬝ᵥ y := by
  subst Ω
  let φ (i : Fin n × Fin n) :=
    ((poissonQ1MassBasis M.mesh) (M.interiorEmbedding i) : SobolevEuclidean 2 1 2 D[n,h])
  let W := constantTransportWind D[n,h] w
  have hW : (W : V → V) =ᵐ[volume.restrict (D[n,h] : Set V)] fun _ => w :=
    MemLp.coeFn_toLp (memLp_top_const w)
  have hA := Chapter06.PoissonUniformSquareMesh.streamlineMatrix_eq_stencil M ε 0 w W hW
  have hmat : squareQ1LineMatrix n h ε w = (convectionDiffusionForm D[n,h] ε W).gramMatrix φ := by
    simpa only [squareQ1LineMatrix, streamlineDiffusionMatrix, streamlineDiffusionStabilization,
      zero_smul, Finset.sum_const_zero, add_zero, convectionDiffusionMatrix, φ] using hA.symm
  change convectionDiffusionForm D[n,h] ε W (squareQ1LineNodalMap M x)
    (squareQ1LineNodalMap M y) = _
  rw [squareQ1LineNodalMap_eq_sum, squareQ1LineNodalMap_eq_sum, hmat, dotProduct_comm]
  exact ((convectionDiffusionForm D[n,h] ε W).dotProduct_gramMatrix_mulVec_real φ x y).symm

set_option maxHeartbeats 1300000 in
-- Identify the two definitions of the bounded constant wind on the same physical square.
private theorem squareQ1UnitSquareForm_weakForm {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (d : D[n,h] = G)
    (ε : ℝ) (w : V) (x y : Fin n × Fin n → ℝ) :
    let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] H₀ := d ▸ squareQ1DirichletNodalMap M
    squareConvectionDiffusionDirichletSesqForm ε w (U x) (U y) =
      (squareQ1LineMatrix n h ε w *ᵥ x) ⬝ᵥ y := by
  have he := squareQ1LineMatrix_weakForm M d ε w x y
  rw [constantTransportWind_eq_closureWindLp
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one) w] at he
  exact he

private theorem squarePhysicalVolume_compact :
    IsCompactOperator (poissonVolumeValue : H →L[ℝ] poissonL2 G) := by
  let : IsFiniteMeasure (volume.restrict (G : Set V)) :=
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isFiniteMeasure_volume_restrict
  have hm : volume (G : Set V) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using
      (measure_lt_top (volume.restrict (G : Set V)) univ).ne
  let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := (SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := 2) (rectangularCavity_isSobolevExtensionDomainAll zero_lt_one zero_lt_one 2)
    hm).isCompactOperator
  rwa [toLpₗ_self] at h

private theorem transportedSquareQ1Nodal_injective {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) {Ω : Opens V} (d : D[n,h] = Ω) :
    Function.Injective
      (d ▸ squareQ1DirichletNodalMap M :
        (Fin n × Fin n → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω) := by
  subst Ω
  exact squareQ1DirichletNodalMap_injective M

set_option maxHeartbeats 2000000 in
-- Apply the compact Galerkin result to the simple first weighted square sine mode.
/-- A consistent square Dirichlet line pencil with dense physical trial spaces
has its least positive real eigenvalue converging to the first square sine value. -/
theorem squareLinePhysicalPencil_converges {ind : ℕ → Type*}
    [∀ j, Fintype (ind j)] [∀ j, DecidableEq (ind j)] {h : ℕ → ℝ}
    {M R : ∀ j, Matrix (ind j) (ind j) ℝ} {ε : ℝ} (hε : 0 < ε) (w : V)
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] H₀) (hU : ∀ j, Function.Injective (U j))
    (hw : IsWeakMultiplication G h R (fun j => (H₀).subtype.comp (U j)) (fun _ => 2 * ε))
    (hdense : ∀ (u : H₀) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ)
    (hA : ∀ (j : ℕ) (x y : ind j → ℝ),
      squareConvectionDiffusionDirichletSesqForm ε w (U j x) (U j y) = (M j *ᵥ x) ⬝ᵥ y) :
    ∃ μ : ℕ → ℝ,
      Tendsto μ atTop (𝓝 (weightedSquareSineEigenvalue ε (2 * ε) w 0 0)) ∧
      ∀ᶠ j in atTop,
        IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum (M j) (h j ^ 2 • R j)} (μ j) := by
  obtain ⟨c, hc, hcoer⟩ := squareConvectionDiffusionDirichletSesqForm_isCoercive hε w
  have hr : 0 < 2 * ε := by positivity
  let μ₀ := weightedSquareSineEigenvalue ε (2 * ε) w 0 0
  let A := squareConvectionDiffusionDirichletSesqForm ε w
  let u₀ := weightedSquareSineH10 ε w 0 0
  let v₀ := weightedSquareSineH10 ε (-w) 0 0
  have hmin : IsLeast {m : ℝ | 0 < m ∧ ∃ u : H₀, u ≠ 0 ∧
      ∀ v : H₀, A u v = m * weakMultiplicationPairing G (fun _ => 2 * ε) u.val v.val} μ₀ := by
    refine ⟨⟨weightedSquareSineEigenvalue_first_pos hε hr w, u₀,
      weightedSquareSine_weakEigenpair hε hr w 0 0⟩, ?_⟩
    rintro m ⟨_, u, hnu, hmode⟩
    exact (lemma_7_6 hε hr w).2.2 m u ⟨hnu, hmode⟩
  obtain ⟨μ, hμ, hdisc⟩ :=
    theorem_7_8 U hU hw A hc hcoer squarePhysicalVolume_compact hdense
      (u₀ := u₀) (w₀ := v₀) (weightedSquareSine_weakEigenpair hε hr w 0 0).2 hmin
      (weightedSquareSine_first_simple hε hr w) (weightedSquareSine_first_leftEigenpair hε hr w)
      (weightedSquareSine_first_pairing_pos ε hr w).ne'
  refine ⟨μ, hμ, ?_⟩
  filter_upwards [hdisc] with j hj
  simpa only [mem_pencilSpectrum_iff_dotProduct, ← hA j] using hj

set_option maxHeartbeats 2400000 in
-- The varying coefficient spaces are transported to the same physical unit square.
/-- The physical horizontal line pencils for constant wind have eventually
a least positive real eigenvalue. It converges to the explicit first
weighted sine eigenvalue with weight (2epsilon). -/
theorem squareQ1LineJacobi_pencil_converges (n : ℕ → ℕ) (h : ℕ → ℝ)
    (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1) (ht : Tendsto h atTop (𝓝 0))
    (d : ∀ j, D[n j,h j] = G) (M : ∀ j, PoissonUniformSquareMesh (n j) (hpos j))
    {ε : ℝ} (hε : 0 < ε) (w : V) :
    ∃ μ : ℕ → ℝ,
      Tendsto μ atTop (𝓝 (weightedSquareSineEigenvalue ε (2 * ε) w 0 0)) ∧
      ∀ᶠ j in atTop, IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum
        (squareQ1LineMatrix (n j) (h j) ε w)
        (h j ^ 2 • squareQ1LineJacobiRemainder (n j) (h j) ε w)} (μ j) := by
  let U (j : ℕ) : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] H₀ :=
    d j ▸ squareQ1DirichletNodalMap (M j)
  have hu (j : ℕ) : Function.Injective (U j) :=
    transportedSquareQ1Nodal_injective (M j) (d j)
  have hUeq (j : ℕ) : (H₀).subtype.comp (U j) = d j ▸ squareQ1LineNodalMap (M j) := by
    have he (Ω : Opens V) (hΩ : D[n j,h j] = Ω) :
        (SobolevEuclideanZero 2 1 2 Ω).subtype.comp
            (hΩ ▸ squareQ1DirichletNodalMap (M j) :
            (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω) =
          hΩ ▸ squareQ1LineNodalMap (M j) := by
      subst Ω
      rfl
    exact he G (d j)
  have hw := squareQ1LineJacobi_isWeakMultiplication n h hpos hsize ht d M ε w
  have hw' : IsWeakMultiplication G h
      (fun j => squareQ1LineJacobiRemainder (n j) (h j) ε w)
      (fun j => (H₀).subtype.comp (U j)) (fun _ => 2 * ε) := by
    simp_rw [hUeq]
    exact hw
  have hdense (u : H₀) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ :=
    squareQ1DirichletNodalMap_eventually_approximate
      (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded n h hpos ht d M u hδ
  have hA (j : ℕ) (x y : Fin (n j) × Fin (n j) → ℝ) :
      squareConvectionDiffusionDirichletSesqForm ε w (U j x) (U j y) =
        (squareQ1LineMatrix (n j) (h j) ε w *ᵥ x) ⬝ᵥ y :=
    squareQ1UnitSquareForm_weakForm (M j) (d j) ε w x y
  exact squareLinePhysicalPencil_converges hε w U hu hw' hdense hA

/-- The constant-wind square Galerkin matrix has a positive quadratic
form on every nonzero free nodal array. -/
theorem squareQ1UnitSquareMatrix_dotProduct_pos {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (d : D[n,h] = G)
    {ε : ℝ} (hε : 0 < ε) (w : V) (x : Fin n × Fin n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (squareQ1LineMatrix n h ε w *ᵥ x) := by
  let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] H₀ := d ▸ squareQ1DirichletNodalMap M
  have hu : U x ≠ 0 := fun he =>
    hx ((transportedSquareQ1Nodal_injective M d) (he.trans (map_zero U).symm))
  obtain ⟨c, hc, ha⟩ := squareConvectionDiffusionDirichletSesqForm_isCoercive hε w
  have hp : 0 < c * ‖U x‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))
  exact (hp.trans_le (ha (U x))).trans_eq ((squareQ1UnitSquareForm_weakForm M d ε w x x).trans
    (dotProduct_comm _ _))

private theorem blockDiagPart_isUnit_of_positive_quadratic {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β] (p : ι → β) (A : Matrix ι ι ℝ)
    (hA : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    IsUnit (blockDiagPart p A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hDv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  let w (j : ι) := if p j = p i then v j else 0
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h i
    exact hi (by simpa only [w, ite_eq_left rfl, Pi.zero_apply] using he)
  have hzero : w ⬝ᵥ (A *ᵥ w) = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p j = p i
    · have hAv : (A *ᵥ w) j = (blockDiagPart p A *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : p k = p i
        · simp [w, hk, blockDiagPart_apply, hj]
        · have hki : p i ≠ p k := fun h => hk h.symm
          simp [w, hk, blockDiagPart_apply, hj, hki]
      rw [hAv, hDv, Pi.zero_apply, mul_zero]
    · simp [w, hj]
  exact (hA w hw).ne' hzero

/-- The square line blocks are invertible at every positive grid spacing
that realizes the unit square. -/
theorem squareQ1UnitSquareLineDiagonal_isUnit {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (d : D[n,h] = G) {ε : ℝ} (hε : 0 < ε) (w : V) :
    IsUnit (blockDiagPart Prod.snd (squareQ1LineMatrix n h ε w)) :=
  blockDiagPart_isUnit_of_positive_quadratic Prod.snd _
    (squareQ1UnitSquareMatrix_dotProduct_pos M d hε w)

set_option maxHeartbeats 1500000 in
-- Identify the two bounded constant winds after transporting the domain.
/-- The fitted P₁ transport matrix pairs the physical Dirichlet reconstructions
on the unit square. -/
theorem squareP1UnitSquareForm_weakForm {n : ℕ} {h : ℝ} (hh : 0 < h)
    (d : D[n,h] = G) (ε : ℝ) (w : V) (x y : Fin n × Fin n → ℝ) :
    let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] H₀ := d ▸ squareP1DirichletNodalMap hh
    squareConvectionDiffusionDirichletSesqForm ε w (U x) (U y) =
      (squareP1TransportMatrix hh ε w *ᵥ x) ⬝ᵥ y := by
  have he (Z : Opens V) (hZ : D[n,h] = Z) :
      let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Z :=
        hZ ▸ squareP1DirichletNodalMap hh
      ((convectionDiffusionForm Z ε (constantTransportWind Z w)).restrict
        (SobolevEuclideanZero 2 1 2 Z)) (U x) (U y) =
        (squareP1TransportMatrix hh ε w *ᵥ x) ⬝ᵥ y := by
    subst Z
    change convectionDiffusionForm D[n,h] ε (constantTransportWind D[n,h] w)
      (squareP1NodalMap hh x) (squareP1NodalMap hh y) = _
    rw [dotProduct_comm, squareP1TransportMatrix_bilinear]
  have hw := he G d
  rw [constantTransportWind_eq_closureWindLp
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one) w] at hw
  exact hw

private theorem transportedSquareP1Nodal_injective {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Ω : Opens V} (d : D[n,h] = Ω) :
    Function.Injective
      (d ▸ squareP1DirichletNodalMap hh :
        (Fin n × Fin n → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω) := by
  subst Ω
  exact squareP1DirichletNodalMap_injective hh

/-- Positive diffusivity gives a positive quadratic form on the fitted
triangular Dirichlet coefficients for every constant wind. -/
theorem squareP1UnitSquareMatrix_dotProduct_pos {n : ℕ} {h : ℝ} (hh : 0 < h)
    (d : D[n,h] = G) {ε : ℝ} (hε : 0 < ε) (w : V)
    (x : Fin n × Fin n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (squareP1TransportMatrix hh ε w *ᵥ x) := by
  let U : (Fin n × Fin n → ℝ) →ₗ[ℝ] H₀ := d ▸ squareP1DirichletNodalMap hh
  have hu : U x ≠ 0 := fun he =>
    hx ((transportedSquareP1Nodal_injective hh d) (he.trans (map_zero U).symm))
  obtain ⟨c, hc, ha⟩ := squareConvectionDiffusionDirichletSesqForm_isCoercive hε w
  have hp : 0 < c * ‖U x‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))
  exact (hp.trans_le (ha (U x))).trans_eq ((squareP1UnitSquareForm_weakForm hh d ε w x x).trans
    (dotProduct_comm _ _))

/-- Every fitted P₁ horizontal diagonal block is invertible for positive diffusivity. -/
theorem squareP1UnitSquareLineDiagonal_isUnit {n : ℕ} {h : ℝ} (hh : 0 < h)
    (d : D[n,h] = G) {ε : ℝ} (hε : 0 < ε) (w : V) :
    IsUnit (blockDiagPart Prod.snd (squareP1TransportMatrix (n := n) hh ε w)) :=
  blockDiagPart_isUnit_of_positive_quadratic Prod.snd _
    (squareP1UnitSquareMatrix_dotProduct_pos hh d hε w)

set_option maxHeartbeats 2200000 in
-- Align the family of physical triangular trial maps with the fixed unit-square pencil.
/-- The least positive real eigenvalue of the fitted P₁ line pencil
converges to the first weighted square sine eigenvalue. -/
theorem squareP1LineJacobi_pencil_converges (n : ℕ → ℕ) (h : ℕ → ℝ)
    (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1) (ht : Tendsto h atTop (𝓝 0))
    (d : ∀ j, D[n j,h j] = G) {ε : ℝ} (hε : 0 < ε) (w : V) :
    ∃ μ : ℕ → ℝ,
      Tendsto μ atTop (𝓝 (weightedSquareSineEigenvalue ε (2 * ε) w 0 0)) ∧
      ∀ᶠ j in atTop, IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum
        (squareP1TransportMatrix (n := n j) (hpos j) ε w)
        (h j ^ 2 • squareP1LineJacobiRemainder (hpos j) ε w)} (μ j) := by
  let U (j : ℕ) : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] H₀ :=
    d j ▸ squareP1DirichletNodalMap (hpos j)
  have hu (j : ℕ) : Function.Injective (U j) :=
    transportedSquareP1Nodal_injective (hpos j) (d j)
  have hUeq (j : ℕ) : (H₀).subtype.comp (U j) = d j ▸ squareP1NodalMap (hpos j) := by
    have he (Z : Opens V) (hZ : D[n j,h j] = Z) :
        (SobolevEuclideanZero 2 1 2 Z).subtype.comp
            (hZ ▸ squareP1DirichletNodalMap (hpos j) :
            (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Z) =
          hZ ▸ squareP1NodalMap (hpos j) := by
      subst Z
      rfl
    exact he G (d j)
  have hw : IsWeakMultiplication G h
      (fun j => squareP1LineJacobiRemainder (hpos j) ε w)
      (fun j => (H₀).subtype.comp (U j)) (fun _ => 2 * ε) := by
    simp_rw [hUeq]
    exact lineSplitting_weakMultiplication n h hpos hsize ht d ε w
  have hdense (u : H₀) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ :=
    squareP1DirichletNodal_approximation
      (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded n h hpos ht d u hδ
  have ha (j : ℕ) (x y : Fin (n j) × Fin (n j) → ℝ) :
      squareConvectionDiffusionDirichletSesqForm ε w (U j x) (U j y) =
        (squareP1TransportMatrix (hpos j) ε w *ᵥ x) ⬝ᵥ y :=
    squareP1UnitSquareForm_weakForm (hpos j) (d j) ε w x y
  exact squareLinePhysicalPencil_converges hε w U hu hw hdense ha

end
end ElmanSilvesterWathen.Chapter07
