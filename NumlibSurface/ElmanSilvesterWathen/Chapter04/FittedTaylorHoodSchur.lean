/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedTaylorHoodRate
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-!
# Schur and block spectra for fitted enclosed Taylor–Hood elements

On a bounded connected regular-open planar Lipschitz domain, the physical
homogeneous Q₂ and mean-zero continuous Q₁ pair has pressure mass uniformly
equivalent to the assembled pressure Schur complement. The exact block
diagonal preconditioner with stiffness and pressure mass has a mesh-independent
spectral gap. The results apply to fitted face-to-face rectangular meshes with
at least two cells and a fixed aspect-ratio bound.
-/

open Matrix Module MeasureTheory TopologicalSpace EuclideanSpace SobolevMultiIndex
open scoped InnerProductSpace Matrix

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2

section Bases

variable {Ω : Opens V} {I : Type*} [Finite I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

private def fittedQ1PressureNodalMap : (M.Vertex → ℝ) →ₗ[ℝ] StokesPressure Ω :=
  (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap.comp
    (M.q1Space.subtype.comp M.q1NodalInterpolation.toLinearMap)

omit [Finite I] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
private theorem fittedQ1PressureNodalMap_injective :
    Function.Injective (fittedQ1PressureNodalMap M) := by
  intro a b h
  exact M.q1NodalInterpolation.injective (Subtype.ext (fnL_injective h))

private theorem fittedQ1PressureNodalMap_one :
    fittedQ1PressureNodalMap M (fun _ => 1) = stokesConstantPressure Ω := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨u, hu, hc⟩ := stokesConstantPressure_mem_rectangleQ1 M
  let a := M.q1NodalInterpolation.symm ⟨u, hu⟩
  have ha : fittedQ1PressureNodalMap M a = stokesConstantPressure Ω := by
    change fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (M.q1NodalInterpolation a).val = _
    rw [M.q1NodalInterpolation.apply_symm_apply]
    exact hc
  obtain ⟨g, hg, hrep, hnod⟩ := M.q1NodalInterpolation_hasRepresentative a
  have he : g =ᵐ[volume.restrict (Ω : Set V)] (fun _ => (1 : ℝ)) := by
    refine hrep.symm.trans ?_
    change (fun x => fittedQ1PressureNodalMap M a x) =ᵐ[volume.restrict (Ω : Set V)]
      (fun _ => (1 : ℝ))
    rw [ha]
    exact (memLp_const (1 : ℝ)).coeFn_toLp
  have hag : a = fun _ => 1 := by
    funext v
    rw [← hnod v]
    obtain ⟨⟨i, j⟩, hv⟩ := v.property
    have hmem : v.val ∈ closure (Ω : Set V) :=
      hv ▸ closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)
    exact hg.eqOn_closure_of_ae_eq Ω.isOpen continuousOn_const he hmem
  rwa [hag] at ha

/-- Interpolating unit nodal data gives the constant pressure in the physical volume space. -/
theorem stokesFittedTaylorHood_nodal_one :
    fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
      (M.q1NodalInterpolation (fun _ => 1)).val = stokesConstantPressure Ω :=
  fittedQ1PressureNodalMap_one M

private def extendNonanchorVertexData (anchor : M.Vertex) (a : {v : M.Vertex // v ≠ anchor} → ℝ) :
    M.Vertex → ℝ :=
  fun v => if hv : v = anchor then 0 else a ⟨v, hv⟩

/-- The physical mean-zero Q₁ space uses one coefficient per nonanchor vertex.
The inserted zero at the anchor fixes the nodal data modulo constants.
Subtracting the volume mean then gives the enclosed pressure representative. -/
def stokesFittedTaylorHoodPressureNodalEquiv (anchor : M.Vertex) :
    ({v : M.Vertex // v ≠ anchor} → ℝ) ≃ₗ[ℝ] stokesRectangleQ1MeanZero M := by
  let : Fintype I := Fintype.ofFinite I
  let F := fittedQ1PressureNodalMap M
  let G := extendNonanchorVertexData M anchor
  let c := stokesConstantPressure Ω
  let project (a : {v : M.Vertex // v ≠ anchor} → ℝ) :=
    stokesPressureMeanZeroProjection Ω (F (G a))
  have hF (a : M.Vertex → ℝ) : F a ∈
      M.q1Space.map (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap :=
    ⟨(M.q1NodalInterpolation a).val, (M.q1NodalInterpolation a).property, rfl⟩
  let T : ({v : M.Vertex // v ≠ anchor} → ℝ) →ₗ[ℝ] stokesRectangleQ1MeanZero M :=
    { toFun := fun a => ⟨project a, by
        refine ⟨?_, stokesPressureMeanZeroProjection_mem Ω _⟩
        change stokesPressureMeanZeroProjection Ω (F (G a)) ∈ _
        rw [stokesPressureMeanZeroProjection_eq_sub_average]
        exact Submodule.sub_mem _ (hF _) (Submodule.smul_mem _ _
          (stokesConstantPressure_mem_rectangleQ1 M))⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        change project (a + b) = project a + project b
        have hG : G (a + b) = G a + G b := by
          funext v
          by_cases hv : v = anchor <;> simp [G, extendNonanchorVertexData, hv]
        simp only [project, hG, map_add, stokesPressureMeanZeroProjection, inner_add_right,
          add_div, add_smul]
        abel
      map_smul' := by
        intro t a
        apply Subtype.ext
        change project (t • a) = t • project a
        have hG : G (t • a) = t • G a := by
          funext v
          by_cases hv : v = anchor <;> simp [G, extendNonanchorVertexData, hv]
        simp only [project, hG, map_smul, stokesPressureMeanZeroProjection, real_inner_smul_right,
          mul_div_assoc, smul_sub, smul_smul] }
  refine LinearEquiv.ofBijective T ⟨?_, ?_⟩
  · intro a b hab
    have he : project a = project b := congrArg Subtype.val hab
    obtain ⟨t, ht⟩ := (stokesPressureMeanZeroProjection_eq_iff Ω _ _).mp he
    have hnod : G a - G b = t • (fun _ => (1 : ℝ)) := by
      apply fittedQ1PressureNodalMap_injective M
      change F (G a - G b) = F (t • (fun _ => (1 : ℝ)))
      rw [F.map_sub, F.map_smul, show F (fun _ => 1) = c from fittedQ1PressureNodalMap_one M]
      exact ht
    have ht0 : t = 0 := by
      have h := congrFun hnod anchor
      simpa [G, extendNonanchorVertexData] using h.symm
    funext v
    have h := congrFun hnod v.val
    exact sub_eq_zero.mp (by simpa [G, extendNonanchorVertexData, v.property, ht0] using h)
  · intro q
    obtain ⟨u, hu, he⟩ := q.property.1
    let d := M.q1NodalInterpolation.symm ⟨u, hu⟩
    have hd : F d = (q : StokesPressure Ω) := by
      change fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (M.q1NodalInterpolation d).val = _
      rw [M.q1NodalInterpolation.apply_symm_apply]
      exact he
    let a (v : {v : M.Vertex // v ≠ anchor}) := d v - d anchor
    refine ⟨a, Subtype.ext ?_⟩
    change project a = (q : StokesPressure Ω)
    have hg : G a - d = (-d anchor) • (fun _ => (1 : ℝ)) := by
      funext v
      by_cases hv : v = anchor
      · simp [G, extendNonanchorVertexData, hv]
      · simp [G, extendNonanchorVertexData, hv, a]
    have hproj : stokesPressureMeanZeroProjection Ω (F (G a)) =
        stokesPressureMeanZeroProjection Ω (F d) := by
      apply (stokesPressureMeanZeroProjection_eq_iff Ω _ _).mpr
      refine ⟨-d anchor, ?_⟩
      rw [← F.map_sub, hg, F.map_smul]
      congr 1
      exact fittedQ1PressureNodalMap_one M
    have hq : ⟪c, (q : StokesPressure Ω)⟫_ℝ = 0 := q.property.2
    change stokesPressureMeanZeroProjection Ω (F (G a)) = _
    rw [hproj, hd]
    simp only [stokesPressureMeanZeroProjection, show
      ⟪stokesConstantPressure Ω, (q : StokesPressure Ω)⟫_ℝ = 0 from hq,
      zero_div, zero_smul, sub_zero]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The pressure basis in the enclosed gauge consists of the physical nodal
hats at the nonanchor vertices with their volume means subtracted. -/
def stokesFittedTaylorHoodPressureBasis (anchor : M.Vertex) :
    Basis {v : M.Vertex // v ≠ anchor} ℝ (stokesRectangleQ1MeanZero M) :=
  Basis.ofEquivFun (stokesFittedTaylorHoodPressureNodalEquiv M anchor).symm

/-- A finite basis of the assembled homogeneous Q₂ velocity carrier. -/
def stokesFittedTaylorHoodVelocityBasis :
    Basis (Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M))) ℝ
      (stokesRectangleQ2VelocitySpace M) := by
  let : FiniteDimensional ℝ (stokesRectangleQ2VelocitySpace M) := by
    change FiniteDimensional ℝ (Chapter08.stokesRectangleQ2ZeroBoundarySpace M)
    infer_instance
  exact Module.finBasis ℝ _

/-- The actual assembled enclosed Taylor–Hood matrices, with the gauged
physical Q₁ vertex basis and zero stabilization. -/
def stokesFittedTaylorHoodMatrices (anchor : M.Vertex) :
    StokesMatrixForms (Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M)))
      {v : M.Vertex // v ≠ anchor} :=
  stokesMatrixForms Ω (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodPressureBasis M anchor) 0

end Bases

section PressureBasis

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- Each basis function is the mean-zero representative of its assembled
Q₁ vertex hat, so the mass matrix measures the actual volume fields. -/
theorem stokesFittedTaylorHoodPressureBasis_apply (anchor : M.Vertex)
    (v : {v : M.Vertex // v ≠ anchor}) :
    (stokesFittedTaylorHoodPressureBasis M anchor v : StokesPressure Ω) =
      stokesPressureMeanZeroProjection Ω
        (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (poissonQ1MassBasis M v.val)) := by
  classical
  rw [stokesFittedTaylorHoodPressureBasis, Basis.coe_ofEquivFun]
  rw [poissonQ1MassBasis, Basis.coe_ofEquivFun]
  change stokesPressureMeanZeroProjection Ω
      (fittedQ1PressureNodalMap M (extendNonanchorVertexData M anchor (Pi.single v 1))) =
    stokesPressureMeanZeroProjection Ω (fittedQ1PressureNodalMap M (Pi.single v.val 1))
  congr 2
  funext w
  by_cases hw : w = anchor
  · subst w
    simp [extendNonanchorVertexData, Pi.single_eq_of_ne v.property.symm]
  · by_cases hwv : w = v.val
    · subst w
      simp [extendNonanchorVertexData, hw]
    · have hn : (⟨w, hw⟩ : {v : M.Vertex // v ≠ anchor}) ≠ v :=
        fun h => hwv (congrArg Subtype.val h)
      simp [extendNonanchorVertexData, hw, Pi.single_eq_of_ne hwv, Pi.single_eq_of_ne hn]

end PressureBasis


set_option maxHeartbeats 500000 in
-- The pressure pairing and the coefficient energy require distinct finite spaces.
private theorem stokesAssembledSchur_lower
    {Ω : Opens V} {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (φ : Basis n ℝ X) (ψ : Basis p ℝ Y)
    (hA : (stokesMatrixForms Ω φ ψ 0).velocity.PosDef)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstable : ∀ q : Y, β * ‖q‖ ≤ ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL‖)
    (q : p → ℝ) :
    let K := stokesMatrixForms Ω φ ψ 0
    β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤
      q ⬝ᵥ (stokesPressureSchur K.velocity K.divergence 0 *ᵥ q) := by
  let K := stokesMatrixForms Ω φ ψ 0
  let S := Chapter03.stokesPressureSchur K.velocity K.divergence
  let D := (stokesPressureForm Ω (ψ.equivFun.symm q : StokesPressure Ω)).comp X.subtypeL
  have hD : ‖D‖ ≤ Real.sqrt (q ⬝ᵥ (S *ᵥ q)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    by_cases hu : u = 0
    · simp [hu]
    let x := φ.equivFun u
    have hx : x ≠ 0 := fun hx => hu (φ.equivFun.injective (hx.trans φ.equivFun.map_zero.symm))
    have henergy : 0 < x ⬝ᵥ (K.velocity *ᵥ x) := by
      simpa using hA.dotProduct_mulVec_pos hx
    have hquot := (Chapter03.stokesPressureSchur_isGreatest hA K.divergence q).2
      (Set.mem_range_self x)
    have hmul := (div_le_iff₀ (Real.sqrt_pos.2 henergy)).mp hquot
    have hfield : φ.equivFun.symm x = u := φ.equivFun.symm_apply_apply u
    have hnorm : Real.sqrt (x ⬝ᵥ (K.velocity *ᵥ x)) ≤ ‖u‖ := by
      rw [(stokesMatrixForms_quadratic Ω φ ψ 0 x q).1, hfield, stokesVelocityForm_apply]
      simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
      exact Chapter08.stokesVelocityGradientNorm_le _
    calc
      ‖D u‖ = |q ⬝ᵥ (K.divergence *ᵥ x)| := by
        rw [stokesMatrixForms_divergence_pairing, hfield, abs_neg]
        rfl
      _ ≤ Real.sqrt (q ⬝ᵥ (S *ᵥ q)) * Real.sqrt (x ⬝ᵥ (K.velocity *ᵥ x)) := hmul
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
  have hs : 0 ≤ q ⬝ᵥ (S *ᵥ q) := by
    simpa using
      (Chapter03.stokesPressureSchur_posSemidef hA K.divergence).dotProduct_mulVec_nonneg q
  have h := (hstable (ψ.equivFun.symm q)).trans hD
  have hsq := (sq_le_sq₀ (mul_nonneg hβ (norm_nonneg _)) (Real.sqrt_nonneg _)).2 h
  rw [mul_pow, Real.sq_sqrt hs] at hsq
  dsimp only
  rw [(stokesMatrixForms_quadratic Ω φ ψ 0 0 q).2]
  simpa [stokesPressureSchur, S, Chapter03.stokesPressureSchur] using hsq

/-- **Theorem 3.22 and equations (4.9), (4.11)** of [elman2014finite] on
fitted enclosed Taylor–Hood meshes. One pressure Schur lower constant works
for every mesh with the given aspect-ratio bound and for every choice of
bases of the homogeneous Q₂ velocity and mean-zero continuous Q₁ pressure
carriers. The pressure mass is the Gram matrix in the physical $L^2$ norm. -/
theorem stokesFittedTaylorHoodSchur
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
      (φ : Basis n ℝ (stokesRectangleQ2VelocitySpace M))
      (ψ : Basis p ℝ (stokesRectangleQ1MeanZero M)),
      let K := stokesMatrixForms Ω φ ψ 0
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ ∀ q,
        β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤
          q ⬝ᵥ (stokesPressureSchur K.velocity K.divergence 0 *ᵥ q) ∧
        q ⬝ᵥ (stokesPressureSchur K.velocity K.divergence 0 *ᵥ q) ≤
          q ⬝ᵥ (K.pressureMass *ᵥ q) := by
  obtain ⟨L, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hbounded hconnected
  have hlift (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω (G q)⟫_ℝ
    have he : stokesDivergence Ω (G q) = (q : StokesPressure Ω) := congrArg Subtype.val (hG q)
    rw [he, real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨β, hβ, hstable⟩ :=
    stokesRectQ2Q1UniformInfSup_connected Ω hbounded hreg hconnected.isPreconnected hρ hL.le hlift
  refine ⟨β, hβ, ?_⟩
  intro I _ _ M R ha n p _ _ _ _ φ ψ
  have hzero (u : stokesRectangleQ2VelocitySpace M) (i : Fin 2) :
      (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 2 1 2 Ω := (u.property i).2
  have hA := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hbounded φ ψ 0 hzero
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  refine ⟨hA, hQ, fun q => ⟨stokesAssembledSchur_lower φ ψ hA hβ.le (hstable M R ha) q, ?_⟩⟩
  simpa [stokesPressureSchur, Chapter03.stokesPressureSchur] using
    stokesMatrixForms_schur_upper_dirichlet Ω φ ψ 0 hzero hA q

private theorem stokesSchurPencil_subset
    {p : Type*} [Fintype p] [DecidableEq p] {S Q : Matrix p p ℝ} {a b : ℝ}
    (hQ : Q.PosDef)
    (hform : ∀ q, a * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ b * (q ⬝ᵥ (Q *ᵥ q))) :
    pencilSpectrum S Q ⊆ Set.Icc a b := by
  intro μ hm
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists S Q μ).mp hm
  have hpos : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
  obtain ⟨hl, hh⟩ := hform q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hh
  exact ⟨le_of_mul_le_mul_right hl hpos, le_of_mul_le_mul_right hh hpos⟩

private theorem zero_notMem_stokesSaddlePencil
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix p n ℝ} {Q : Matrix p p ℝ} (hA : A.PosDef)
    (hS : (0 : ℝ) ∉ pencilSpectrum (stokesPressureSchur A B 0) Q)
    (W : Matrix (n ⊕ p) (n ⊕ p) ℝ) :
    (0 : ℝ) ∉ pencilSpectrum (fromBlocks A Bᵀ B 0) W := by
  intro hz
  have hz' : (0 : ℝ) ∈ pencilSpectrum (fromBlocks A Bᵀ B (-0))
      (stokesBlockDiagonalPreconditioner A Q) := by
    simpa only [mem_pencilSpectrum_iff_det, neg_zero, zero_smul, sub_zero] using hz
  apply hS
  simpa using (stokesPressureMassPreconditioner_pencil_iff hA zero_ne_one).mp hz'

private theorem complexBlockSpectrum_subset_of_pencil
    {j : Type*} [Fintype j] [DecidableEq j] {H W : Matrix j j ℝ}
    (hH : H.IsHermitian) (hW : W.PosDef) {U : Set ℝ} (h : pencilSpectrum H W ⊆ U) :
    spectrum ℂ (complexify (W⁻¹ * H)) ⊆ Complex.ofReal '' U := by
  intro z hz
  have hpencil : z ∈ pencilSpectrum (complexify H) (complexify W) := by
    rw [pencilSpectrum_eq_spectrum_of_isUnit _ ((isUnit_complexify_iff W).mpr hW.isUnit)]
    simpa only [complexify_mul, complexify_inv] using hz
  obtain ⟨r, rfl⟩ := pencilSpectrum_subset_range_ofReal_of_posDef
    ((isHermitian_complexify_iff H).mpr hH) (posDef_complexify_iff.mpr hW) hpencil
  rw [pencilSpectrum_eq_spectrum_of_isUnit _ hW.isUnit] at h
  exact ⟨r, h ((ofReal_mem_spectrum_complexify_iff _ r).mp hz), rfl⟩

/-- **Section 4.2.1** of [elman2014finite] for the assembled homogeneous Q₂
and mean-zero Q₁ pair. One constant bounds both the pressure Schur spectrum
in its mass metric and the two spectral intervals of the left-preconditioned
Stokes matrix with exact stiffness and pressure mass blocks. -/
theorem stokesFittedTaylorHoodBlockSpectrum
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
      (φ : Basis n ℝ (stokesRectangleQ2VelocitySpace M))
      (ψ : Basis p ℝ (stokesRectangleQ1MeanZero M)),
      let K := stokesMatrixForms Ω φ ψ 0
      let S := stokesPressureSchur K.velocity K.divergence 0
      let E := stokesBlockDiagonalPreconditioner K.velocity K.pressureMass
      let H := fromBlocks K.velocity K.divergenceᵀ K.divergence 0
      (∀ q, β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
        q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q)) ∧
      pencilSpectrum S K.pressureMass ⊆ Set.Icc (β ^ 2) 1 ∧
      spectrum ℂ (complexify (E⁻¹ * H)) ⊆ Complex.ofReal ''
        (Set.Icc ((1 - Real.sqrt 5) / 2) ((1 - Real.sqrt (1 + 4 * β ^ 2)) / 2) ∪
          ({1} ∪ Set.Icc ((1 + Real.sqrt (1 + 4 * β ^ 2)) / 2) ((1 + Real.sqrt 5) / 2))) := by
  obtain ⟨β, hβ, hbounds⟩ := stokesFittedTaylorHoodSchur Ω hLipschitz hbounded hreg hconnected hρ
  refine ⟨β, hβ, ?_⟩
  intro I _ _ M R ha n p _ _ _ _ φ ψ
  let K := stokesMatrixForms Ω φ ψ 0
  let S := stokesPressureSchur K.velocity K.divergence 0
  let E := stokesBlockDiagonalPreconditioner K.velocity K.pressureMass
  let H := fromBlocks K.velocity K.divergenceᵀ K.divergence 0
  obtain ⟨hA, hQ, hform⟩ := hbounds M R ha φ ψ
  have hSchur : pencilSpectrum S K.pressureMass ⊆ Set.Icc (β ^ 2) 1 := by
    apply stokesSchurPencil_subset hQ
    intro q
    rw [one_mul]
    exact hform q
  refine ⟨hform, hSchur, ?_⟩
  let intervals := Set.Icc ((1 - Real.sqrt 5) / 2) ((1 - Real.sqrt (1 + 4 * β ^ 2)) / 2) ∪
    ({1} ∪ Set.Icc ((1 + Real.sqrt (1 + 4 * β ^ 2)) / 2) ((1 + Real.sqrt 5) / 2))
  have hE : E.PosDef := stokesBlockDiagonalPreconditioner_posDef hA hQ
  have hH : H.IsHermitian := hA.1.fromBlocks
    (by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]) isHermitian_zero
  apply complexBlockSpectrum_subset_of_pencil hH hE
  change pencilSpectrum H E ⊆ intervals
  intro μ hm
  have hzero : (0 : ℝ) ∉ pencilSpectrum S K.pressureMass :=
    fun hz => (pow_pos hβ 2).not_ge (hSchur hz).1
  have hne : μ ≠ 0 := fun he => zero_notMem_stokesSaddlePencil hA hzero E (he ▸ hm)
  have hlo : stokesSchurLowerBound S K.pressureMass (stokesPressureGauge K.pressureMass 0) β :=
    fun q _ => (hform q).1
  have hhi : ∀ q, q ⬝ᵥ (S *ᵥ q) ≤ (1 : ℝ) ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) :=
    fun q => by simpa using (hform q).2
  have h' := stokesPressureMassPreconditioner_gaugedIntervals hA hQ
    (show K.divergenceᵀ *ᵥ 0 = 0 by simp) hlo hhi
    (show μ ∈ pencilSpectrum (fromBlocks K.velocity K.divergenceᵀ K.divergence (-0)) E by
      simpa only [neg_zero] using hm)
  rcases h'.resolve_left hne with rfl | hn | hp
  · exact Or.inr (Or.inl rfl)
  · left
    norm_num at hn ⊢
    exact hn
  · right
    right
    norm_num at hp ⊢
    exact hp

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 650000 in
-- Specializing the two independently indexed bases also specializes their matrix instances.
/-- **Equations (4.9), (4.11), and (4.19)** of [elman2014finite], on the
assembled fitted Taylor–Hood family in its mean-zero vertex pressure basis.
The lower Schur bound and both spectral intervals use the same constant,
which is uniform in the mesh and in the choice of anchor vertex. -/
theorem stokesFittedTaylorHoodSpectralEquivalence
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex),
      let K := stokesFittedTaylorHoodMatrices M anchor
      let S := stokesPressureSchur K.velocity K.divergence 0
      let E := stokesBlockDiagonalPreconditioner K.velocity K.pressureMass
      let H := fromBlocks K.velocity K.divergenceᵀ K.divergence 0
      (∀ q, β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
        q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q)) ∧
      pencilSpectrum S K.pressureMass ⊆ Set.Icc (β ^ 2) 1 ∧
      spectrum ℂ (complexify (E⁻¹ * H)) ⊆ Complex.ofReal ''
        (Set.Icc ((1 - Real.sqrt 5) / 2) ((1 - Real.sqrt (1 + 4 * β ^ 2)) / 2) ∪
          ({1} ∪ Set.Icc ((1 + Real.sqrt (1 + 4 * β ^ 2)) / 2) ((1 + Real.sqrt 5) / 2))) := by
  obtain ⟨β, hβ, hspec⟩ :=
    stokesFittedTaylorHoodBlockSpectrum Ω hLipschitz hbounded hreg hconnected hρ
  refine ⟨β, hβ, ?_⟩
  intro I _ _ M R ha anchor
  classical
  exact hspec M R ha (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodPressureBasis M anchor)

private theorem stokesUnstabilizedBlockSpectrum_of_comparisons
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A P : Matrix n n ℝ} {B : Matrix p n ℝ} {Q T : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (hP : P.PosDef) (hT : T.PosDef)
    {β δ Δ θ Θ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hΘ : 0 < Θ)
    (hb : ∀ q, β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ q) ∧
      q ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ q) ≤ q ⬝ᵥ (Q *ᵥ q))
    (hAP : ∀ u, δ * (u ⬝ᵥ (P *ᵥ u)) ≤ u ⬝ᵥ (A *ᵥ u) ∧
      u ⬝ᵥ (A *ᵥ u) ≤ Δ * (u ⬝ᵥ (P *ᵥ u)))
    (hQT : ∀ q, θ ^ 2 * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ (Q *ᵥ q) ∧
      q ⬝ᵥ (Q *ᵥ q) ≤ Θ ^ 2 * (q ⬝ᵥ (T *ᵥ q))) :
    spectrum ℂ (complexify ((stokesBlockDiagonalPreconditioner P T)⁻¹ * fromBlocks A Bᵀ B 0)) ⊆
      Complex.ofReal '' (Set.Icc (-(Θ ^ 2)) ((δ - Real.sqrt (δ ^ 2 + 4 * δ * β ^ 2 * θ ^ 2)) / 2) ∪
        Set.Icc δ (Δ + Θ ^ 2)) := by
  let S := stokesPressureSchur A B 0
  have hlo : stokesSchurLowerBound S Q (stokesPressureGauge Q 0) β :=
    fun q _ => (hb q).1
  have hhi : ∀ q, q ⬝ᵥ (S *ᵥ q) ≤ (1 : ℝ) ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) :=
    fun q => by simpa using (hb q).2
  have hV := (stokesSchur_upper_iff hA hQ B 1).mp hhi
  let H := fromBlocks A Bᵀ B 0
  let W := stokesBlockDiagonalPreconditioner P T
  have hW : W.PosDef := stokesBlockDiagonalPreconditioner_posDef hP hT
  have hH : H.IsHermitian := hA.1.fromBlocks
    (by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]) isHermitian_zero
  apply complexBlockSpectrum_subset_of_pencil hH hW
  intro μ hm
  have hSchur := stokesSchurPencil_subset (S := S) (a := β ^ 2) (b := 1) hQ
    (fun q => ⟨(hb q).1, by rw [one_mul]; exact (hb q).2⟩)
  have hzero : (0 : ℝ) ∉ pencilSpectrum S Q :=
    fun hz => (pow_pos hβ 2).not_ge (hSchur hz).1
  have hμ : μ ≠ 0 := fun he => zero_notMem_stokesSaddlePencil hA hzero W (he ▸ hm)
  have h := corollary_4_8 hA hP hQ hT
    (show Bᵀ *ᵥ 0 = 0 by simp) hδ hΔ hΘ hAP hQT hlo hV
    (show μ ∈ pencilSpectrum (fromBlocks A Bᵀ B (-0)) W by
      simpa only [neg_zero] using hm)
  simpa only [Set.mem_union, one_pow, mul_one, one_mul] using h.resolve_left hμ

set_option maxHeartbeats 850000 in
-- The physical basis specialization and the general pencil use independently indexed blocks.
/-- **Theorem 4.7** of [elman2014finite] on the fitted enclosed Taylor–Hood
family in its physical mean-zero vertex pressure basis. If the two SPD
blocks approximate the actual stiffness and mass with the displayed constants,
the corresponding preconditioned pencil has a uniform negative interval and
a uniform positive interval. The comparisons can be imposed with the same
constants on every mesh, independently of its size. -/
theorem stokesFittedTaylorHoodInexactBlockSpectrum
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {δ Δ θ Θ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ β > 0, (δ - Real.sqrt (δ ^ 2 + 4 * δ * β ^ 2 * θ ^ 2)) / 2 < 0 ∧
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex),
      let K := stokesFittedTaylorHoodMatrices M anchor
      let H := fromBlocks K.velocity K.divergenceᵀ K.divergence 0
      ∀ {P T} (_hP : P.PosDef) (_hT : T.PosDef),
        (∀ u, δ * (u ⬝ᵥ (P *ᵥ u)) ≤ u ⬝ᵥ (K.velocity *ᵥ u) ∧
          u ⬝ᵥ (K.velocity *ᵥ u) ≤ Δ * (u ⬝ᵥ (P *ᵥ u))) →
        (∀ q, θ ^ 2 * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q) ∧
          q ⬝ᵥ (K.pressureMass *ᵥ q) ≤ Θ ^ 2 * (q ⬝ᵥ (T *ᵥ q))) →
        spectrum ℂ (complexify ((stokesBlockDiagonalPreconditioner P T)⁻¹ * H)) ⊆
          Complex.ofReal '' (Set.Icc (-(Θ ^ 2))
            ((δ - Real.sqrt (δ ^ 2 + 4 * δ * β ^ 2 * θ ^ 2)) / 2) ∪
            Set.Icc δ (Δ + Θ ^ 2)) := by
  obtain ⟨β, hβ, hbounds⟩ := stokesFittedTaylorHoodSchur Ω hLipschitz hbounded hreg hconnected hρ
  have hgap : δ < Real.sqrt (δ ^ 2 + 4 * δ * β ^ 2 * θ ^ 2) := by
    apply (Real.lt_sqrt hδ.le).2
    have hpos : 0 < 4 * δ * β ^ 2 * θ ^ 2 := by positivity
    linarith
  refine ⟨β, hβ, by linarith, ?_⟩
  intro I _ _ M R ha anchor K H P T hP hT hAP hQT
  classical
  obtain ⟨hA, hQ, hb⟩ := hbounds M R ha (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodPressureBasis M anchor)
  change K.velocity.PosDef at hA
  change K.pressureMass.PosDef at hQ
  exact stokesUnstabilizedBlockSpectrum_of_comparisons hA hQ hP hT
    hβ hδ hΔ hΘ hb hAP hQT

end

end ElmanSilvesterWathen.Chapter04
