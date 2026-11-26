/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter08.FittedQ1ProjectionLinearization
import NumlibSurface.ElmanSilvesterWathen.Chapter08.FittedStabilizedLinearization

/-!
# Schur bounds for the fitted equal-order pressure projection

Uniform stability of the physical Stokes method gives a pressure Schur
lower bound on the enclosed mean-zero space. The pressure mass and the
Dirichlet divergence estimate give its upper bound. The inverse-velocity
comparison transfers these estimates to the linearization (8.50) of
[elman2014finite] under a viscosity-relative Sobolev bound on the winds.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable {I n m : Type*} [Fintype I] [Fintype n] [Fintype m] [DecidableEq n]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

set_option maxHeartbeats 3600000 in
-- Test the physical mixed stability estimate with a pure pressure vector.
private theorem projectionInfSup_of_bStable
    (M : PoissonRectangleQ1Mesh Ω I) {X : Submodule ℝ U}
    (φ : Basis n ℝ X) (ψ : Basis m ℝ (stokesRectangleQ1MeanZero M))
    {γ : ℝ} (hstable : ∀ z : StokesDiscretePair Ω X (stokesRectangleQ1MeanZero M),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω X (stokesRectangleQ1MeanZero M) -
        stokesRectanglePressureProjectionPenalty M X (stokesRectangleQ1MeanZero M)) z‖)
    (hA : (stokesFittedQ1Q1Matrices M φ ψ).velocity.PosDef) (q : m → ℝ) :
    let K := stokesFittedQ1Q1Matrices M φ ψ
    γ * Real.sqrt (energy K.pressureMass q) ≤
      stokesStabilizedInfSup K.velocity K.divergence K.stabilization q := by
  let Y := stokesRectangleQ1MeanZero M
  let K := stokesFittedQ1Q1Matrices M φ ψ
  let p := ψ.equivFun.symm q
  let s := Real.sqrt (energy (Chapter03.stokesPressureSchur K.velocity K.divergence) q)
  let j := Real.sqrt (energy K.stabilization q)
  let z : StokesDiscretePair Ω X Y := WithLp.toLp 1 (0, p)
  let F := stokesDiscreteMixedForm Ω X Y - stokesRectanglePressureProjectionPenalty M X Y
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hj : 0 ≤ j := Real.sqrt_nonneg _
  have hdiv (v : X) : |stokesPressureForm Ω p v| ≤ s * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    let x := φ.equivFun v
    have hx : x ≠ 0 := fun h => hv (φ.equivFun.injective (h.trans φ.equivFun.map_zero.symm))
    have he : 0 < energy K.velocity x := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    have hquot := (Chapter03.stokesPressureSchur_isGreatest hA K.divergence q).2
      (Set.mem_range_self x)
    have hmul := (div_le_iff₀ (Real.sqrt_pos.2 he)).mp hquot
    have hv' : φ.equivFun.symm x = v := φ.equivFun.symm_apply_apply v
    have hg : Real.sqrt (energy K.velocity x) ≤ ‖v‖ := by
      change Real.sqrt (energy (stokesMatrixForms Ω φ ψ K.stabilization).velocity x) ≤ _
      rw [(stokesMatrixForms_quadratic Ω φ ψ K.stabilization x q).1, hv',
        stokesVelocityForm_apply]
      simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
      exact stokesVelocityGradientNorm_le _
    rw [← abs_neg (stokesPressureForm Ω p v), ← hv',
      ← stokesMatrixForms_divergence_pairing Ω φ ψ K.stabilization x q, hv']
    exact hmul.trans (mul_le_mul_of_nonneg_left hg hs)
  have hpen (r : Y) : |stokesRectanglePressureProjectionForm M p r| ≤ j * ‖r‖ := by
    have hj' : j = ‖(p : P) - stokesRectanglePZeroProjection M p‖ := by
      change Real.sqrt (energy (stokesFittedQ1Q1ProjectionMatrix M ψ) q) = _
      rw [stokesFittedQ1Q1ProjectionMatrix_pairing, stokesRectanglePressureProjectionForm_self,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hj']
    exact stokesRectanglePressureProjectionForm_abs_le M p r
  have hz : ‖z‖ = Real.sqrt (energy K.pressureMass q) := by
    change ‖z‖ = Real.sqrt (energy (stokesMatrixForms Ω φ ψ K.stabilization).pressureMass q)
    rw [(stokesMatrixForms_quadratic Ω φ ψ K.stabilization 0 q).2,
      Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_eq_of_L1]
    change ‖(0 : X)‖ + ‖p‖ = _
    rw [norm_zero, zero_add]
    rfl
  have hF : ‖F z‖ ≤ s + j := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hs hj)
    intro w
    have hrow : F z w = -stokesPressureForm Ω p w.fst -
        stokesRectanglePressureProjectionForm M p w.snd := by
      change stokesDiscreteMixedForm Ω X Y z w - stokesRectanglePressureProjectionForm M p w.snd = _
      rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
      change stokesVelocityForm Ω 0 w.fst - stokesPressureForm Ω w.snd 0 -
        stokesPressureForm Ω p w.fst - _ = _
      simp
    rw [hrow, Real.norm_eq_abs, WithLp.prod_norm_eq_of_L1]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, mul_add]
    exact add_le_add ((hdiv w.fst).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hj) (norm_nonneg _)))
      ((hpen w.snd).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs) (norm_nonneg _)))
  change γ * Real.sqrt (energy K.pressureMass q) ≤ s + j
  rw [← hz]
  exact (hstable z).trans hF

set_option maxHeartbeats 4600000 in
-- Resolve the domain-level divergence lift and the mesh-level homogeneous trace together.
/-- The fitted pressure-projected Stokes Schur form is uniformly comparable
to the consistent pressure mass in the volume-mean-zero gauge. The lower
bound uses the common cell size at each mesh level and the uniform aspect
bound. The upper bound is twice the mass by the physical projection. -/
theorem stokesFittedQ1Q1_stokesSchurBounds
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (ι k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) (hs : ∀ k i, ((M k).cells i).size = (M k).meshSize) :
    ∃ γ > 0, ∀ k {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v],
      let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
      ∀ (φ : Basis v ℝ (stokesRectangleQ1VelocityTestSpace (M k) (R k) hI))
        (ψ : Basis p ℝ (stokesRectangleQ1MeanZero (M k))),
        let K := stokesFittedQ1Q1Matrices (M k) φ ψ
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ K.stabilization.PosSemidef ∧
          ∀ q, γ * energy K.pressureMass q ≤ energy S q ∧
            energy S q ≤ 2 * energy K.pressureMass q := by
  let hI := fun k => (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
  let X := fun k => stokesRectangleQ1VelocityTestSpace (M k) (R k) (hI k)
  have hcover (k : ℕ) : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hX (k : ℕ) : X k ≤ stokesZeroBoundaryVelocity Ω :=
    stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M k) (R k) (hI k) (hcover k)
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, G, hGn, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain
    hLipschitz hb hc
  have hdiv (q : stokesMeanZeroPressure Ω) : ∃ u : stokesZeroBoundaryVelocity Ω,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) u := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGn (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ inner ℝ (q : P) (stokesDivergence Ω (G q))
    rw [show stokesDivergence Ω (G q) = (q : P) from congrArg Subtype.val (hG q),
      real_inner_self_eq_norm_sq]
    rfl
  let data := hLipschitz.boundaryData hb
  let tr := hLipschitz.traceFamily hb
  have hmem (k : ℕ) (v : U)
      (hv : ∀ a, v a ∈ (M k).q1TestSpace tr (poissonRectangleDirichletSides (M k) (R k))) :
      v ∈ X k := by
    intro a
    refine ⟨(hv a).1, ?_⟩
    let Γ := (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k))
    have hσ : data.σ.restrict Γ = data.σ :=
      Measure.restrict_eq_self_of_ae_mem (data.ae_mem_frontier.mono fun _ hx => hcover k hx)
    have htr : poissonBoundaryTrace tr Γ (v a) = 0 := (hv a).2
    have hzero : tr.traceL 2 ENNReal.ofNat_ne_top (v a) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have h := (poissonBoundaryTrace_ae_eq tr Γ (v a)).symm.trans
        (Lp.eq_zero_iff_ae_eq_zero.mp htr)
      exact h.filter_mono (ae_mono hσ.ge)
    have hx := hLipschitz.mem_zero_of_traceL_eq_zero hb 2 ENNReal.ofNat_ne_top hzero
    let localTrace := (M k).triangulation.traceFamily (hI k)
    change poissonBoundaryTrace localTrace Γ (v a) = 0
    unfold poissonBoundaryTrace
    rw [ContinuousLinearMap.comp_apply,
      localTrace.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hx, map_zero]
  obtain ⟨β, hβ, hstable⟩ := exists_stokesRectangleQ1Projection_bStable M R X hX tr hmem
    hρ ha hh hs hL.le hr.le hball hdiv
  refine ⟨β ^ 2 / 2, by positivity, ?_⟩
  intro k v p _ _ _ iEdge φ ψ K S
  have hzero (u : X k) := hX k u.property
  have hA : K.velocity.PosDef := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hb φ ψ
    K.stabilization hzero
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ K.stabilization
  have hC : K.stabilization.PosSemidef := stokesFittedQ1Q1ProjectionMatrix_posSemidef (M k) ψ
  have hCQ := stokesFittedQ1Q1ProjectionMatrix_le_mass (M k) φ ψ
  refine ⟨hA, hQ, hC, fun q => ⟨?_, ?_⟩⟩
  · exact stokesStabilizedSchur_lower_of_infSup hA K.divergence hC hQ.posSemidef hβ.le q
      (projectionInfSup_of_bStable (M k) φ ψ (hstable k) hA q)
  · have hdivUpper := stokesMatrixForms_schur_upper_dirichlet Ω φ ψ K.stabilization hzero hA q
    have hCUpper := hCQ.dotProduct_mulVec_nonneg q
    change 0 ≤ q ⬝ᵥ ((K.pressureMass - K.stabilization) *ᵥ q) at hCUpper
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hCUpper
    change energy (Chapter03.stokesPressureSchur K.velocity K.divergence + K.stabilization) q ≤ _
    rw [add_mulVec, dotProduct_add, two_mul]
    exact add_le_add hdivUpper hCUpper

set_option maxHeartbeats 3600000 in
-- Compare the two physical Sobolev arguments in the stiffness metric.
omit [DecidableEq n] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
private theorem projectionVelocity_relativeBounds {velSpace : Submodule ℝ (StokesVelocity Ω)}
    (E : NavierStokesL4Embedding Ω) (φ : Basis n ℝ velSpace)
    (z w : U) {ν α δ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hphys : ∀ u : velSpace, α * ‖(u : U)‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hWind : ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ)
    (hA : (mixedStokesStiffness Ω φ).PosDef) :
    let A := mixedStokesStiffness Ω φ
    let F := ν • A + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)
    (∀ u, (ν - δ) * energy A u ≤ energy F u) ∧
      ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ (ν + δ) ^ 2 * energy A u * energy A v := by
  intro A F
  let c := navierStokesConvection Ω E
  let D := c z + c.flip w
  have hD : ‖D‖ ≤ α * δ := by
    refine (norm_add_le _ _).trans (?_ : ‖c z‖ + ‖c.flip w‖ ≤ α * δ)
    rw [mul_add] at hWind
    have hw := c.flip.le_opNorm w
    rw [ContinuousLinearMap.opNorm_flip] at hw
    exact (add_le_add (c.le_opNorm z) hw).trans hWind
  have hA0 (x : n → ℝ) : 0 ≤ energy A x := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hgram (a : U →L[ℝ] U →L[ℝ] ℝ) (x y : n → ℝ) :
      y ⬝ᵥ (SesqForm.gramMatrix a (fun i => (φ i : U)) *ᵥ x) =
        a (φ.equivFun.symm x) (φ.equivFun.symm y) := by
    have he (q : n → ℝ) : (φ.equivFun.symm q : U) = ∑ i, q i • (φ i : U) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (φ.equivFun_symm_apply q)
    rw [he x, he y]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real a (fun i => (φ i : U)) x y
  have hAeq (x y : n → ℝ) : y ⬝ᵥ (A *ᵥ x) =
      stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm y) :=
    hgram (stokesVelocityForm Ω) x y
  have hFGram : F = SesqForm.gramMatrix (navierStokesLinearizedVelocityForm Ω E ν z w)
      (fun i => (φ i : U)) := by
    ext i j
    change ν * stokesVelocityForm Ω (φ j) (φ i) + (c z (φ j) (φ i) + c (φ j) w (φ i)) =
      (ν * stokesVelocityForm Ω (φ j) (φ i) + c z (φ j) (φ i)) + c (φ j) w (φ i)
    ring
  have hpert (u v : n → ℝ) :
      |v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u))| ≤
        δ * (Real.sqrt (energy A u) * Real.sqrt (energy A v)) := by
    let x := φ.equivFun.symm u
    let y := φ.equivFun.symm v
    have hprod : α * (‖(x : U)‖ * ‖(y : U)‖) ≤
        Real.sqrt (energy A u) * Real.sqrt (energy A v) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v)]
      calc
        _ = (α * ‖(x : U)‖ ^ 2) * (α * ‖(y : U)‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul ((hphys x).trans_eq (hAeq u u).symm)
          ((hphys y).trans_eq (hAeq v v).symm) (by positivity) (hA0 u)
    have he : v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u)) = D x y := by
      rw [hFGram, hgram, hAeq, navierStokesLinearizedVelocityForm_apply]
      change (ν * stokesVelocityForm Ω x y + c z x y + c x w y) -
        ν * stokesVelocityForm Ω x y = c z x y + c x w y
      ring
    rw [he]
    calc
      _ ≤ ‖D‖ * ‖(x : U)‖ * ‖(y : U)‖ := D.le_opNorm₂ x y
      _ ≤ (α * δ) * (‖(x : U)‖ * ‖(y : U)‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
      _ = δ * (α * (‖(x : U)‖ * ‖(y : U)‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hδ
  constructor
  · intro u
    have h := (abs_le.mp (hpert u u)).1
    rw [← pow_two, Real.sq_sqrt (hA0 u)] at h
    linarith
  · intro u v
    have hCauchy : |v ⬝ᵥ (A *ᵥ u)| ≤ Real.sqrt (energy A u) * Real.sqrt (energy A v) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v), mul_comm]
      simpa only [star_trivial, pow_two] using hA.star_dotProduct_mulVec_mul_le v u
    have h : |v ⬝ᵥ (F *ᵥ u)| ≤ (ν + δ) *
        (Real.sqrt (energy A u) * Real.sqrt (energy A v)) := by
      let x := v ⬝ᵥ (F *ᵥ u)
      let y := v ⬝ᵥ (A *ᵥ u)
      calc
        |x| = |ν * y + (x - ν * y)| := by rw [add_comm, sub_add_cancel]
        _ ≤ ν * |y| + |x - ν * y| := by
          simpa only [abs_mul, abs_of_pos hν] using abs_add_le (ν * y) (x - ν * y)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hCauchy hν.le) (hpert u v)
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v)] at hs
    simpa only [mul_assoc] using hs

/-- A sufficiently small physical Sobolev wind makes the gauged fitted
linearization invertible, with a threshold proportional to the viscosity.
The domain coercivity constant is independent of the cell sizes and basis. -/
theorem stokesFittedQ1Q1Linearization_isUnit_of_smallWind [DecidableEq m]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    (hΩ : IsConnected (Ω : Set V))
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R))
    (E : NavierStokesL4Embedding Ω)
    (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))
    (ψ : Basis m ℝ (stokesRectangleQ1MeanZero M)) :
    ∃ α > 0, ∀ (z w : U) {ν δ : ℝ}, 0 ≤ δ → δ < ν →
      ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ →
      IsUnit (stokesFittedQ1Q1Linearization M R hI E φ ψ z w ν) := by
  let X := stokesRectangleQ1VelocityTestSpace M R hI
  have hb := M.triangulation.isBounded
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hbound⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  have hzero (u : X) :=
    stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover u.property
  have hphys (u : X) := hbound u (hzero u)
  let K := stokesFittedQ1Q1Matrices M φ ψ
  have hA : K.velocity.PosDef := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hb φ ψ
    K.stabilization hzero
  refine ⟨α, hα, fun z w ν δ hδ hδν hwind => ?_⟩
  have hν := hδ.trans_lt hδν
  have hFlo := (projectionVelocity_relativeBounds E φ z w hν hα hδ hphys hwind hA).1
  apply stokesFittedQ1Q1Linearization_isUnit M R hI E φ hΩ ψ z w hν
  intro u hu
  have he : 0 < energy K.velocity u := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
  exact (mul_pos (sub_pos.mpr hδν) he).trans_le (hFlo u)

set_option maxHeartbeats 4700000 in
-- The Stokes mass comparison and the velocity perturbation use the same physical bases.
/-- For the fitted enclosed $Q_1$–$Q_1$ family in (8.50), a viscosity-relative
bound on the two physical $H^1$ winds gives a nonsingular gauged linearization
and pressure Schur bounds independent of mesh level and basis. The uniform
Stokes lower constant uses the common-size and aspect assumptions of the
physical projection stability estimate. Setting the second wind to zero
gives the Oseen case. -/
theorem stokesFittedQ1Q1_linearization_schurBounds
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (ι k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) (hs : ∀ k i, ((M k).cells i).size = (M k).meshSize)
    (E : NavierStokesL4Embedding Ω) :
    ∃ α > 0, ∃ γ > 0, ∀ k {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p],
      let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
      ∀ (φ : Basis v ℝ (stokesRectangleQ1VelocityTestSpace (M k) (R k) hI))
        (ψ : Basis p ℝ (stokesRectangleQ1MeanZero (M k)))
        (z w : U) {ν δ : ℝ}, 0 ≤ δ → δ < ν →
        ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ →
        let K := stokesFittedQ1Q1Matrices (M k) φ ψ
        let F := ν • K.velocity + (vectorConvectionMatrix Ω E φ z +
          newtonDerivativeMatrix Ω E φ w)
        let S := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
        IsUnit (stokesFittedQ1Q1Linearization (M k) (R k) hI E φ ψ z w ν) ∧
          ∀ q,
            (((ν - δ) / (ν + δ) ^ 2) * γ) * energy K.pressureMass q ≤ energy S q ∧
            energy S q ≤ (2 / (ν - δ)) * energy K.pressureMass q := by
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨γ, hγ, hStokes⟩ := stokesFittedQ1Q1_stokesSchurBounds hLipschitz hb hc hreg
    M R hρ ha hh hs
  refine ⟨α, hα, γ, hγ, ?_⟩
  intro k v p _ _ _ _ hI φ ψ z w ν δ hδ hδν hwind K F S
  have hν := hδ.trans_lt hδν
  have hcover : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hphys (u : stokesRectangleQ1VelocityTestSpace (M k) (R k) hI) :=
    hcoer u (stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
      (M k) (R k) hI hcover u.property)
  obtain ⟨hA, hQ, hC, hbnd⟩ := hStokes k φ ψ
  obtain ⟨hFlo, hFhi⟩ := projectionVelocity_relativeBounds E φ z w hν hα hδ hphys hwind hA
  have hS0 (q : p → ℝ) (hq : q ≠ 0) :
      0 < energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q := by
    have hp : 0 < energy K.pressureMass q := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos hγ hp).trans_le (hbnd q).1
  obtain ⟨hunit, hcomp⟩ := accretiveStabilizedSchur_comparison hA K.divergence hC
    (sub_pos.mpr hδν) (add_pos_of_pos_of_nonneg hν hδ) (inv_pos.mpr hν)
    hFlo hFhi hS0
  have hmin : min ((ν - δ) / (ν + δ) ^ 2) ν⁻¹ = (ν - δ) / (ν + δ) ^ 2 := by
    apply min_eq_left
    rw [← one_div ν]
    apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hν hδ)) hν).2
    rw [one_mul]
    calc
      (ν - δ) * ν ≤ ν ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hδ) hν.le
      _ ≤ (ν + δ) ^ 2 := (sq_le_sq₀ hν.le (by positivity)).mpr (le_add_of_nonneg_right hδ)
  have hmax : max (ν - δ)⁻¹ ν⁻¹ = (ν - δ)⁻¹ :=
    max_eq_left ((inv_le_inv₀ hν (sub_pos.mpr hδν)).2 (sub_le_self _ hδ))
  refine ⟨hunit, fun q => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    have hm : 0 ≤ (ν - δ) / (ν + δ) ^ 2 :=
      div_nonneg (sub_nonneg.mpr hδν.le) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hbnd q).1 hm).trans (hmin ▸ (hcomp q).1)
  · rw [div_eq_inv_mul, mul_assoc]
    exact (hmax ▸ (hcomp q).2).trans
      (mul_le_mul_of_nonneg_left (hbnd q).2 (inv_nonneg.mpr (sub_pos.mpr hδν).le))

end
end ElmanSilvesterWathen.Chapter08
