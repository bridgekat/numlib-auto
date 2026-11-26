/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarNodalDiscrepancy

/-!
# Uniform affine averaging bounds on a physical tetrahedral mesh

The actual cell-mean interpolant is estimated in cell volume and weak
gradient norms. The physical trace inequality supplies its facet residual;
bounded vertex-star overlap and homogeneous coercivity give the global
operator estimate.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "K(" i ")" => M.partition.cell i
local notation "Vμ(" i ")" => volume.restrict (K(i) : Set V)
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "β(" i ", " r ")" => stokesTetrahedronPhysicalBarycentric M i r
local notation "Dβ(" i ", " r ")" => stokesTetrahedronPhysicalBarycentricDerivative M i r
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "w(" i ", " k ", " u ")" => stokesTetrahedronRestrictVelocityComponentL M i k u
local notation "m(" i ", " k ", " u ")" => stokesTetrahedronCellMeanL M i (w(i, k, u))
local notation "massL(" A ")" =>
  SobolevMultiIndex.fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 3) ℝ)) 1 2 A volume
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private theorem norm_sq_Lp_eq_integral {μ : Measure V} (z : Lp ℝ 2 μ) :
    ‖z‖ ^ 2 = ∫ x, z x ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    Lp.norm_rpow_eq_integral (p := (2 : ℝ≥0∞)) (by norm_num) p₂ z

private theorem grad_sq_eq_sum {A : Opens V} (u : H A) :
    gradNorm u ^ 2 = ∑ k : Fin 3, ‖weakDeriv u (MultiIndexLE.single k)‖ ^ 2 := by
  rw [Elliptic.gradNorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem grad_sq_sub_le {A : Opens V} (u v : H A) :
    gradNorm (u - v) ^ 2 ≤ 2 * (gradNorm u ^ 2 + gradNorm v ^ 2) := by
  simp only [grad_sq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  apply Finset.sum_le_sum
  intro k _
  let x := weakDeriv u (MultiIndexLE.single k)
  let y := weakDeriv v (MultiIndexLE.single k)
  change ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

/-- The weak gradient energy of a smooth cell representative is bounded
by its squared derivative bound times three times the physical cell volume. -/
theorem stokesTetrahedronCell_gradNorm_sq_le_of_fderiv_bound (i : I) (u : H (K(i))) {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) (hrep : fn u =ᵐ[Vμ(i)] f) {B : ℝ}
    (hbound : ∀ x ∈ (K(i) : Set V), ‖fderiv ℝ f x‖ ≤ B) :
    gradNorm u ^ 2 ≤ 3 * (volume.real (K(i) : Set V) * B ^ 2) := by
  let : IsFiniteMeasure (Vμ(i)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.cell_le i)).measure_lt_top.ne)
  rw [grad_sq_eq_sum]
  have he (k : Fin 3) : ‖weakDeriv u (MultiIndexLE.single k)‖ ^ 2 ≤
      volume.real (K(i) : Set V) * B ^ 2 := by
    let z := weakDeriv u (MultiIndexLE.single k)
    have hrep' := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv u hf hrep k
    have hpt : ∀ᵐ x ∂Vμ(i), z x ^ 2 ≤ B ^ 2 := by
      filter_upwards [hrep', ae_restrict_mem (K(i)).isOpen.measurableSet] with x hx hxK
      change z x = _ at hx
      rw [hx, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ f x).le_opNorm _).trans
        (by simpa using hbound x hxK)
    have hz : Integrable (fun x => z x ^ 2) (Vμ(i)) :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
    change ‖z‖ ^ 2 ≤ _
    rw [norm_sq_Lp_eq_integral]
    calc
      _ ≤ ∫ _x : V, B ^ 2 ∂Vμ(i) := integral_mono_ae hz (integrable_const _) hpt
      _ = _ := by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← Measure.real]
  calc
    _ ≤ ∑ _k : Fin 3, volume.real (K(i) : Set V) * B ^ 2 :=
      Finset.sum_le_sum fun k _ => he k
    _ = _ := by simp [nsmul_eq_mul]

section

variable [Finite I]

local notation "J" => stokesTetrahedronP1VelocityAveragingL M

private theorem averaging_rep (u : U₀) (k : Fin 3) (i : I) :
    fn (w(i, k, J u)) =ᵐ[Vμ(i)] fun x =>
      ∑ r : Fin 4, β(i, r) x * stokesTetrahedronP1AveragingData M u k (v(i, r)) := by
  let coeff := fun x : M.freeNodes (p1Node (d := 3)) =>
    stokesTetrahedronVertexMeanL M x (u.val k)
  let data := PoissonTetrahedralMesh.tetraNodalDataL (M.freeNodes (p1Node (d := 3))) coeff
  have he : (J u).val k = (M.p1FreeExpansion coeff).val := by
    change (stokesTetrahedronP1AveragingL M (u.val k)).val = _
    rw [stokesTetrahedronP1AveragingL_apply]
  have hrep := M.p1FreeExpansion_ae_eq coeff
  have hr : fn (w(i, k, J u)) =ᵐ[Vμ(i)] fn ((J u).val k) :=
    SobolevMultiIndex.fn_restrictL (M.cell_le i) ((J u).val k)
  filter_upwards [hr, ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) hrep,
    ae_restrict_mem (K(i)).isOpen.measurableSet] with x hx hrep' hxK
  rw [hx, he, hrep', M.p1Interpolate_eqOn data i (subset_closure hxK)]
  change (∑ r : Fin 4, β(i, r) x • data (v(i, r))) = _
  simp only [smul_eq_mul, data, coeff, stokesTetrahedronP1AveragingData]

set_option maxHeartbeats 2600000 in
-- The residual uses one common set of nodal discrepancies in its volume and derivative estimates.
private theorem component_local_bounds [Fintype I] (u : U₀) (k : Fin 3) (i : I)
    {C D P σ : ℝ} (hC : 0 < C) (hD : 0 < D) (hP : 0 < P)
    (hshape : h(i) * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (hv : volume.real (K(i) : Set V) ≤ D * h(i) ^ 3)
    (hnodal : ∀ r : Fin 4, h(i) *
      (stokesTetrahedronP1AveragingData M u k (v(i, r)) - m(i, k, u)) ^ 2 ≤
        C * stokesTetrahedronVertexPatchEnergy M u i)
    (hpoincare : (∫ x in (K(i) : Set V), (fn (w(i, k, u)) x - m(i, k, u)) ^ 2) ≤
      P * h(i) ^ 2 * gradNorm (w(i, k, u)) ^ 2) :
    ‖massL(K(i)) (w(i, k, u - J u))‖ ^ 2 ≤
      2 * (P + D * C) * h(i) ^ 2 * stokesTetrahedronVertexPatchEnergy M u i ∧
    gradNorm (w(i, k, J u)) ^ 2 ≤
      432 * D * C * σ ^ 2 * stokesTetrahedronVertexPatchEnergy M u i := by
  classical
  let η := stokesTetrahedronVertexPatchEnergy M u i
  let c := m(i, k, u)
  let a (r : Fin 4) := stokesTetrahedronP1AveragingData M u k (v(i, r)) - c
  let g := fun x : V => ∑ r : Fin 4, a r * β(i, r) x
  let p := fun x : V => c + g x
  let b := ‖(M.linear i).symm.toContinuousLinearMap‖
  let B := Real.sqrt (C * η / h(i))
  have he := stokesTetrahedron_cellComponent_energy_le_vertexPatch M u k i
  have hη : 0 ≤ η := (sq_nonneg _).trans he
  have hh := stokesTetrahedronChartScale_pos M i
  have harg : 0 ≤ C * η / h(i) := by positivity
  have hB (r : Fin 4) : |a r| ≤ B := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs, Real.sq_sqrt harg]
    exact (le_div_iff₀ hh).2 (by simpa only [mul_comm] using hnodal r)
  have hsum (x : V) : ∑ r : Fin 4, β(i, r) x = 1 := sum_bary _
  have hbound (x : V) (hx : x ∈ (K(i) : Set V)) : |g x| ≤ B := by
    have hnonneg := (stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).1 (subset_closure hx)
    calc
      _ ≤ ∑ r : Fin 4, |a r * β(i, r) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 4, B * β(i, r) x := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul, abs_of_nonneg (hnonneg r)]
        exact mul_le_mul_of_nonneg_right (hB r) (hnonneg r)
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  have hrep : fn (w(i, k, J u)) =ᵐ[Vμ(i)] p := by
    refine (averaging_rep M u k i).mono fun x hx => hx.trans ?_
    calc
      _ = ∑ r : Fin 4, (a r * β(i, r) x + c * β(i, r) x) := by
        exact Finset.sum_congr rfl fun r _ => by dsimp only [a]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]; exact add_comm _ _
  let Dp := ∑ r : Fin 4, a r • Dβ(i, r)
  have hder (x : V) : HasFDerivAt p Dp x :=
    (HasFDerivAt.fun_sum fun r _ =>
      (stokesTetrahedronBarycentric_hasFDerivAt M i r x).const_mul (a r)).const_add c
  have hp : ContDiff ℝ 1 p := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    have he : fderiv ℝ p = fun _ => Dp := funext fun x => (hder x).fderiv
    rw [he]
    exact continuous_const
  have hDnorm : ‖Dp‖ ≤ 12 * b * B := by
    calc
      _ ≤ ∑ r : Fin 4, ‖a r • Dβ(i, r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin 4, B * (3 * b) := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hB r) (stokesTetrahedronBarycentricDerivative_norm_le M i r)
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp [nsmul_eq_mul]; ring
  let : IsFiniteMeasure (Vμ(i)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.cell_le i)).measure_lt_top.ne)
  have hgcont : Continuous g := by
    apply continuous_finsetSum
    intro r _
    exact continuous_const.mul (continuous_iff_continuousAt.2 fun x =>
      (stokesTetrahedronBarycentric_hasFDerivAt M i r x).continuousAt)
  have hg : Integrable (fun x => g x ^ 2) (Vμ(i)) :=
    ((hgcont.pow 2).continuousOn.integrableOn_compact
      (M.bounded.subset (M.cell_le i)).isCompact_closure).mono_set subset_closure
  have hpart : (∫ x in (K(i) : Set V), g x ^ 2) ≤ volume.real (K(i) : Set V) * B ^ 2 := by
    calc
      _ ≤ ∫ _x : V in (K(i) : Set V), B ^ 2 := by
        apply setIntegral_mono_on hg (integrable_const _) (K(i)).isOpen.measurableSet
        intro x hx
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound x hx) 2
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  constructor
  · have hsub : fn (w(i, k, u - J u)) =ᵐ[Vμ(i)] fun x =>
        (fn (w(i, k, u)) x - c) - g x := by
      rw [map_sub]
      filter_upwards [fn_sub (w(i, k, u)) (w(i, k, J u)), hrep] with x hx hx'
      change _ = fn (w(i, k, u)) x - fn (w(i, k, J u)) x at hx
      rw [hx, hx']
      dsimp only [p]
      ring
    have hmass := SobolevEuclidean.integral_abs_rpow_eq_norm_fnL p₂ _ hsub
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at hmass
    rw [← hmass]
    let f := fun x : V => fn (w(i, k, u)) x - c
    have hf : Integrable (fun x => f x ^ 2) (Vμ(i)) := by
      have hmem : MemLp (fn (w(i, k, u))) 2 (Vμ(i)) := Lp.memLp _
      exact (memLp_two_iff_integrable_sq (hmem.sub (memLp_const c)).aestronglyMeasurable).1
        (hmem.sub (memLp_const c))
    -- The integrability of the squared difference also follows from its Sobolev representative.
    have hleft : Integrable (fun x => (f x - g x) ^ 2) (Vμ(i)) :=
      (memLp_two_iff_integrable_sq
        (((Lp.memLp (weakDeriv (w(i, k, u - J u)) 0)).ae_eq hsub).aestronglyMeasurable)).1
        ((Lp.memLp (weakDeriv (w(i, k, u - J u)) 0)).ae_eq hsub)
    have hm : (∫ x, (f x - g x) ^ 2 ∂Vμ(i)) ≤
        2 * ((∫ x, f x ^ 2 ∂Vμ(i)) + ∫ x, g x ^ 2 ∂Vμ(i)) := by
      have ho := integral_mono_ae hleft ((hf.add hg).const_mul 2)
        (Eventually.of_forall fun x => show (f x - g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) by
          nlinarith only [sq_nonneg (f x + g x)])
      simp only [integral_const_mul, Pi.add_apply] at ho
      rwa [integral_add hf hg] at ho
    refine hm.trans ?_
    have hfbound : (∫ x, f x ^ 2 ∂Vμ(i)) ≤ P * h(i) ^ 2 * η :=
      hpoincare.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hgbound : volume.real (K(i) : Set V) * B ^ 2 ≤ D * C * h(i) ^ 2 * η := by
      rw [Real.sq_sqrt harg]
      exact (mul_le_mul_of_nonneg_right hv harg).trans_eq (by field_simp [hh.ne'])
    refine (mul_le_mul_of_nonneg_left (add_le_add hfbound (hpart.trans hgbound))
      (show 0 ≤ (2 : ℝ) by norm_num)).trans_eq ?_
    ring
  · have hd := stokesTetrahedronCell_gradNorm_sq_le_of_fderiv_bound M i _ hp hrep
      (fun x _ => (hder x).fderiv.symm ▸ hDnorm)
    refine hd.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt harg]
    have hz : 0 ≤ 12 ^ (2 : ℕ) * b ^ 2 * (C * η / h(i)) := by positivity
    calc
      _ ≤ 3 * ((D * h(i) ^ 3) * (12 ^ (2 : ℕ) * b ^ 2 * (C * η / h(i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hz) (by norm_num)
      _ = 432 * D * C * (h(i) * b) ^ 2 * η := by field_simp [hh.ne']; ring
      _ ≤ _ := by
        have hs := pow_le_pow_left₀ (show 0 ≤ h(i) * b by positivity) hshape 2
        gcongr

set_option maxHeartbeats 1600000 in
-- The same local scalar estimates are summed in the three velocity components.
/-- On a shape-regular finite tetrahedral mesh of a Lipschitz domain the
actual affine averaging map has local volume and weak-gradient estimates. -/
theorem exists_stokesTetrahedronP1Averaging_local_bounds
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ Cₘ Cg : ℝ, 0 < Cₘ ∧ 0 < Cg ∧ ∀ {O : Opens V} {I' : Type*} [Fintype I']
      (N : PoissonTetrahedralMesh O I'),
      IsLipschitzDomain (d := 2) (O : Set V) →
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ (u : stokesZeroBoundaryVelocity O) i,
      let z := stokesTetrahedronP1VelocityAveragingL N u
      let e := stokesTetrahedronVertexPatchEnergy N u i
      stokesTetrahedronCellVelocityL2Sq N i (u - z) ≤
        Cₘ * stokesTetrahedronChartScale N i ^ 2 * e ∧
      stokesTetrahedronCellVelocityGradientSq N i (u - z) ≤ Cg * e ∧
      stokesTetrahedronCellVelocityGradientSq N i z ≤ Cg * e := by
  obtain ⟨C, hC, hn⟩ := exists_stokesTetrahedronP1Averaging_nodal_discrepancy hσ
  obtain ⟨D, hD, hv⟩ := exists_stokesTetrahedron_volume_area_bounds
  obtain ⟨P, hP, hp⟩ := exists_stokesTetrahedron_centeredCellMass
  let B := 432 * D * C * σ ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨6 * (P + D * C), 6 * (1 + B), by positivity, by positivity, ?_⟩
  intro O I' _ N hdom hshape u i
  dsimp only
  let z := stokesTetrahedronP1VelocityAveragingL N u
  let η := stokesTetrahedronVertexPatchEnergy N u i
  let a := stokesTetrahedronChartScale N i
  have hs := stokesTetrahedronConnectedVertexStars_of_isLipschitzDomain N hdom
  have hreg := hdom.interior_closure_eq
  have hvol := (hv N i 0 hσ (hshape i)).1
  have hc (k : Fin 3) := component_local_bounds N u k i hC hD hP (hshape i) hvol
    (hn N hshape hs hreg u k i) (hp N i (stokesTetrahedronRestrictVelocityComponentL N i k u))
  have hcomponent (k : Fin 3) := stokesTetrahedron_cellComponent_energy_le_vertexPatch N u k i
  have hη : 0 ≤ η := (sq_nonneg _).trans (hcomponent 0)
  refine ⟨?_, ?_, ?_⟩
  · unfold stokesTetrahedronCellVelocityL2Sq
    calc
      _ ≤ ∑ _k : Fin 3, 2 * (P + D * C) * a ^ 2 * η := Finset.sum_le_sum fun k _ => (hc k).1
      _ = _ := by simp [nsmul_eq_mul, a, η]; ring
  · unfold stokesTetrahedronCellVelocityGradientSq
    calc
      _ ≤ ∑ _k : Fin 3, 2 * (η + B * η) := by
        apply Finset.sum_le_sum
        intro k _
        rw [(stokesTetrahedronRestrictVelocityComponentL N i k).map_sub u z]
        exact (grad_sq_sub_le _ _).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hcomponent k) (hc k).2) (by norm_num))
      _ = _ := by simp [nsmul_eq_mul, η]; ring
  · unfold stokesTetrahedronCellVelocityGradientSq
    calc
      _ ≤ ∑ _k : Fin 3, B * η := Finset.sum_le_sum fun k _ => (hc k).2
      _ = 3 * (B * η) := by simp [nsmul_eq_mul]
      _ ≤ _ := by nlinarith only [hη, mul_nonneg hB.le hη]

set_option maxHeartbeats 2000000 in
-- Homogeneous coercivity controls the full norm from the assembled cell energies.
/-- The physical averaging map and scaled trace supply the uniform affine
Fortin-transfer data on a fixed bounded Lipschitz domain. -/
theorem exists_stokesTetrahedron_affineFacetTransfer_of_shape
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ {I' : Type*} [Fintype I']
      (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      Nonempty ((stokesTetrahedronInteriorFacetFamily N).AffineFacetTransfer C₀ C₁) := by
  obtain ⟨Cm, Cg, hCm, hCg, hloc⟩ := exists_stokesTetrahedronP1Averaging_local_bounds hσ
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let B := 4 * (48 * (σ + 1)) ^ (3 : ℕ)
  let A := ‖stokesVelocityForm Ω‖
  let C := 15 * σ * (Cm + Cg)
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 ≤ A := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hαB : 0 ≤ Cg * B * A / α := by positivity
  refine ⟨Real.sqrt (Cg * B * A / α), C * B * A, Real.sqrt_nonneg _, by positivity, ?_⟩
  intro I' _ N hshape
  let G := stokesTetrahedronInteriorFacetFamily N
  let Vh := stokesTetrahedronP1VelocityAveragingL N
  have huA (u : U₀) : stokesVelocityForm Ω u.val u.val ≤ A * ‖u‖ ^ 2 := by
    calc
      _ ≤ A * ‖u‖ * ‖u‖ :=
        (le_abs_self _).trans ((stokesVelocityForm Ω).le_opNorm₂ u.val u.val)
      _ = _ := by ring
  have hsum (u : U₀) : (∑ i, stokesTetrahedronVertexPatchEnergy N u i) ≤ B * (A * ‖u‖ ^ 2) :=
    (stokesTetrahedronVertexPatchEnergy_sum_le_of_shape N u hσ hshape).trans
      (mul_le_mul_of_nonneg_left (huA u) hB.le)
  refine ⟨{ interpolate := Vh
            nodal := stokesTetrahedronP1VelocityAveragingL_nodal N
            norm_le := ?_
            facetTrace := G.physicalInteriorTrace
            cellBalance := stokesTetrahedronCellFluxBalance_physical
            residual := ?_ }⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    change ‖Vh u‖ ≤ Real.sqrt (Cg * B * A / α) * ‖u‖
    have huv : stokesVelocityForm Ω (Vh u).val (Vh u).val ≤
        Cg * (B * (A * ‖u‖ ^ 2)) := by
      rw [← stokesTetrahedronCellVelocityGradientSq_sum N (Vh u)]
      refine (Finset.sum_le_sum fun i _ => (hloc N hΩ hshape u i).2.2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum u) hCg.le
    have hco := (hcoer (Vh u).val (Vh u).property).trans huv
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    calc
      ‖Vh u‖ ^ 2 ≤ (Cg * (B * (A * ‖u‖ ^ 2))) / α := (le_div_iff₀' hα).2 hco
      _ = (Real.sqrt (Cg * B * A / α) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hαB]
        ring
  · intro u
    let e (i : I') := stokesTetrahedronVertexPatchEnergy N u i
    refine ⟨fun i => C * e i, fun i => ?_, ?_, ?_⟩
    · have hi : 0 ≤ e i := (sq_nonneg _).trans
        (stokesTetrahedron_cellComponent_energy_le_vertexPatch N u 0 i)
      exact mul_nonneg hC.le hi
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hsum u) hC.le).trans_eq (by ring)
    · intro i f hf
      let a := stokesTetrahedronChartScale N i
      have hp := stokesTetrahedronChartScale_pos N i
      have hi := (G.mem_incident_iff i f).1 hf
      have hl := hloc N hΩ hshape u i
      have hm : stokesTetrahedronCellVelocityL2Sq N i (u - Vh u) / a ≤ Cm * a * e i := by
        apply (div_le_iff₀ hp).2
        exact hl.1.trans_eq (by ring)
      calc
        _ ≤ 15 * σ * (stokesTetrahedronCellVelocityL2Sq N i (u - Vh u) / a +
            a * stokesTetrahedronCellVelocityGradientSq N i (u - Vh u)) :=
          G.physicalInteriorTrace_norm_sq_le_of_shape f i hi (u - Vh u) (hshape i)
        _ ≤ 15 * σ * (Cm * a * e i + a * (Cg * e i)) :=
          mul_le_mul_of_nonneg_left (add_le_add hm (mul_le_mul_of_nonneg_left hl.2.1 hp.le))
            (by positivity)
        _ = _ := by dsimp [C]; ring

end

local notation "cell(" i ")" => (M.partition.cell i : Set V)
local notation "G" => stokesTetrahedronInteriorFacetGraph M

private theorem reachable_of_common_closure
    (hstars : StokesTetrahedronConnectedVertexStars M) {i j : I}
    {x : V} (hxi : x ∈ closure cell(i)) (hxj : x ∈ closure cell(j)) : (G).Reachable i j := by
  classical
  obtain ⟨s, t, hfaces, hvertices⟩ := M.shared_faces i j
  have hface := hfaces ▸ (show x ∈ closure cell(i) ∩ closure cell(j) from ⟨hxi, hxj⟩)
  let q : Fin 3 → ℝ := fun k => (M.linear i).symm (x - M.origin i) k
  change q ∈ referenceFace s at hface
  have hs : s.Nonempty := by
    by_contra hn
    have hzero (r : Fin 4) : MvPolynomial.eval q (bary r) = 0 :=
      hface.2 r (fun hr => hn ⟨r, hr⟩)
    have hsum := sum_bary q
    simp only [hzero, Finset.sum_const_zero, zero_ne_one] at hsum
  obtain ⟨r, hr⟩ := hs
  have hvertex : v(i, r) ∈ (fun k => v(j, k)) '' (t : Set (Fin 4)) := by
    rw [← hvertices]
    exact mem_image_of_mem _ hr
  obtain ⟨t, _, ht⟩ := hvertex
  let a : StokesTetrahedronVertexStar M (v(i, r)) := ⟨i, r, rfl⟩
  let b : StokesTetrahedronVertexStar M (v(i, r)) := ⟨j, t, ht⟩
  let f : stokesTetrahedronVertexStarGraph M (v(i, r)) →g G :=
    ⟨Subtype.val, fun h => h⟩
  exact (hstars _ a b).map f

/-- Connectedness of the physical domain gives connectedness of the whole-facet
mesh graph when the physical vertex stars are connected. -/
theorem stokesTetrahedronInteriorFacetGraph_connected [Finite I]
    (hc : IsConnected (Ω : Set V)) (hs : StokesTetrahedronConnectedVertexStars M) :
    (G).Connected := by
  have hnonempty : Nonempty I := by
    obtain ⟨x, hx⟩ := hc.nonempty
    have hx' := subset_closure hx
    rw [M.partition.closure_eq] at hx'
    obtain ⟨i, _⟩ := mem_iUnion.1 hx'
    exact ⟨i⟩
  let _ := hnonempty
  constructor
  intro i j
  by_contra hn
  let A := ⋃ k : {k // (G).Reachable i k}, closure cell(k.val)
  let B := ⋃ k : {k // ¬(G).Reachable i k}, closure cell(k.val)
  have hcover : (Ω : Set V) ⊆ A ∪ B := by
    intro x hx
    have hx' := subset_closure hx
    rw [M.partition.closure_eq] at hx'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    by_cases h : (G).Reachable i k
    · exact Or.inl (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
  have hsep : (Ω : Set V) ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨_, ha, hb⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 ha
    obtain ⟨b, hb⟩ := mem_iUnion.1 hb
    exact b.property (a.property.trans (reachable_of_common_closure M hs ha hb))
  have hA : IsClosed A := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hcell (i : I) : cell(i).Nonempty := by
    by_contra hn
    have hvol := stokesTetrahedronCell_volume_real M i
    rw [not_nonempty_iff_eq_empty.1 hn] at hvol
    have hpos := div_pos (abs_pos.mpr
      (LinearEquiv.isUnit_det' (M.linear i).toLinearEquiv).ne_zero) (by norm_num : 0 < (6 : ℝ))
    exact hpos.ne' (hvol.symm.trans (by simp [Measure.real]))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected
    A B hA hB hcover hsep with h | h
  · obtain ⟨x, hx⟩ := hcell j
    exact eq_empty_iff_forall_notMem.1 hsep x
      ⟨M.cell_le j hx, h (M.cell_le j hx), mem_iUnion.2 ⟨⟨j, hn⟩, subset_closure hx⟩⟩
  · obtain ⟨x, hx⟩ := hcell i
    exact eq_empty_iff_forall_notMem.1 hsep x
      ⟨M.cell_le i hx, mem_iUnion.2 ⟨⟨i, SimpleGraph.Reachable.refl i⟩, subset_closure hx⟩,
        h (M.cell_le i hx)⟩

/-- The physical enriched pair has a positive mesh-uniform inf–sup constant
on a fixed bounded connected Lipschitz domain under the affine chart bound. -/
theorem stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_shape
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {I' : Type*} [Finite I'] (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ p : stokesTetrahedronPMinusOneMeanZero N,
        β * ‖p‖ ≤
          ‖(stokesPressureForm Ω p.val).comp (stokesTetrahedronP2StarVelocity N).subtypeL‖ := by
  obtain ⟨C₀, C₁, h₀, h₁, htransfer⟩ :=
    exists_stokesTetrahedron_affineFacetTransfer_of_shape hΩ hb hσ
  have ht := stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_affineFacetTransfer
    hΩ hb hc hσ h₀ h₁ (fun {J'} [Finite J'] N _ hs => by
      let _ := Fintype.ofFinite J'
      exact ⟨StokesTetrahedronInteriorFacetSet N, inferInstance,
        stokesTetrahedronInteriorFacetFamily N, htransfer N hs⟩)
  obtain ⟨β, hβ, hinf⟩ := ht
  exact ⟨β, hβ, fun N hs =>
    hinf N (stokesTetrahedronInteriorFacetGraph_connected N hc
      (stokesTetrahedronConnectedVertexStars_of_isLipschitzDomain N hΩ)) hs⟩

end
end ElmanSilvesterWathen.Chapter03
