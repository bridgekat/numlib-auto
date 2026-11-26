/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarKernel

/-!
# Shape-uniform energy and divergence correction by tetrahedral face bubbles

For the tetrahedral enrichment in §3.3.4 of [elman2014finite], the
centroid-normalized cubic on a whole interior facet transfers actual weak
divergence between its two incident cells. One occurrence per local facet slot
gives an overlap bound of four. Dividing the prescribed integrated normal flux
by the physical cubic moment yields a shape-uniform energy bound under local
facet residual estimates. A smooth cell representative gives a direct
Gauss–Green formula for that cell's actual weak divergence.

## Main definitions

* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily` assigns an
  indexed physical facet to each incident tetrahedron and local slot.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorTrace` uses the
  physical facet measure and requires agreement with smooth restrictions.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.AffineFacetTransfer`
  gives the conforming nodal affine interpolant and the local estimates for its residual.

## Main results

* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.fluxCorrection_energy_le`
  gives the shape-uniform Dirichlet energy bound for the assembled corrections.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.cellFluxBalance_of_smooth`
  extends the signed physical cell Gauss–Green rows by Sobolev density.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.affineFortinTransfer_cell_moment`
  and
  `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.affineFortinTransfer_opNorm_le`
  give the exact moments and the uniform full Sobolev norm bound.
* Composing the transfer with the continuous right inverse on a bounded connected
  Lipschitz domain gives the conditional uniform inf–sup result.

## Not formalized

* §3.3.4. The uniform bound still requires a boundary-preserving conforming
  affine quasi-interpolation construction with the stated local facet residual
  estimates, together with bounded traces on the physical facet measures and
  assembly of the signed mesh rows from the separate cell formulas.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

noncomputable section

universe u w

local notation "V" => FlowSpace 3
local notation "H" Ω => SobolevEuclidean 3 1 2 Ω

variable {Ω : Opens V} {I E : Type*} {M : PoissonTetrahedralMesh Ω I}

local notation "K" i => (M.partition.cell i : Set V)

/-- The length scale used in the shape estimates is the norm of the forward affine chart. -/
def stokesTetrahedronChartScale (M : PoissonTetrahedralMesh Ω I) (i : I) : ℝ :=
  ‖(M.linear i).toContinuousLinearMap‖

private theorem chartScale_pos (i : I) : 0 < stokesTetrahedronChartScale M i := by
  apply norm_pos_iff.2
  intro he
  have hz : M.linear i (single 0 1 : V) = M.linear i 0 := by
    change (M.linear i).toContinuousLinearMap (single 0 1) =
      (M.linear i).toContinuousLinearMap 0
    simp only [he, zero_apply]
  have hf := congrArg (‖·‖) ((M.linear i).injective hz)
  simp at hf

namespace StokesTetrahedronInteriorFace

/-- Incidence means that the tetrahedron is one of the two cells of the facet. -/
def Incident (F : StokesTetrahedronInteriorFace M) (i : I) : Prop :=
  i = F.left ∨ i = F.right

/-- The local facet slot is given by its opposite vertex. -/
def cellFacet (F : StokesTetrahedronInteriorFace M) (i : I) : Fin 4 := by
  classical
  exact if i = F.left then F.leftOpposite else F.rightOpposite

/-- Physical area, read from the left cell. -/
def area (F : StokesTetrahedronInteriorFace M) : ℝ :=
  stokesTetrahedronFaceArea M F.left F.leftOpposite

/-- Every certified tetrahedral facet has strictly positive physical area. -/
theorem area_pos (F : StokesTetrahedronInteriorFace M) : 0 < F.area :=
  stokesTetrahedronFaceArea_pos M _ _

/-- The sign of the outward cell flux for the left-to-right orientation. -/
def incidenceSign (F : StokesTetrahedronInteriorFace M) (i : I) : ℝ := by
  classical
  exact if i = F.left then 1 else if i = F.right then -1 else 0

/-- A requested signed integrated flux determines the amplitude of the cubic. -/
def fluxAmplitude (F : StokesTetrahedronInteriorFace M) (t : ℝ) : V :=
  (t / ((9 / 20) * F.area)) • stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite

/-- The squared amplitude divides the squared requested flux by the square of the
normalized cubic face integral. -/
theorem norm_fluxAmplitude_sq (F : StokesTetrahedronInteriorFace M) (t : ℝ) :
    ‖F.fluxAmplitude t‖ ^ 2 = t ^ 2 / ((9 / 20) * F.area) ^ 2 := by
  rw [fluxAmplitude, norm_smul, (stokesTetrahedronFaceOutwardNormal_geometry M _ _).1,
    mul_one, Real.norm_eq_abs, sq_abs, div_pow]

variable [Finite I]

/-- A normalized cubic realizes the requested integrated weak divergence with the
outward sign determined by cell incidence. -/
theorem fluxAmplitude_cell_moment (F : StokesTetrahedronInteriorFace M) (t : ℝ) (i : I) :
    stokesTetrahedronCellDivergenceMoments M (F.velocity (F.fluxAmplitude t)).val i =
      F.incidenceSign i * t := by
  classical
  have hp : (9 / 20 : ℝ) * F.area ≠ 0 := (mul_pos (by norm_num) F.area_pos).ne'
  have hl : (∫ x in K F.left, stokesDivergence Ω (F.velocity (F.fluxAmplitude t)).val x) =
      t := by
    rw [F.velocity_integral_divergence_left_eq_area, fluxAmplitude, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (stokesTetrahedronFaceOutwardNormal_geometry M _ _).1]
    rw [one_pow, mul_one]
    change ((9 / 20) * F.area) * (t / ((9 / 20) * F.area)) = t
    rw [mul_comm, div_mul_cancel₀ _ hp]
  rw [stokesTetrahedronCellDivergenceMoments_apply]
  by_cases hi : i = F.left
  · subst i
    simpa [incidenceSign] using hl
  by_cases hj : i = F.right
  · subst i
    rw [F.velocity_integral_divergence_balance, hl]
    simp [incidenceSign, hi]
  rw [integral_eq_zero_of_ae (F.velocity_divergence_ae_zero _ hi hj)]
  simp [incidenceSign, hi, hj]

end StokesTetrahedronInteriorFace

/-- A family indexes physical whole interior facets once per local facet slot.
The restriction of the slot assignment to incident facets is injective. -/
structure StokesTetrahedronFacetFamily (M : PoissonTetrahedralMesh Ω I) (E : Type*) where
  face : E → StokesTetrahedronInteriorFace M
  slot_injective : ∀ i : I, Set.InjOn (fun e => (face e).cellFacet i)
    {e | (face e).Incident i}

namespace StokesTetrahedronFacetFamily

variable (G : StokesTetrahedronFacetFamily M E) [Fintype E]

/-- The finite subfamily incident to a tetrahedron. -/
def incident (i : I) : Finset E := by
  classical
  exact Finset.univ.filter fun e => (G.face e).Incident i

/-- The finite incident set contains exactly the facets with that incident cell. -/
theorem mem_incident_iff (i : I) (e : E) :
    e ∈ G.incident i ↔ (G.face e).Incident i := by
  classical
  simp [incident]

/-- At most four family facets contribute on any one tetrahedron. -/
theorem incident_card_le (i : I) : (G.incident i).card ≤ 4 := by
  classical
  have h : (G.incident i).card ≤ (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_le_card_of_injOn (fun e => (G.face e).cellFacet i)
      (fun _ _ => Finset.mem_univ _) (fun a ha b hb he =>
        G.slot_injective i ((G.mem_incident_iff i a).1 ha) ((G.mem_incident_iff i b).1 hb) he)
  simpa using h

variable [Fintype I]

local notation "X" => stokesTetrahedronP2StarVelocity M

/-- The sum of physical cubic velocities, with an independent vector on each face. -/
def sumVelocity (a : E → V) : X :=
  ∑ e : E, ⟨((G.face e).velocity (a e)).val, (G.face e).velocity_mem_p2Star (a e)⟩

/-- The physical cubic correction with the prescribed integrated flux per facet. -/
def fluxCorrection (t : E → ℝ) : X :=
  G.sumVelocity (fun e => (G.face e).fluxAmplitude (t e))

/-- The weak divergence moment of the assembled correction is the signed sum of
incident integrated fluxes. -/
theorem fluxCorrection_cell_moment (t : E → ℝ) (i : I) :
    stokesTetrahedronCellDivergenceMoments M (G.fluxCorrection t).val i =
      ∑ e : E, (G.face e).incidenceSign i * t e := by
  simp only [fluxCorrection, sumVelocity, Submodule.coe_sum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => (G.face e).fluxAmplitude_cell_moment (t e) i

private abbrev stokesPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint

private def partialL (k l : Fin 3) : StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)).comp
    (PiLp.proj 2 (fun _ : Fin 3 => H Ω) k)

private theorem partialL_apply (u : StokesVelocity Ω) (k l : Fin 3) :
    partialL k l u = weakDeriv (u k) (MultiIndexLE.single l) := rfl

private theorem sumVelocity_partial_sq_le (a : E → V) (i : I) (k l : Fin 3) :
    ∀ᵐ x ∂volume.restrict (K i),
      (partialL k l (G.sumVelocity a).val x) ^ 2 ≤
        4 * (243 * ‖(M.linear i).symm.toContinuousLinearMap‖) ^ 2 *
          ∑ e ∈ G.incident i, ‖a e‖ ^ 2 := by
  classical
  let S := G.incident i
  let v (e : E) := ((G.face e).velocity (a e)).val
  let d (e : E) := partialL k l (v e)
  let N := 243 * ‖(M.linear i).symm.toContinuousLinearMap‖
  have he : partialL k l (G.sumVelocity a).val = ∑ e, d e := by
    simp only [sumVelocity, Submodule.coe_sum, map_sum, d, v]
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  have hz (e : E) : ∀ᵐ x ∂volume.restrict (K i), e ∉ S → d e x = 0 := by
    by_cases h : e ∈ S
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have hn : ¬(G.face e).Incident i := fun hh => h ((G.mem_incident_iff i e).2 hh)
      have hh := (G.face e).velocity_weakDeriv_ae_zero (a e)
        (fun eq => hn (Or.inl eq)) (fun eq => hn (Or.inr eq)) k l
      exact hh.mono fun x hx _ => hx
  have hb (e : E) : ∀ᵐ x ∂volume.restrict (K i), |d e x| ≤ N * ‖a e‖ :=
    (G.face e).velocity_weakDeriv_abs_le (a e) i k l
  rw [he]
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d),
    ae_all_iff.2 hz, ae_all_iff.2 hb] with x hx hxz hxb
  rw [hx]
  change (∑ e : E, d e x) ^ 2 ≤ 4 * N ^ 2 * ∑ e ∈ S, ‖a e‖ ^ 2
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ eh => hxz e eh)]
  have hc : (S.card : ℝ) ≤ 4 := by exact_mod_cast G.incident_card_le i
  calc
    _ ≤ (S.card : ℝ) * ∑ e ∈ S, (d e x) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 4 * ∑ e ∈ S, (d e x) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 4 * (N ^ 2 * ∑ e ∈ S, ‖a e‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hxb e) 2
    _ = _ := by ring

/-- The energy of a sum of physical cubic corrections is bounded by the sum
over incident cell-facet pairs. The constant accounts for at most four
simultaneously active facets and the nine gradient components. -/
theorem sumVelocity_energy_le (a : E → V) :
    stokesVelocityForm Ω (G.sumVelocity a).val (G.sumVelocity a).val ≤
      (36 * (243 : ℝ) ^ 2) * ∑ i : I,
        volume.real (K i) * ‖(M.linear i).symm.toContinuousLinearMap‖ ^ 2 *
          ∑ e ∈ G.incident i, ‖a e‖ ^ 2 := by
  let u := (G.sumVelocity a).val
  let q (i : I) (k l : Fin 3) := ∫ x in K i, (partialL k l u x) ^ 2
  have he : stokesVelocityForm Ω u u = ∑ i : I, ∑ k : Fin 3, ∑ l : Fin 3, q i k l := by
    rw [stokesVelocityForm_apply]
    simp_rw [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul,
      (stokesPartition (M := M)).integral_mul_eq_sum, ← pow_two]
    change (∑ k : Fin 3, ∑ l : Fin 3, ∑ i : I, q i k l) = _
    calc
      _ = ∑ k : Fin 3, ∑ i : I, ∑ l : Fin 3, q i k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  change stokesVelocityForm Ω u u ≤ _
  rw [he, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let C := 4 * (243 * ‖(M.linear i).symm.toContinuousLinearMap‖) ^ 2 *
    ∑ e ∈ G.incident i, ‖a e‖ ^ 2
  have h (k l : Fin 3) : q i k l ≤ volume.real (K i) * C := by
    let _ : IsFiniteMeasure (volume.restrict (K i)) :=
      isFiniteMeasure_restrict.2 (M.bounded.subset (M.cell_le i)).measure_lt_top.ne
    have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
      Measure.restrict_mono (M.cell_le i) le_rfl
    have hi : Integrable (fun x => (partialL k l u x) ^ 2) (volume.restrict (K i)) := by
      rw [show (fun x => partialL k l u x ^ 2) =
          ((partialL k l u : V → ℝ) * (partialL k l u : V → ℝ)) by
        funext x
        exact pow_two _]
      exact ((Lp.memLp (partialL k l u)).integrable_mul
        (Lp.memLp (partialL k l u))).mono_measure hle
    calc
      _ ≤ ∫ _ in K i, C :=
        integral_mono_ae hi (integrable_const _) (G.sumVelocity_partial_sq_le a i k l)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  calc
    _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, volume.real (K i) * C :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k l
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C]
      push_cast
      ring


omit [Fintype I] in
private theorem volume_le_incident_area_scale [Finite I] (i : I) (e : E) (he : e ∈ G.incident i) :
    volume.real (K i) ≤ (G.face e).area * stokesTetrahedronChartScale M i / 3 := by
  rcases (G.mem_incident_iff i e).1 he with h | h
  · subst i
    exact stokesTetrahedronCell_volume_le_faceArea_mul_chartNorm M _ _
  · subst i
    have ha := (G.face e).area_eq_and_normal_eq_neg.1
    rw [StokesTetrahedronInteriorFace.area, ← ha]
    exact stokesTetrahedronCell_volume_le_faceArea_mul_chartNorm M _ _

/-- A mesh-independent energy factor for flux-normalized corrections under
the stated common bound on the forward/inverse chart norm product. -/
def stokesTetrahedronFluxEnergyFactor (σ : ℝ) : ℝ :=
  (36 * (243 : ℝ) ^ 2) * (4 * σ ^ 2 / (3 * (9 / 20) ^ 2))

/-- The shape-dependent uniform energy factor is nonnegative. -/
theorem stokesTetrahedronFluxEnergyFactor_nonneg (σ : ℝ) :
    0 ≤ stokesTetrahedronFluxEnergyFactor σ := by
  unfold stokesTetrahedronFluxEnergyFactor
  positivity

omit [Fintype I] in
private theorem normalized_incidence_energy_le [Finite I] {σ : ℝ}
    (hshape : ∀ i : I, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (t : E → ℝ) (η : I → ℝ)
    (hres : ∀ i e, e ∈ G.incident i →
      (t e) ^ 2 ≤ (G.face e).area * stokesTetrahedronChartScale M i * η i)
    (i : I) (e : E) (he : e ∈ G.incident i) :
    volume.real (K i) * ‖(M.linear i).symm.toContinuousLinearMap‖ ^ 2 *
        ‖(G.face e).fluxAmplitude (t e)‖ ^ 2 ≤
      (σ ^ 2 / (3 * (9 / 20) ^ 2)) * η i := by
  let h := stokesTetrahedronChartScale M i
  let A := (G.face e).area
  let N := ‖(M.linear i).symm.toContinuousLinearMap‖
  have hh : 0 < h := chartScale_pos i
  have hA : 0 < A := (G.face e).area_pos
  have hc : (9 / 20 : ℝ) * A ≠ 0 := (mul_pos (by norm_num) hA).ne'
  have hN : N ≤ σ / h := (le_div_iff₀ hh).2 (by simpa only [mul_comm] using hshape i)
  have hv : volume.real (K i) ≤ A * h / 3 := G.volume_le_incident_area_scale i e he
  rw [(G.face e).norm_fluxAmplitude_sq]
  change volume.real (K i) * N ^ 2 * ((t e) ^ 2 / ((9 / 20) * A) ^ 2) ≤ _
  calc
    _ ≤ (A * h / 3) * (σ / h) ^ 2 * ((A * h * η i) / ((9 / 20) * A) ^ 2) := by
      have hfirst := mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _) hN 2)
        (sq_nonneg _) (by positivity : 0 ≤ A * h / 3)
      have hlast := div_le_div_of_nonneg_right (hres i e he)
        (sq_nonneg ((9 / 20 : ℝ) * A))
      exact mul_le_mul hfirst hlast (by positivity) (by positivity)
    _ = _ := by
      field_simp [hh.ne', hA.ne', hc]

/-- On a shape-bounded family, local residual bounds of the form
$t_F^2 \le |F| h_K \eta_K$ on both incident cells give a uniform
energy bound on the assembled flux correction. -/
theorem fluxCorrection_energy_le {σ : ℝ}
    (hshape : ∀ i : I, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (t : E → ℝ) (η : I → ℝ) (hη : ∀ i, 0 ≤ η i)
    (hres : ∀ i e, e ∈ G.incident i →
      (t e) ^ 2 ≤ (G.face e).area * stokesTetrahedronChartScale M i * η i) :
    stokesVelocityForm Ω (G.fluxCorrection t).val (G.fluxCorrection t).val ≤
      stokesTetrahedronFluxEnergyFactor σ * ∑ i : I, η i := by
  let C : ℝ := 36 * (243 : ℝ) ^ 2
  let B : ℝ := σ ^ 2 / (3 * (9 / 20) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine (G.sumVelocity_energy_le (fun e => (G.face e).fluxAmplitude (t e))).trans ?_
  change C * (∑ i : I, _) ≤ _
  have hb (i : I) : (∑ e ∈ G.incident i, B * η i) ≤ (4 * B) * η i := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hc : ((G.incident i).card : ℝ) ≤ 4 := by exact_mod_cast G.incident_card_le i
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg hB (hη i))
  calc
    _ ≤ C * ∑ i : I, (4 * B) * η i := by
      apply mul_le_mul_of_nonneg_left _ hC
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum (fun e he =>
        G.normalized_incidence_energy_le hshape t η hres i e he)).trans (hb i)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold stokesTetrahedronFluxEnergyFactor
      dsimp only [C, B]
      ring

end StokesTetrahedronFacetFamily

/-! ### Physical facet traces and affine interpolation -/

namespace StokesTetrahedronInteriorFace

/-- The physical surface measure in the left-cell chart. -/
def surfaceMeasure (F : StokesTetrahedronInteriorFace M) : Measure V :=
  stokesTetrahedronFaceMeasure M F.left F.leftOpposite

instance (F : StokesTetrahedronInteriorFace M) : IsFiniteMeasure F.surfaceMeasure :=
  stokesTetrahedronFaceMeasure_isFinite M _ _

local notation "Y(" F ")" => Lp V 2 (StokesTetrahedronInteriorFace.surfaceMeasure F)

/-- A bounded functional on the physical facet trace space, giving the
integrated normal residual in the chosen outward orientation. -/
def normalFlux (F : StokesTetrahedronInteriorFace M) : Y(F) →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_const (μ := F.surfaceMeasure) (p := 2)
    (stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite)).toLp _)

/-- The functional integrates the actual oriented physical trace. -/
theorem normalFlux_apply (F : StokesTetrahedronInteriorFace M) (r : Y(F)) :
    F.normalFlux r = ∫ x, ⟪stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite, r x⟫_ℝ
      ∂F.surfaceMeasure := by
  let n := stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite
  let f : Y(F) := (memLp_const (μ := F.surfaceMeasure) (p := 2) n).toLp (fun _ => n)
  change ⟪f, r⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := F.surfaceMeasure) (p := 2) n).coeFn_toLp] with x hx
  change ⟪f x, r x⟫_ℝ = _
  rw [hx]

/-- Cauchy–Schwarz on the physical facet converts an $L^2$ trace estimate to
a squared integrated flux bound with the actual physical area. -/
theorem normalFlux_sq_le (F : StokesTetrahedronInteriorFace M) (r : Y(F)) :
    (F.normalFlux r) ^ 2 ≤ F.area * ‖r‖ ^ 2 := by
  let n := stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite
  let f : Y(F) := (memLp_const (μ := F.surfaceMeasure) (p := 2) n).toLp (fun _ => n)
  have hf : ‖f‖ ^ 2 = F.area := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : V, (1 : ℝ) ∂F.surfaceMeasure := by
        apply integral_congr_ae
        filter_upwards [(memLp_const (μ := F.surfaceMeasure) (p := 2) n).coeFn_toLp] with x hx
        change ⟪f x, f x⟫_ℝ = 1
        rw [hx, real_inner_self_eq_norm_sq,
          (stokesTetrahedronFaceOutwardNormal_geometry M _ _).1, one_pow]
      _ = _ := by simp [area, surfaceMeasure, stokesTetrahedronFaceArea, integral_const]
  change ⟪f, r⟫_ℝ ^ 2 ≤ _
  rw [← sq_abs, ← hf, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f r) 2

end StokesTetrahedronInteriorFace


set_option maxHeartbeats 1800000 in
-- The finite sum of Sobolev coordinate derivatives is compared with the classical cell formula.
/-- A smooth representative on one closed tetrahedron computes the integral of
the actual weak divergence by the four physical facet integrals. -/
theorem stokesTetrahedron_integral_divergence_eq_facetFlux_of_smooth_cell [Finite I]
    (i : I) (u : StokesVelocity Ω) (g : Fin 3 → V → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k))
    (hrep : ∀ k, fn (u k) =ᵐ[volume.restrict (K i)] g k) :
    (∫ x in K i, stokesDivergence Ω u x) =
      ∑ r : Fin 4, ∫ x,
        ⟪stokesTetrahedronFaceOutwardNormal M i r, WithLp.toLp 2 (fun k => g k x)⟫_ℝ
        ∂stokesTetrahedronFaceMeasure M i r := by
  let P : StokesElementPartition Ω I :=
    { cell := M.partition.cell
      cell_le := M.cell_le
      cover := M.partition.iUnion_cell_ae_eq
      disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint }
  let d (k : Fin 3) := weakDeriv (u k) (MultiIndexLE.single k)
  let D (k : Fin 3) (x : V) := fderiv ℝ (g k) x (single k 1)
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  have hdiv : (stokesDivergence Ω u : V → ℝ) =ᵐ[volume.restrict (K i)] fun x => ∑ k, D k x := by
    rw [stokesDivergence_apply]
    change (↑↑(∑ k, d k) : V → ℝ) =ᵐ[_] _
    have h (k : Fin 3) : (d k : V → ℝ) =ᵐ[volume.restrict (K i)] D k :=
      P.weakDeriv_eq_fderiv i _ (hg k).contDiffOn (hrep k) k
    filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d),
      ae_all_iff.2 h] with x hx hd
    rw [hx]
    exact Finset.sum_congr rfl fun k _ => hd k
  rw [integral_congr_ae hdiv, integral_finsetSum]
  · have hs (k : Fin 3) := stokesTetrahedron_integral_fderiv_eq_facetFlux M i (hg k) (single k 1)
    simp_rw [D, hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    let n := stokesTetrahedronFaceOutwardNormal M i r
    change (∑ k : Fin 3, ∫ x, g k x * ⟪n, single k 1⟫_ℝ
        ∂stokesTetrahedronFaceMeasure M i r) =
      ∫ x, ⟪n, WithLp.toLp 2 (fun k => g k x)⟫_ℝ ∂stokesTetrahedronFaceMeasure M i r
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with x
      calc
        _ = ∑ k : Fin 3, g k x * n k := by
          refine Finset.sum_congr rfl fun k _ => congrArg (g k x * ·) ?_
          rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
        _ = _ := by simp only [inner_eq_star_dotProduct, star_trivial, dotProduct]
    · intro k _
      exact stokesTetrahedronFaceMeasure_integrable_of_continuous M i r
        ((hg k).continuous.mul continuous_const)
  · intro k _
    have hD : Continuous (D k) := ((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hD.continuousOn.integrableOn_compact
      (M.bounded.subset (M.cell_le i)).isCompact_closure).mono_set subset_closure

local notation "U₀" => stokesZeroBoundaryVelocity Ω

/-- An interior-facet trace is a bounded map into the physical facet $L^2$
space and agrees with pointwise restriction on the dense smooth class. -/
structure StokesTetrahedronInteriorTrace (G : StokesTetrahedronFacetFamily M E) where
  trace : ∀ e : E, U₀ →L[ℝ] Lp V 2 (G.face e).surfaceMeasure
  agrees_smooth : ∀ (e : E) (u : U₀) (φ : Fin 3 → 𝓓(Ω, ℝ)),
    (∀ k, fn (u.val k) =ᵐ[volume.restrict (Ω : Set V)] φ k) →
      (trace e u : V → V) =ᵐ[(G.face e).surfaceMeasure]
        fun x => WithLp.toLp 2 (fun k => φ k x)

namespace StokesTetrahedronInteriorTrace

/-- The dense smooth consistency condition uniquely determines the bounded
physical facet trace. -/
theorem trace_eq {G : StokesTetrahedronFacetFamily M E}
    (T₁ T₂ : StokesTetrahedronInteriorTrace G) (e : E) : T₁.trace e = T₂.trace e := by
  ext u : 1
  let S : Set U₀ := {w | T₁.trace e w = T₂.trace e w}
  have hS : IsClosed S := isClosed_eq (T₁.trace e).continuous (T₂.trace e).continuous
  apply hS.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  rintro w ⟨φ, hφ⟩
  exact Lp.ext ((T₁.agrees_smooth e w φ hφ).trans (T₂.agrees_smooth e w φ hφ).symm)

end StokesTetrahedronInteriorTrace

section
variable [Finite I]

/-- A homogeneous velocity with each component in the existing physical
conforming nodal affine space belongs to the enriched velocity space. -/
theorem stokesTetrahedronP1NodalVelocity_mem_p2Star (v : U₀)
    (hv : ∀ k : Fin 3, (⟨v.val k, v.property k⟩ : SobolevEuclideanZero 3 1 2 Ω)
      ∈ M.p1NodalSpace) : v.val ∈ stokesTetrahedronP2StarVelocity M := by
  refine (mem_stokesTetrahedronP2StarVelocity_iff M v.val).2 ⟨v.property, fun i k => ?_⟩
  obtain ⟨a, ha⟩ := hv k
  let data := PoissonTetrahedralMesh.tetraNodalDataL (M.freeNodes (p1Node (d := 3))) a
  let p := ∑ j : Fin 4,
    data (poissonTetrahedronVertex (M.linear i) (M.origin i) j) • (bary j)
  have hp : p ∈ space 3 2 := by
    apply Submodule.sum_mem
    intro j _
    apply (space 3 2).smul_mem
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_bary j).trans (by decide))
  refine ⟨p, Submodule.mem_sup_left hp, ?_⟩
  have hrep := M.p1FreeExpansion_ae_eq a
  rw [ha] at hrep
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  filter_upwards [ae_mono hle hrep,
    ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hK
  change fn (v.val k) x = _ at hx ⊢
  rw [hx, M.p1Interpolate_eqOn data i (subset_closure hK)]
  change (∑ j : Fin 4, eval (fun l => (M.linear i).symm (x - M.origin i) l) (bary j) •
    data (poissonTetrahedronVertex (M.linear i) (M.origin i) j)) =
      eval (fun l => (M.linear i).symm (x - M.origin i) l) p
  simp only [p, map_sum, smul_eq_C_mul, map_mul, eval_C, smul_eq_mul, mul_comm]

namespace StokesTetrahedronFacetFamily

variable (G : StokesTetrahedronFacetFamily M E) [Fintype E]

/-- The signed weak Gauss–Green row on the physical facets. The outer boundary
has zero trace for the homogeneous velocity domain. -/
def CellFluxBalance (tr : StokesTetrahedronInteriorTrace G) : Prop :=
  ∀ (u : U₀) (i : I), stokesTetrahedronCellDivergenceMoments M u.val i =
    ∑ e : E, (G.face e).incidenceSign i * (G.face e).normalFlux (tr.trace e u)

private theorem continuous_cellDivergenceMoment (i : I) :
    Continuous (fun (u : U₀) => stokesTetrahedronCellDivergenceMoments M u.val i) := by
  classical
  let a : I → ℝ := fun j => if j = i then 1 else 0
  let L := (innerSL ℝ (stokesTetrahedronCellConstantExpansion M a)).comp
    ((stokesDivergence Ω).comp (stokesZeroBoundaryVelocity Ω).subtypeL)
  exact L.continuous

/-- The signed row on smooth compactly supported velocities extends by density
to the actual homogeneous Sobolev velocities. The hypothesis integrates their
pointwise restrictions on the physical facet measure. -/
theorem cellFluxBalance_of_smooth (tr : StokesTetrahedronInteriorTrace G)
    (hs : ∀ (u : U₀) (φ : Fin 3 → 𝓓(Ω, ℝ)),
      (∀ k, fn (u.val k) =ᵐ[volume.restrict (Ω : Set V)] φ k) →
      ∀ i : I, stokesTetrahedronCellDivergenceMoments M u.val i =
        ∑ e : E, (G.face e).incidenceSign i *
          (∫ x, ⟪stokesTetrahedronFaceOutwardNormal M (G.face e).left (G.face e).leftOpposite,
            WithLp.toLp 2 (fun k => φ k x)⟫_ℝ ∂(G.face e).surfaceMeasure)) :
    G.CellFluxBalance tr := by
  intro u i
  let S : Set U₀ := {w | stokesTetrahedronCellDivergenceMoments M w.val i =
    ∑ e : E, (G.face e).incidenceSign i * (G.face e).normalFlux (tr.trace e w)}
  have hS : IsClosed S := isClosed_eq (continuous_cellDivergenceMoment i)
    (continuous_finsetSum _ fun e _ => continuous_const.mul
      ((G.face e).normalFlux.continuous.comp (tr.trace e).continuous))
  apply hS.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  rintro w ⟨φ, hφ⟩
  change stokesTetrahedronCellDivergenceMoments M w.val i =
    ∑ e : E, (G.face e).incidenceSign i * (G.face e).normalFlux (tr.trace e w)
  rw [hs w φ hφ i]
  refine Finset.sum_congr rfl fun e _ => congrArg ((G.face e).incidenceSign i * ·) ?_
  rw [(G.face e).normalFlux_apply]
  apply integral_congr_ae
  exact (tr.agrees_smooth e w φ hφ).symm.mono fun x hx =>
    congrArg (fun y => ⟪stokesTetrahedronFaceOutwardNormal M
      (G.face e).left (G.face e).leftOpposite, y⟫_ℝ) hx

end StokesTetrahedronFacetFamily
end

/-! ### Affine facet correction -/

namespace StokesTetrahedronFacetFamily

variable (G : StokesTetrahedronFacetFamily M E) [Fintype E] [Fintype I]

local notation "X" => stokesTetrahedronP2StarVelocity M

/-- The actual normal fluxes of the residual after affine interpolation. -/
def residualFluxes (tr : StokesTetrahedronInteriorTrace G) (u v : U₀) : E → ℝ :=
  fun e => (G.face e).normalFlux (tr.trace e (u - v))

/-- The physical affine interpolant corrected by the cubic with the exact normal
residual flux on each interior facet. -/
def correctedAffineVelocity (tr : StokesTetrahedronInteriorTrace G) (u v : U₀)
    (hv : ∀ k : Fin 3, (⟨v.val k, v.property k⟩ : SobolevEuclideanZero 3 1 2 Ω)
      ∈ M.p1NodalSpace) : X :=
  ⟨v.val, stokesTetrahedronP1NodalVelocity_mem_p2Star v hv⟩ +
    G.fluxCorrection (G.residualFluxes tr u v)

/-- The corrected physical velocity preserves every actual cell integral of
weak divergence of the input. -/
theorem correctedAffineVelocity_cell_moment (tr : StokesTetrahedronInteriorTrace G)
    (hbalance : G.CellFluxBalance tr) (u v : U₀)
    (hv : ∀ k : Fin 3, (⟨v.val k, v.property k⟩ : SobolevEuclideanZero 3 1 2 Ω)
      ∈ M.p1NodalSpace) (i : I) :
    (∫ x in K i, stokesDivergence Ω (G.correctedAffineVelocity tr u v hv).val x) =
      ∫ x in K i, stokesDivergence Ω u.val x := by
  simp only [← stokesTetrahedronCellDivergenceMoments_apply]
  have hb := hbalance (u - v) i
  change stokesTetrahedronCellDivergenceMoments M (u.val - v.val) i =
    ∑ e : E, (G.face e).incidenceSign i * G.residualFluxes tr u v e at hb
  simp only [map_sub, Pi.sub_apply] at hb
  change stokesTetrahedronCellDivergenceMoments M
    (v.val + (G.fluxCorrection (G.residualFluxes tr u v)).val) i = _
  rw [map_add, Pi.add_apply, G.fluxCorrection_cell_moment, ← hb, add_sub_cancel]

/-- Physical local facet $L^2$ estimates control the Dirichlet energy of the
correction uniformly under a common affine chart shape bound. -/
theorem residualCorrection_energy_le (tr : StokesTetrahedronInteriorTrace G)
    {σ : ℝ}
    (hshape : ∀ i : I, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (u v : U₀) (η : I → ℝ) (hη : ∀ i, 0 ≤ η i)
    (hres : ∀ i e, e ∈ G.incident i →
      ‖tr.trace e (u - v)‖ ^ 2 ≤ stokesTetrahedronChartScale M i * η i) :
    let w := (G.fluxCorrection (G.residualFluxes tr u v)).val
    stokesVelocityForm Ω w w ≤ stokesTetrahedronFluxEnergyFactor σ * ∑ i : I, η i := by
  apply G.fluxCorrection_energy_le hshape _ η hη
  intro i e he
  exact ((G.face e).normalFlux_sq_le (tr.trace e (u - v))).trans
    ((mul_le_mul_of_nonneg_left (hres i e he) (G.face e).area_pos.le).trans_eq (by ring))

/-- A conforming affine quasi-interpolant has a uniform norm bound and local
physical facet estimates for its residual, with a summed bound on the cell
patch energies. The trace and the signed cell balance concern the original
homogeneous Sobolev velocity space. -/
structure AffineFacetTransfer (C₀ C₁ : ℝ) where
  interpolate : U₀ →L[ℝ] U₀
  nodal : ∀ u k, (⟨(interpolate u).val k, (interpolate u).property k⟩ :
    SobolevEuclideanZero 3 1 2 Ω) ∈ M.p1NodalSpace
  norm_le : ‖interpolate‖ ≤ C₀
  facetTrace : StokesTetrahedronInteriorTrace G
  cellBalance : G.CellFluxBalance facetTrace
  residual : ∀ u : U₀, ∃ η : I → ℝ,
    (∀ i, 0 ≤ η i) ∧ (∑ i : I, η i) ≤ C₁ * ‖u‖ ^ 2 ∧
    ∀ i e, e ∈ G.incident i →
      ‖facetTrace.trace e (u - interpolate u)‖ ^ 2 ≤ stokesTetrahedronChartScale M i * η i

/-- The uniform norm coefficient of the corrected affine interpolant. -/
def correctionNormFactor (σ C₀ C₁ α : ℝ) : ℝ :=
  C₀ + Real.sqrt (stokesTetrahedronFluxEnergyFactor σ * C₁ / α)

set_option maxHeartbeats 2600000 in
-- The Sobolev and enriched subtypes use the same ambient norm.
/-- The affine interpolant and cubic correction give a flux-preserving velocity
with a uniform full Sobolev norm bound. -/
theorem correctedAffineVelocity_norm_le {C₀ C₁ α σ : ℝ}
    (T : G.AffineFacetTransfer C₀ C₁) (h₁ : 0 ≤ C₁) (hα : 0 < α)
    (hcoer : ∀ w ∈ stokesZeroBoundaryVelocity Ω, α * ‖w‖ ^ 2 ≤ stokesVelocityForm Ω w w)
    (hshape : ∀ i : I, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) (u : U₀) :
    ‖G.correctedAffineVelocity T.facetTrace u (T.interpolate u) (T.nodal u)‖ ≤
      correctionNormFactor σ C₀ C₁ α * ‖u‖ := by
  obtain ⟨η, hη, hsum, hface⟩ := T.residual u
  let z := G.fluxCorrection (G.residualFluxes T.facetTrace u (T.interpolate u))
  let B := stokesTetrahedronFluxEnergyFactor σ
  let R := Real.sqrt (B * C₁ / α)
  have hB : 0 ≤ B := stokesTetrahedronFluxEnergyFactor_nonneg σ
  have hz : z.val ∈ stokesZeroBoundaryVelocity Ω :=
    ((mem_stokesTetrahedronP2StarVelocity_iff M z.val).1 z.property).1
  have henergy : stokesVelocityForm Ω z.val z.val ≤ B * (C₁ * ‖u‖ ^ 2) :=
    (G.residualCorrection_energy_le T.facetTrace hshape u (T.interpolate u) η hη hface).trans
      (mul_le_mul_of_nonneg_left hsum hB)
  have hαz : α * ‖z‖ ^ 2 ≤ B * (C₁ * ‖u‖ ^ 2) := (hcoer z.val hz).trans henergy
  have hzn : ‖z‖ ≤ R * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [R]; positivity)).mp
    rw [mul_pow, show R ^ 2 = B * C₁ / α from
      Real.sq_sqrt (div_nonneg (mul_nonneg hB h₁) hα.le)]
    have h : ‖z‖ ^ 2 ≤ (B * (C₁ * ‖u‖ ^ 2)) / α :=
      (le_div_iff₀ hα).2 (by rwa [mul_comm])
    exact h.trans_eq (by ring)
  have hJ := (T.interpolate.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right T.norm_le (norm_nonneg _))
  let v : X := ⟨(T.interpolate u).val,
    stokesTetrahedronP1NodalVelocity_mem_p2Star (T.interpolate u) (T.nodal u)⟩
  change ‖v + z‖ ≤ _
  have hn : ‖v‖ ≤ C₀ * ‖u‖ := hJ
  calc
    _ ≤ ‖v‖ + ‖z‖ := norm_add_le v z
    _ ≤ C₀ * ‖u‖ + R * ‖u‖ := add_le_add hn hzn
    _ = _ := by unfold correctionNormFactor; ring


private def unitFluxVelocity (F : StokesTetrahedronInteriorFace M) : X :=
  ⟨(F.velocity (F.fluxAmplitude 1)).val, F.velocity_mem_p2Star (F.fluxAmplitude 1)⟩

private theorem smul_unitFluxVelocity (F : StokesTetrahedronInteriorFace M) (t : ℝ) :
    t • unitFluxVelocity F =
      (⟨(F.velocity (F.fluxAmplitude t)).val, F.velocity_mem_p2Star (F.fluxAmplitude t)⟩ : X) := by
  have he : F.fluxAmplitude t = t • F.fluxAmplitude 1 := by
    simp only [StokesTetrahedronInteriorFace.fluxAmplitude, div_eq_mul_inv, one_mul, smul_smul]
  apply Subtype.ext
  rw [he]
  apply WithLp.ofLp_injective 2
  funext k
  change t • (F.fluxAmplitude 1 k • F.bubbleSobolev.val) =
    ((t • F.fluxAmplitude 1) k) • F.bubbleSobolev.val
  rw [PiLp.smul_apply, smul_eq_mul, smul_smul]

/-- The affine interpolant and the normalized face corrections form a
continuous linear map into the actual enriched homogeneous velocity space. -/
def affineFortinTransfer {C₀ C₁ : ℝ} (T : G.AffineFacetTransfer C₀ C₁) : U₀ →L[ℝ] X :=
  let v := ((stokesZeroBoundaryVelocity Ω).subtypeL.comp T.interpolate).codRestrict X
    (fun u => stokesTetrahedronP1NodalVelocity_mem_p2Star (T.interpolate u) (T.nodal u))
  let d := ContinuousLinearMap.id ℝ U₀ - T.interpolate
  v + ∑ e : E, ((ContinuousLinearMap.id ℝ ℝ).smulRight (unitFluxVelocity (G.face e))).comp
    (((G.face e).normalFlux.comp (T.facetTrace.trace e)).comp d)

/-- The bounded linear transfer evaluates to the physical affine interpolant
plus its normalized facet corrections. -/
theorem affineFortinTransfer_apply {C₀ C₁ : ℝ} (T : G.AffineFacetTransfer C₀ C₁) (u : U₀) :
    G.affineFortinTransfer T u =
      G.correctedAffineVelocity T.facetTrace u (T.interpolate u) (T.nodal u) := by
  unfold affineFortinTransfer correctedAffineVelocity fluxCorrection sumVelocity
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, sub_apply]
  apply congrArg₂ (· + ·) rfl
  exact Finset.sum_congr rfl fun e _ =>
    smul_unitFluxVelocity (G.face e) (G.residualFluxes T.facetTrace u (T.interpolate u) e)

/-- The bounded linear transfer preserves each physical cell's weak divergence integral. -/
theorem affineFortinTransfer_cell_moment {C₀ C₁ : ℝ} (T : G.AffineFacetTransfer C₀ C₁)
    (u : U₀) (i : I) :
    (∫ x in K i, stokesDivergence Ω (G.affineFortinTransfer T u).val x) =
      ∫ x in K i, stokesDivergence Ω u.val x := by
  rw [G.affineFortinTransfer_apply]
  exact G.correctedAffineVelocity_cell_moment T.facetTrace T.cellBalance u (T.interpolate u)
    (T.nodal u) i

/-- Under the chart shape and local residual estimates, the linear transfer has
a mesh-independent operator norm bound in the full Sobolev norms. -/
theorem affineFortinTransfer_opNorm_le {C₀ C₁ α σ : ℝ}
    (T : G.AffineFacetTransfer C₀ C₁) (h₁ : 0 ≤ C₁) (hα : 0 < α)
    (hcoer : ∀ w ∈ stokesZeroBoundaryVelocity Ω, α * ‖w‖ ^ 2 ≤ stokesVelocityForm Ω w w)
    (hshape : ∀ i : I, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) :
    ‖G.affineFortinTransfer T‖ ≤ correctionNormFactor σ C₀ C₁ α := by
  have hn : 0 ≤ correctionNormFactor σ C₀ C₁ α :=
    add_nonneg ((norm_nonneg _).trans T.norm_le) (Real.sqrt_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro u
  rw [G.affineFortinTransfer_apply]
  exact G.correctedAffineVelocity_norm_le T h₁ hα hcoer hshape u

end StokesTetrahedronFacetFamily

/-! ### Uniform coarse-lift consequence -/

set_option maxHeartbeats 2000000 in
-- The family statement uses dependent finite mesh and facet index types.
/-- On a fixed bounded connected Lipschitz domain, uniform physical affine
facet-transfer data give the full uniform inf–sup bound. The supplied estimates
are precisely the bounded affine interpolant, its local facet residual bounds,
and the signed cell Gauss–Green identity for the physical traces. -/
theorem stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_affineFacetTransfer
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {σ C₀ C₁ : ℝ} (hσ : 0 < σ)
    (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (htransfer : ∀ {J : Type u} [Finite J] (N : PoissonTetrahedralMesh Ω J),
      (stokesTetrahedronInteriorFacetGraph N).Connected →
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      let _ := Fintype.ofFinite J
      ∃ (S : Type w) (hS : Fintype S) (G : StokesTetrahedronFacetFamily N S),
        let _ := hS
        Nonempty (G.AffineFacetTransfer C₀ C₁)) :
    ∃ β > 0, ∀ {J : Type u} [Finite J] (N : PoissonTetrahedralMesh Ω J),
      (stokesTetrahedronInteriorFacetGraph N).Connected →
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ p : stokesTetrahedronPMinusOneMeanZero N,
        β * ‖p‖ ≤
          ‖(stokesPressureForm Ω p.val).comp (stokesTetrahedronP2StarVelocity N).subtypeL‖ := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨L, hL, R, hR, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain (d := 1) hΩ hb hc
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let C := StokesTetrahedronFacetFamily.correctionNormFactor σ C₀ C₁ α
  have hC : 0 ≤ C := add_nonneg h₀ (Real.sqrt_nonneg _)
  let D := ‖stokesVelocityForm Ω‖ * (C * L) ^ 2
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  refine stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_coarseLift hb hσ hD ?_
  intro J _ N hconn hshape q _ hq
  let _ := Fintype.ofFinite J
  obtain ⟨S, hS, G, ⟨T⟩⟩ := htransfer (J := J) N hconn hshape
  let _ := hS
  let q₀ : stokesMeanZeroPressure Ω :=
    ⟨q, (mem_stokesMeanZeroPressure_iff_inner Ω q).2 ((stokesConstantPressure_inner Ω q).trans hq)⟩
  let u := R q₀
  let v := G.correctedAffineVelocity T.facetTrace u (T.interpolate u) (T.nodal u)
  have hdiv : stokesDivergence Ω u.val = q :=
    congrArg (fun s : stokesMeanZeroPressure Ω => s.val) (hright q₀)
  have hu : ‖u‖ ≤ L * ‖q‖ :=
    (R.le_opNorm q₀).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg q₀))
  have hv : ‖v‖ ≤ (C * L) * ‖q‖ :=
    (G.correctedAffineVelocity_norm_le T h₁ hα hcoer hshape u).trans
      ((mul_le_mul_of_nonneg_left hu hC).trans_eq (by ring))
  refine ⟨v, ?_, fun i => ?_⟩
  · calc
      _ ≤ ‖stokesVelocityForm Ω‖ * ‖v‖ * ‖v‖ :=
        (le_abs_self _).trans ((stokesVelocityForm Ω).le_opNorm₂ v.val v.val)
      _ = ‖stokesVelocityForm Ω‖ * ‖v‖ ^ 2 := by ring
      _ ≤ ‖stokesVelocityForm Ω‖ * ((C * L) * ‖q‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg _)
      _ = _ := by unfold D; ring
  · simpa only [v, hdiv] using
      G.correctedAffineVelocity_cell_moment T.facetTrace T.cellBalance u (T.interpolate u)
        (T.nodal u) i

end
end ElmanSilvesterWathen.Chapter03
