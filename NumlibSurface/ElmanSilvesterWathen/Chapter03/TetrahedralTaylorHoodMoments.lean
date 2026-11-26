/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodSpaces

/-!
# Exact pressure moments of tetrahedral Taylor–Hood chord tests

The positive pressure–divergence convention of the Lean Stokes form gives
a negative quadratic form for the assembled chord test. Its cell weights
are the exact physical quadratic midpoint moments.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" A "]" => SobolevEuclidean 3 1 2 A

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "Dp(" p ", " i ")" => stokesTetrahedronP1Derivative M p i
local notation "b(" i ", " a ")" => stokesTetrahedronPhysicalBarycentric M i a
local notation "Db(" i ", " a ")" => stokesTetrahedronPhysicalBarycentricDerivative M i a
local notation "S(" i ", " e ")" => stokesTetrahedronP2EdgeShape M i e
local notation "c(" p ", " i ", " e ")" => stokesTetrahedronEdgeCoefficient M p i e
local notation "𝓔(" i ")" => stokesTetrahedronFreeEdges M i

private theorem weakPressure_integrationByParts (u v : H[Ω])
    (hv : v ∈ SobolevEuclideanZero 3 1 2 Ω) (a : Fin 3) :
    ⟪weakDeriv u 0, weakDeriv v (MultiIndexLE.single a)⟫_ℝ =
      -⟪weakDeriv u (MultiIndexLE.single a), weakDeriv v 0⟫_ℝ := by
  let I := ContinuousLinearMap.id ℝ (StokesPressure Ω)
  let B : H[Ω] →L[ℝ] ℝ := Elliptic.pairing Ω I 0 (MultiIndexLE.single a) u +
    Elliptic.pairing Ω I (MultiIndexLE.single a) 0 u
  have hB (z : H[Ω]) : B z =
      ⟪weakDeriv u 0, weakDeriv z (MultiIndexLE.single a)⟫_ℝ +
      ⟪weakDeriv u (MultiIndexLE.single a), weakDeriv z 0⟫_ℝ := rfl
  obtain ⟨z, φ, hφ, hz⟩ := SobolevMultiIndexZero.exists_seq_testFunction_tendsto hv
  have hzero (n : ℕ) : B (z n) = 0 := by
    rw [hB, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    have hweak := ((hasWeakIteratedLineDerivOn u (MultiIndexLE.single a)).of_perm
      (multiIndexTuple_single_perm ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis : Fin 3 → V) a)
      ).integral_smul_eq (φ n)
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      EuclideanSpace.basisFun_toBasis_apply, pow_one, smul_eq_mul, neg_one_mul] at hweak
    have hfirst : (∫ x in (Ω : Set V), weakDeriv u 0 x *
        weakDeriv (z n) (MultiIndexLE.single a) x) =
        ∫ x in (Ω : Set V), fderiv ℝ (φ n) x (EuclideanSpace.single a 1) * fn u x := by
      apply integral_congr_ae
      filter_upwards [SobolevMultiIndexZero.weakDeriv_single_ae_eq_testFunction (hφ n) a]
        with x hx
      rw [hx, EuclideanSpace.basisFun_toBasis_apply, weakDeriv_zero, mul_comm]
    have hsecond : (∫ x in (Ω : Set V), weakDeriv u (MultiIndexLE.single a) x *
        weakDeriv (z n) 0 x) =
        ∫ x in (Ω : Set V), φ n x * weakDeriv u (MultiIndexLE.single a) x := by
      apply integral_congr_ae
      filter_upwards [hφ n] with x hx
      rw [weakDeriv_zero, hx, mul_comm]
    rw [hfirst, hsecond, hweak, neg_add_cancel]
  have hlim : B v = 0 := by
    apply tendsto_nhds_unique ((B.continuous.tendsto v).comp hz)
    rw [show B ∘ z = fun _ => (0 : ℝ) by funext n; exact hzero n]
    exact tendsto_const_nhds
  exact eq_neg_of_add_eq_zero_left ((hB v).symm.trans hlim)

private abbrev stokesPartition [Finite I] : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint

/-- The quadratic midpoint shape has the product-rule physical derivative. -/
theorem stokesTetrahedronP2EdgeShape_hasFDerivAt (i : I) (e : Edge 3) {a b' : Fin 4}
    (hab : a ≠ b') (he : e.val = {a, b'}) (x : V) :
    HasFDerivAt (S(i, e))
      ((4 : ℝ) • (b(i, a) x • Db(i, b') + b(i, b') x • Db(i, a))) x := by
  have hd := ((stokesTetrahedronBarycentric_hasFDerivAt M i a x).mul
    (stokesTetrahedronBarycentric_hasFDerivAt M i b' x)).const_mul 4
  have hfun : S(i, e) = fun y => (4 : ℝ) * (b(i, a) * b(i, b')) y := by
    funext y
    rw [stokesTetrahedronP2EdgeShape_eq M i e hab he]
    change _ = 4 * (b(i, a) y * b(i, b') y)
    ring
  rw [hfun]
  exact hd

/-- Each physical quadratic midpoint shape is smooth on the ambient space. -/
theorem stokesTetrahedronP2EdgeShape_contDiff (i : I) (e : Edge 3) :
    ContDiff ℝ 1 (S(i, e)) := by
  obtain ⟨a, b', hab, he⟩ := Finset.card_eq_two.mp e.card
  rw [contDiff_one_iff_fderiv]
  have hd (x : V) := stokesTetrahedronP2EdgeShape_hasFDerivAt M i e hab he x
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have hder : fderiv ℝ (S(i, e)) = fun x =>
      (4 : ℝ) • (b(i, a) x • Db(i, b') + b(i, b') x • Db(i, a)) :=
    funext fun x => (hd x).fderiv
  rw [hder]
  have hcont (r : Fin 4) : Continuous (b(i, r)) :=
    continuous_iff_continuousAt.2 fun x =>
      (stokesTetrahedronBarycentric_hasFDerivAt M i r x).continuousAt
  exact (continuous_const : Continuous (fun _ : V => (4 : ℝ))).smul
    (((hcont a).smul (continuous_const : Continuous (fun _ : V => Db(i, b')))).add
      ((hcont b').smul (continuous_const : Continuous (fun _ : V => Db(i, a)))))

variable [Finite I]

/-- The three global weak pressure derivatives are the derivatives of the
physical affine pressure pieces on each open cell. -/
theorem stokesTetrahedronP1Derivative_ae (p : V → ℝ) (w : H[Ω])
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p) (i : I) (k : Fin 3) :
    (weakDeriv w (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict K(i)]
      fun _ => Dp(p, i) (single k 1) := by
  let g := poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) p
  have hd (x : V) : HasFDerivAt g (Dp(p, i)) x := stokesTetrahedronP1Derivative_hasFDerivAt M p i x
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    simpa only [funext fun x => (hd x).fderiv] using
      (continuous_const : Continuous (fun _x : V => Dp(p, i)))
  have hrep : fn w =ᵐ[volume.restrict K(i)] g := by
    refine Filter.EventuallyEq.trans (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) hw) ?_
    filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
    exact M.p1Interpolate_eqOn p i (subset_closure hx)
  refine ((stokesPartition M).weakDeriv_eq_fderiv i w hg.contDiffOn hrep k).trans ?_
  filter_upwards with x
  rw [(hd x).fderiv]

/-- Weak integration by parts expresses the pressure–divergence pairing
as the sum of the physical cell directional derivative moments. -/
theorem stokesTetrahedronP1PressureForm_cell_integrals [Fintype I] (p : V → ℝ) (w : H[Ω])
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p) (u : U₀) :
    stokesPressureForm Ω (weakDeriv w 0) u.val =
      -(∑ i, ∑ k : Fin 3, ∫ x in K(i), Dp(p, i) (single k 1) * fn (u.val k) x) := by
  change ⟪weakDeriv w 0, stokesDivergence Ω u.val⟫_ℝ = _
  rw [stokesDivergence_apply, inner_sum]
  simp_rw [fun k => weakPressure_integrationByParts w (u.val k) (u.property k) k]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp_rw [L2.inner_eq_integral_mul, (stokesPartition M).integral_mul_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards [stokesTetrahedronP1Derivative_ae M p w hw i k] with x hx
  rw [weakDeriv_zero]
  exact congrArg (fun d : ℝ => d * fn (u.val k) x) hx

/-- The nonnegative quadratic quantity tested by the conforming midpoint
chords, with physical volume weights. -/
def stokesTetrahedronChordEnergy [Fintype I] (p : V → ℝ) : ℝ :=
  ∑ i, volume.real K(i) *
    ∑ e ∈ 𝓔(i), Dp(p, i) (c(p, i, e))

private theorem cell_chord_component_moment (p : V → ℝ) (i : I) (k : Fin 3) :
    (∫ x in K(i), Dp(p, i) (single k 1) * fn ((stokesTetrahedronChordTest M p).val k) x) =
      ∑ e ∈ 𝓔(i), (volume.real K(i) / 5) *
        (Dp(p, i) (single k 1) * c(p, i, e) k) := by
  have hrep : (fun x => Dp(p, i) (single k 1) * fn ((stokesTetrahedronChordTest M p).val k) x)
      =ᵐ[volume.restrict K(i)] fun x =>
        Dp(p, i) (single k 1) * stokesTetrahedronCellChord M p i x k := by
    filter_upwards [stokesTetrahedronChordTest_ae M p i k] with x hx
    rw [hx]
  rw [integral_congr_ae hrep]
  have hpoint (x : V) : Dp(p, i) (single k 1) * stokesTetrahedronCellChord M p i x k =
      ∑ e ∈ 𝓔(i), S(i, e) x * (Dp(p, i) (single k 1) * c(p, i, e) k) := by
    simp only [stokesTetrahedronCellChord, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, stokesTetrahedronP2EdgeShape_integral]
  · intro e _
    apply Integrable.mul_const
    have hc := (stokesTetrahedronP2EdgeShape_contDiff M i e).continuous
    exact (hc.continuousOn.integrableOn_compact
      (M.bounded.subset (M.cell_le i)).isCompact_closure).mono_set subset_closure

private theorem directions_sum (v : V) : ∑ k : Fin 3, v k • single k (1 : ℝ) = v := by
  ext k
  simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]

/-- The exact global chord test row is minus one fifth of the volume-weighted
squares of the free-edge pressure differences. -/
theorem stokesTetrahedronChordTest_pressureForm [Fintype I] (p : V → ℝ) (w : H[Ω])
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p) :
    stokesPressureForm Ω (weakDeriv w 0) (stokesTetrahedronChordTest M p).val =
      -stokesTetrahedronChordEnergy M p / 5 := by
  let u : U₀ := ⟨_, stokesTetrahedronP2Velocity_le_zeroBoundary M
    (stokesTetrahedronChordTest M p).property⟩
  rw [show (stokesTetrahedronChordTest M p).val = u.val from rfl,
    stokesTetrahedronP1PressureForm_cell_integrals M p w hw u]
  have ha (i : I) : (∑ k : Fin 3, ∫ x in K(i), Dp(p, i) (single k 1) * fn (u.val k) x) =
      volume.real K(i) * (∑ e ∈ 𝓔(i), Dp(p, i) (c(p, i, e))) / 5 := by
    change (∑ k : Fin 3, ∫ x in K(i),
      Dp(p, i) (single k 1) * fn ((stokesTetrahedronChordTest M p).val k) x) = _
    simp_rw [cell_chord_component_moment M p i]
    rw [Finset.sum_comm]
    have hcoord (e : Edge 3) :
        ∑ k : Fin 3, Dp(p, i) (single k 1) * c(p, i, e) k = Dp(p, i) (c(p, i, e)) := by
      conv_rhs => rw [← directions_sum (c(p, i, e)), map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    simp_rw [← Finset.mul_sum, hcoord]
    ring
  unfold stokesTetrahedronChordEnergy
  simp_rw [ha]
  rw [← Finset.sum_div, neg_div]

end
end ElmanSilvesterWathen.Chapter03
