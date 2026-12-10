/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05

/-!
# Elman, Silvester and Wathen, Chapter 6: Triangular convection and streamline diffusion assembly

This module accompanies Chapter 6 of [elman2014finite]. The cell streamline derivative is the
restriction of the physical weak directional derivative to the measure of the cell.
-/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μG[" Ω "]" => volume.restrict (Ω : Set V)

variable {Ω : Opens V} {E I K : Type*}

/-- The cell streamline derivative is the restriction of the physical weak
directional derivative to the measure of the cell. -/
def restrictWindDerivative (C : E → Opens V) (hC : ∀ e, C e ≤ Ω)
    (w : Lp V ⊤ μG[Ω]) (e : E) : H[Ω] →L[ℝ] Lp ℝ 2 μG[C e] :=
  (Lp.monoMeasureL (Measure.restrict_mono (hC e) le_rfl)).comp (windDerivative Ω w)

private theorem gradFn_ae_eq_fderiv {T : Opens V} (hT : T ≤ Ω) {u : H[Ω]} {f : V → ℝ}
    (hf : fn u =ᵐ[μG[T]] f) (hs : ContDiffOn ℝ 1 f (T : Set V)) :
    gradFn u =ᵐ[μG[T]] fun x =>
      WithLp.toLp 2 (fun a => fderiv ℝ f x (EuclideanSpace.single a 1)) := by
  let A := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume hT u
  have hrep : fn A =ᵐ[μG[T]] f := (fn_restrictL hT u).trans hf
  have hd (a : Fin 2) : (weakDeriv u (MultiIndexLE.single a) : V → ℝ)
      =ᵐ[μG[T]] fun x => fderiv ℝ f x (EuclideanSpace.single a 1) :=
    (weakDeriv_restrictL hT u (MultiIndexLE.single a)).symm.trans
      (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hs hrep a)
  filter_upwards [ae_all_iff.2 hd] with x hx
  ext a
  exact hx a

private def streamlineCellDensity (ε δ : ℝ) (w : V) (v : ℝ) (gu gv : V) : ℝ :=
  ε * ⟪gu, gv⟫_ℝ + ⟪w, gu⟫_ℝ * v + δ * (⟪w, gu⟫_ℝ * ⟪w, gv⟫_ℝ)

private def shapeGradient (f : V → ℝ) (x : V) : V :=
  WithLp.toLp 2 (fun a => fderiv ℝ f x (EuclideanSpace.single a 1))

/-- Local diffusion, convection, and streamline diffusion of a finite element
on its physical cell. The derivative on the trial function is in the column. -/
def streamlineNodalCellBlock (T : Opens V) (ψ : K → V → ℝ) (ε δ : ℝ) (w : V → V) :
    Matrix K K ℝ :=
  Matrix.of fun i j => ∫ x in (T : Set V),
    streamlineCellDensity ε δ (w x) (ψ i x) (shapeGradient (ψ j) x) (shapeGradient (ψ i) x)

private theorem streamlineNodalCellBlock_scatter [Fintype K] [DecidableEq I]
    {T : Opens V} (hT : T ≤ Ω) (φ : I → H[Ω]) (ip : K → I)
    (hinj : Function.Injective ip) (ψ : K → V → ℝ)
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (T : Set V))
    (hon : ∀ k, fn (φ (ip k)) =ᵐ[μG[T]] ψ k)
    (hoff : ∀ i ∉ Set.range ip, fn (φ i) =ᵐ[μG[T]] 0)
    (ε δ : ℝ) (w : Lp V ⊤ μG[Ω]) (i j : I) :
    let P : Matrix I K ℝ := connectivity ip
    (P * streamlineNodalCellBlock T ψ ε δ w * Pᵀ) i j =
      ∫ x in (T : Set V), streamlineCellDensity ε δ (w x) (fn (φ i) x)
        (gradFn (φ j) x) (gradFn (φ i) x) := by
  classical
  intro P
  have hder (k : K) : gradFn (φ (ip k)) =ᵐ[μG[T]] shapeGradient (ψ k) :=
    gradFn_ae_eq_fderiv hT (hon k) (hψ k)
  have hzero (k : I) (hk : k ∉ Set.range ip) : gradFn (φ k) =ᵐ[μG[T]] 0 :=
    (gradFn_ae_eq_fderiv hT (hoff k hk) contDiffOn_const).trans
      (Eventually.of_forall fun x => by ext a; simp)
  by_cases hi : i ∈ Set.range ip
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ip
    · obtain ⟨b, rfl⟩ := hj
      simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply, hinj.eq_iff, mul_ite,
        ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        streamlineNodalCellBlock, Matrix.of_apply]
      apply integral_congr_ae
      filter_upwards [hder a, hder b, hon a] with x ha hb hva
      rw [ha, hb, hva]
    · have hj' (b : K) : j ≠ ip b := fun h => hj ⟨b, h.symm⟩
      rw [integral_eq_zero_of_ae (f := fun x => streamlineCellDensity ε δ (w x)
        (fn (φ (ip a)) x) (gradFn (φ j) x) (gradFn (φ (ip a)) x)) (by
          filter_upwards [hzero j hj] with x hx
          simp [hx, streamlineCellDensity])]
      simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply, hj', ite_false,
        mul_zero, Finset.sum_const_zero]
  · have hi' (a : K) : i ≠ ip a := fun h => hi ⟨a, h.symm⟩
    rw [integral_eq_zero_of_ae (f := fun x => streamlineCellDensity ε δ (w x)
      (fn (φ i) x) (gradFn (φ j) x) (gradFn (φ i) x)) (by
        filter_upwards [hzero i hi, hoff i hi] with x hx hy
        simp [hx, hy, streamlineCellDensity])]
    simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply, hi', ite_false,
      zero_mul, Finset.sum_const_zero]

private theorem weakStreamline_diffusion_integrable (u v : H[Ω]) :
    Integrable (fun x => ⟪gradFn u x, gradFn v x⟫_ℝ) μG[Ω] := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, gradFn_apply]
  exact integrable_finsetSum _ fun a _ =>
    (Lp.memLp (weakDeriv v (MultiIndexLE.single a))).integrable_mul
      (Lp.memLp (weakDeriv u (MultiIndexLE.single a)))

set_option maxHeartbeats 1800000 in
-- Split the global pairings over the finite physical partition.
private theorem streamlineMatrix_eq_sum_density [Fintype E]
    (C : E → Opens V) (hC : ∀ e, C e ≤ Ω)
    (hd : Pairwise fun a b => Disjoint (C a : Set V) (C b : Set V))
    (hu : (⋃ e, (C e : Set V)) =ᵐ[(volume : Measure V)] (Ω : Set V))
    (φ : I → H[Ω]) (ε : ℝ) (w : Lp V ⊤ μG[Ω]) (δ : E → ℝ) (i j : I) :
    streamlineDiffusionMatrix ε w δ (restrictWindDerivative C hC w) φ i j =
      ∑ e, ∫ x in (C e : Set V), streamlineCellDensity ε (δ e) (w x) (fn (φ i) x)
        (gradFn (φ j) x) (gradFn (φ i) x) := by
  let d : V → ℝ := fun x => ⟪gradFn (φ j) x, gradFn (φ i) x⟫_ℝ
  let c : V → ℝ := fun x => ⟪w x, gradFn (φ j) x⟫_ℝ * fn (φ i) x
  let s : V → ℝ := fun x => windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x
  have hdi : Integrable d μG[Ω] := weakStreamline_diffusion_integrable _ _
  have hci : Integrable c μG[Ω] :=
    ((Lp.memLp (windDerivative Ω w (φ j))).integrable_mul (SobolevMultiIndex.memLp _)).congr
      ((coeFn_windDerivative Ω w (φ j)).mul EventuallyEq.rfl)
  have hsi : Integrable s μG[Ω] := (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hD : (Elliptic.dirichletForm Ω).gramMatrix φ i j =
      ∑ e, ∫ x in (C e : Set V), d x := by
    rw [SesqForm.gramMatrix_apply, Elliptic.dirichletForm_apply]
    change (∫ x in (Ω : Set V), _) = _
    conv_lhs =>
      enter [2, x]
      rw [show (∑ a : Fin 2, weakDeriv (φ j) (MultiIndexLE.single a) x *
        weakDeriv (φ i) (MultiIndexLE.single a) x) = d x by
        simp only [d, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          gradFn_apply, mul_comm]]
    rw [← setIntegral_congr_set hu]
    exact integral_iUnion_fintype (fun e => (C e).isOpen.measurableSet) hd
      (fun e => hdi.mono_measure (Measure.restrict_mono (hC e) le_rfl))
  have hconv : convectionMatrix w φ i j = ∑ e, ∫ x in (C e : Set V), c x := by
    rw [convectionMatrix, SesqForm.gramMatrix_apply, convectionForm_apply]
    change (∫ x in (Ω : Set V), c x) = _
    rw [← setIntegral_congr_set hu]
    exact integral_iUnion_fintype (fun e => (C e).isOpen.measurableSet) hd
      (fun e => hci.mono_measure (Measure.restrict_mono (hC e) le_rfl))
  have hstream (e : E) :
      ⟪restrictWindDerivative C hC w e (φ j), restrictWindDerivative C hC w e (φ i)⟫_ℝ =
        ∫ x in (C e : Set V), s x := by
    rw [L2.inner_eq_integral_mul]
    let h := Measure.restrict_mono (hC e) (le_rfl : (volume : Measure V) ≤ volume)
    exact integral_congr_ae ((Lp.coeFn_monoMeasureL h (windDerivative Ω w (φ j))).mul
      (Lp.coeFn_monoMeasureL h (windDerivative Ω w (φ i))))
  simp only [streamlineDiffusionMatrix, convectionDiffusionMatrix_eq,
    streamlineDiffusionStabilization, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul, hD, hconv, hstream, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let hm := Measure.restrict_mono (hC e) (le_rfl : (volume : Measure V) ≤ volume)
  have hdc : Integrable (fun x => ε * d x + c x) (μG[C e]) :=
    ((hdi.mono_measure hm).const_mul ε).add (hci.mono_measure hm)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hdi.mono_measure hm).const_mul ε) (hci.mono_measure hm),
    ← integral_add hdc ((hsi.mono_measure hm).const_mul (δ e))]
  apply integral_congr_ae
  filter_upwards [ae_mono hm (coeFn_windDerivative Ω w (φ i)),
    ae_mono hm (coeFn_windDerivative Ω w (φ j))] with x hi hj
  simp only [streamlineCellDensity, d, c, s, hi, hj]

/-- Conforming assembly of diffusion, convection, and streamline diffusion
from smooth cell shape functions in an actual first-order Sobolev nodal basis. -/
theorem streamlineNodalCellBlock_assembly [Fintype E] [Fintype K] [DecidableEq I]
    (C : E → Opens V) (hC : ∀ e, C e ≤ Ω)
    (hd : Pairwise fun a b => Disjoint (C a : Set V) (C b : Set V))
    (hu : (⋃ e, (C e : Set V)) =ᵐ[(volume : Measure V)] (Ω : Set V))
    (φ : I → H[Ω]) (ip : E → K → I) (hinj : ∀ e, Function.Injective (ip e))
    (ψ : E → K → V → ℝ) (hψ : ∀ e k, ContDiffOn ℝ 1 (ψ e k) (C e : Set V))
    (hon : ∀ e k, fn (φ (ip e k)) =ᵐ[μG[C e]] ψ e k)
    (hoff : ∀ e i, i ∉ Set.range (ip e) → fn (φ i) =ᵐ[μG[C e]] 0)
    (ε : ℝ) (w : Lp V ⊤ μG[Ω]) (δ : E → ℝ) :
    streamlineDiffusionMatrix ε w δ (restrictWindDerivative C hC w) φ =
      ∑ e, connectivity (ip e) * streamlineNodalCellBlock (C e) (ψ e) ε (δ e) w *
        (connectivity (ip e))ᵀ := by
  ext i j
  rw [streamlineMatrix_eq_sum_density C hC hd hu]
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ =>
    (streamlineNodalCellBlock_scatter (hC e) φ (ip e) (hinj e) (ψ e) (hψ e)
      (hon e) (hoff e) ε (δ e) w i j).symm

end
end ElmanSilvesterWathen.Chapter06

namespace ElmanSilvesterWathen.Chapter06

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MvPolynomial

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μG[" Ω "]" => volume.restrict (Ω : Set V)

variable {Ω : Opens V} (T : Triangulation Ω)

private abbrev p1Node := TriangleGlobalNode T (conformingTriangleP1 T).node

private abbrev p1Basis (i : p1Node T) : H[Ω] := globalNodalBasis (conformingTriangleP1 T) i

/-- The barycentric shape function on the physical element. -/
def triangleP1Shape (e : T.elems) (k : Fin 3) (x : V) : ℝ :=
  baryCoord k ((T.linearPart e).symm (x - e.val 0))

private def p1BaryLinear (j : Fin 3) : V →L[ℝ] ℝ :=
  ![-EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj 1,
    EuclideanSpace.proj 0, EuclideanSpace.proj 1] j

private theorem p1Bary_eq_linear_add (j : Fin 3) (x : V) :
    baryCoord j x = p1BaryLinear j x + (if j = 0 then 1 else 0) := by
  (fin_cases j <;> simp [baryCoord, p1BaryLinear, sub_apply, neg_apply]); ring

private def triangleP1ShapeLinear (e : T.elems) (j : Fin 3) : V →L[ℝ] ℝ :=
  (p1BaryLinear j).comp ((T.linearPart e).symm : V →L[ℝ] V)

private theorem triangleP1Shape_eq_linear_add (e : T.elems) (j : Fin 3) (x : V) :
    triangleP1Shape T e j x = triangleP1ShapeLinear T e j x +
      ((if j = 0 then 1 else 0 : ℝ) - triangleP1ShapeLinear T e j (e.val 0)) := by
  rw [triangleP1Shape, p1Bary_eq_linear_add]
  change triangleP1ShapeLinear T e j (x - e.val 0) + _ = _
  rw [map_sub]
  ring

private theorem triangleP1Shape_contDiff (e : T.elems) (j : Fin 3) :
    ContDiff ℝ 1 (triangleP1Shape T e j) := by
  rw [show triangleP1Shape T e j = _ from funext (triangleP1Shape_eq_linear_add T e j)]
  exact (triangleP1ShapeLinear T e j).contDiff.add contDiff_const

/-- The constant physical gradient of a barycentric basis function. -/
def triangleP1ShapeGradient (e : T.elems) (j : Fin 3) : V :=
  WithLp.toLp 2 (fun a => triangleP1ShapeLinear T e j (EuclideanSpace.single a 1))

private theorem shapeGradient_triangleP1 (e : T.elems) (j : Fin 3) (x : V) :
    shapeGradient (triangleP1Shape T e j) x = triangleP1ShapeGradient T e j := by
  rw [show triangleP1Shape T e j = _ from funext (triangleP1Shape_eq_linear_add T e j)]
  rw [shapeGradient, (ContinuousLinearMap.hasFDerivAt _).add_const _ |>.fderiv]
  rfl

private theorem triangleP1Shape_eq_mappedPolynomial (e : T.elems) (j : Fin 3) (x : V) :
    triangleP1Shape T e j x =
      triangleMappedPolynomial (e.val 0) (e.val 1) (e.val 2) (T.li e) (bary j) x := by
  let z := (T.linearPart e).symm (x - e.val 0)
  change baryCoord j z = evalBasis (basisFun (Fin 2) ℝ).toBasis (bary j) z
  simp only [evalBasis_basisFun]
  fin_cases j
  · change _ = eval (fun a => z a) (1 - ∑ a : Fin 2, X a)
    simp [baryCoord, Fin.sum_univ_two]
    ring
  · change _ = eval _ (X (0 : Fin 2))
    rw [eval_X]
    rfl
  · change _ = eval _ (X (1 : Fin 2))
    rw [eval_X]
    rfl

private theorem triangleP1Basis_onCell (e : T.elems) (j : Fin 3) :
    fn (p1Basis T (triangleGlobalNode T (conformingTriangleP1 T).node e j))
      =ᵐ[μG[T.Kopens e]] triangleP1Shape T e j := by
  refine ((T.fn_ae_eq_polySpaceRep 2
    (globalNodalBasis (conformingTriangleP1 T)
      (triangleGlobalNode T (conformingTriangleP1 T).node e j))).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset e) le_rfl))).trans ?_
  filter_upwards [ae_restrict_mem (T.Kopens e).isOpen.measurableSet] with x hx
  exact globalNodalBasis_on_incident_cell (conformingTriangleP1 T) e j (T.K_subset_closedK e hx)

private theorem triangleP1_volume_eq (e : T.elems) :
    volume.real (T.K e) = |(triangleJacobian (e.val 0) (e.val 1) (e.val 2)).det| / 2 := by
  have hn : volume (frontier (T.K e)) = 0 := volume_frontier_openTriangle _ _ _
  rw [frontier, (T.isOpen_K e).interior_eq, T.closure_K] at hn
  have he : volume.real (T.K e) = volume.real (T.closedK e) :=
    measureReal_congr (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.mpr (T.K_subset_closedK e)], hn⟩)
  rw [he, triangleJacobian_area _ _ _ (T.li e)]
  change volume.real (T.closedK e) = 2 * volume.real (T.closedK e) / 2
  ring

/-- **Equations (6.67) and (6.71)** of [elman2014finite]. On an affine
triangle the constant-wind diffusion and streamline terms use the area and
the constant gradients, and convection uses one third of that area. -/
theorem triangleP1StreamlineBlock_eq (e : T.elems) (ε δ : ℝ) (w : V) (i j : Fin 3) :
    let a := volume.real (T.K e)
    let gi := triangleP1ShapeGradient T e i
    let gj := triangleP1ShapeGradient T e j
    streamlineNodalCellBlock (T.Kopens e) (triangleP1Shape T e) ε δ (fun _ => w) i j =
      (a * ε) * ⟪gj, gi⟫_ℝ + (a / 3) * ⟪w, gj⟫_ℝ +
        (a * δ) * (⟪w, gj⟫_ℝ * ⟪w, gi⟫_ℝ) := by
  intro a gi gj
  simp only [streamlineNodalCellBlock, Matrix.of_apply, shapeGradient_triangleP1,
    streamlineCellDensity]
  let d : ℝ := ε * ⟪gj, gi⟫_ℝ
  let c : ℝ := ⟪w, gj⟫_ℝ
  let s : ℝ := δ * (⟪w, gj⟫_ℝ * ⟪w, gi⟫_ℝ)
  change (∫ x in T.K e, d + c * triangleP1Shape T e i x + s) = _
  have hI {f : V → ℝ} (hf : Continuous f) : IntegrableOn f (T.K e) :=
    (hf.continuousOn.integrableOn_compact (T.isCompact_closedK e)).mono_set (T.K_subset_closedK e)
  have hc : IntegrableOn (fun x => c * triangleP1Shape T e i x) (T.K e) :=
    hI (continuous_const.mul (triangleP1Shape_contDiff T e i).continuous)
  have hI' : (∫ x in T.K e, triangleP1Shape T e i x) = a / 3 := by
    simp_rw [triangleP1Shape_eq_mappedPolynomial]
    change (∫ x in openTriangle (e.val 0) (e.val 1) (e.val 2), _) = _
    rw [triangleP1_hat_integral]
    dsimp only [a]
    rw [triangleP1_volume_eq T e]
    ring
  have hd : IntegrableOn (fun _ => d) (T.K e) := hI continuous_const
  have hdc : IntegrableOn (fun x => d + c * triangleP1Shape T e i x) (T.K e) := hd.add hc
  have hs : IntegrableOn (fun _ => s) (T.K e) := hI continuous_const
  rw [integral_add hdc hs, integral_add hd hc, integral_const_mul c,
    hI', setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  dsimp only [a, d, c, s]
  ring

/-- The conforming physical triangular $P_1$ matrix is the scatter sum of
the affine cell matrices for convection, diffusion and streamline diffusion. -/
theorem triangularP1_streamlineDiffusion_assembly (ε : ℝ) (w : Lp V ⊤ μG[Ω])
    (δ : T.elems → ℝ) :
    streamlineDiffusionMatrix ε w δ (restrictWindDerivative T.Kopens T.Kopens_le w) (p1Basis T) =
      ∑ e, connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e) *
        streamlineNodalCellBlock (T.Kopens e) (triangleP1Shape T e) ε (δ e) w *
        (connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e))ᵀ := by
  exact streamlineNodalCellBlock_assembly T.Kopens T.Kopens_le T.pairwise_disjoint_K
    T.ae_eq_iUnion_K (p1Basis T) _ (triangleGlobalNode_injective (conformingTriangleP1 T))
    (triangleP1Shape T) (fun e j => (triangleP1Shape_contDiff T e j).contDiffOn)
    (triangleP1Basis_onCell T)
    (fun e i hi => globalNodalBasis_ae_eq_zero_on_cell (conformingTriangleP1 T) i e hi)
    ε w δ

/-- The physical triangular matrix with prescribed nodes removed is the
free-row and free-column submatrix of the assembled nodal operator. -/
theorem triangularP1_streamlineDiffusion_free_assembly {J : Type*} (ip : J ↪ p1Node T)
    (ε : ℝ) (w : Lp V ⊤ μG[Ω]) (δ : T.elems → ℝ) :
    streamlineDiffusionMatrix ε w δ (restrictWindDerivative T.Kopens T.Kopens_le w)
      (fun i => p1Basis T (ip i)) =
      (∑ e, connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e) *
        streamlineNodalCellBlock (T.Kopens e) (triangleP1Shape T e) ε (δ e) w *
        (connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e))ᵀ
      ).submatrix ip ip := by
  rw [← triangularP1_streamlineDiffusion_assembly T]
  ext i j
  simp only [streamlineDiffusionMatrix, Matrix.submatrix_apply, Matrix.add_apply,
    convectionDiffusionMatrix, SesqForm.gramMatrix_apply, streamlineDiffusionStabilization,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply]

end
end ElmanSilvesterWathen.Chapter06

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem triangleP1_axisLegs {Ω : Opens V} (T : Triangulation Ω) (e : T.elems)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hx : e.val 1 - e.val 0 = ℓ • EuclideanSpace.single 0 1)
    (hy : e.val 2 - e.val 0 = ℓ • EuclideanSpace.single 1 1) :
    volume.real (T.K e) = ℓ ^ 2 / 2 ∧
      ∀ (j : Fin 3) (a : Fin 2), triangleP1ShapeGradient T e j a =
        p1BaryLinear j (EuclideanSpace.single a 1) / ℓ := by
  constructor
  · have hx₀ := congrArg (fun v : V => v 0) hx
    have hx₁ := congrArg (fun v : V => v 1) hx
    have hy₀ := congrArg (fun v : V => v 0) hy
    have hy₁ := congrArg (fun v : V => v 1) hy
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_true, Fin.zero_ne_one, one_ne_zero, ite_false, mul_one, mul_zero]
      at hx₀ hx₁ hy₀ hy₁
    rw [triangleP1_volume_eq T e, triangleJacobian_det, hx₀, hx₁, hy₀, hy₁,
      zero_mul, sub_zero, ← pow_two, abs_of_nonneg (sq_nonneg ℓ)]
  · intro j a
    let L := T.linearPart e
    have hF (k : Fin 2) : L (EuclideanSpace.single k 1) = ℓ • EuclideanSpace.single k 1 := by
      fin_cases k
      · have h : referenceTriangleVertex (1 : Fin 3) = (EuclideanSpace.single 0 1 : V) := by
          ext k
          fin_cases k <;> simp [referenceTriangleVertex]
        change L (EuclideanSpace.single 0 1) = ℓ • EuclideanSpace.single 0 1
        rw [← hx, ← h, eq_sub_iff_add_eq]
        exact T.affine_referenceTriangleVertex e 1
      · have h : referenceTriangleVertex (2 : Fin 3) = (EuclideanSpace.single 1 1 : V) := by
          ext k
          fin_cases k <;> simp [referenceTriangleVertex]
        change L (EuclideanSpace.single 1 1) = ℓ • EuclideanSpace.single 1 1
        rw [← hy, ← h, eq_sub_iff_add_eq]
        exact T.affine_referenceTriangleVertex e 2
    have hI : L.symm (EuclideanSpace.single a 1) = ℓ⁻¹ • EuclideanSpace.single a 1 := by
      apply L.injective
      rw [L.apply_symm_apply, map_smul, hF a, smul_smul, inv_mul_cancel₀ hℓ, one_smul]
    change p1BaryLinear j (L.symm (EuclideanSpace.single a 1)) = _
    rw [hI, map_smul, smul_eq_mul, div_eq_inv_mul]

/-- On a right triangle with equal signed axis legs, the area is half their
squared length and the barycentric gradients scale by the inverse signed leg. -/
theorem triangleP1_area_gradient_axisLegs {Ω : Opens V} (T : Triangulation Ω) (e : T.elems)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hx : e.val 1 - e.val 0 = ℓ • EuclideanSpace.single 0 1)
    (hy : e.val 2 - e.val 0 = ℓ • EuclideanSpace.single 1 1) :
    volume.real (T.K e) = ℓ ^ 2 / 2 ∧
      ∀ j : Fin 3, triangleP1ShapeGradient T e j =
        ℓ⁻¹ • (![WithLp.toLp 2 ![-1, -1], EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1] : Fin 3 → V) j := by
  obtain ⟨ha, hg⟩ := triangleP1_axisLegs T e hℓ hx hy
  refine ⟨ha, fun j => ?_⟩
  ext k
  rw [hg, PiLp.smul_apply]
  fin_cases j <;> fin_cases k <;>
    norm_num [p1BaryLinear, EuclideanSpace.coe_proj, sub_apply, neg_apply, PiLp.single_apply,
      div_eq_mul_inv]

end
end ElmanSilvesterWathen.Chapter06

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μG[" Ω "]" => volume.restrict (Ω : Set V)

private def localPatchSign (t : Fin 6) : ℝ := (![1, 1, -1, 1, -1, -1] : Fin 6 → ℝ) t

private def localPatchGradient (t : Fin 6) (p : Fin 3 × Fin 3) (d : Fin 2) : ℝ :=
  localPatchSign t *
    (if p = p1TrianglePatchVertices t 0 then -1
      else if p = p1TrianglePatchVertices t (if d = 0 then 1 else 2) then 1 else 0)

/-- Place the reference patch grid around the central physical node. -/
def triangularPatchPoint (h : ℝ) (z : V) (p : Fin 3 × Fin 3) : V :=
  WithLp.toLp 2 ![z 0 + h * (((p.1 : ℕ) : ℝ) - 1),
    z 1 + h * (((p.2 : ℕ) : ℝ) - 1)]

private theorem triangularPatchPoint_injective {h : ℝ} (hh : 0 < h) (z : V) :
    Function.Injective (triangularPatchPoint h z) := by
  intro p q he
  have hx := congrArg (fun a : V => a 0) he
  have hy := congrArg (fun a : V => a 1) he
  change z 0 + h * (((p.1 : ℕ) : ℝ) - 1) =
      z 0 + h * (((q.1 : ℕ) : ℝ) - 1) at hx
  change z 1 + h * (((p.2 : ℕ) : ℝ) - 1) =
      z 1 + h * (((q.2 : ℕ) : ℝ) - 1) at hy
  apply Prod.ext
  · have hx' := (mul_left_cancel₀ hh.ne'
      (add_left_cancel hx) : ((p.1 : ℕ) : ℝ) - 1 = ((q.1 : ℕ) : ℝ) - 1)
    have hval : ((p.1 : ℕ) : ℝ) = ((q.1 : ℕ) : ℝ) := by linarith only [hx']
    exact Fin.ext (by exact_mod_cast hval)
  · have hy' := (mul_left_cancel₀ hh.ne'
      (add_left_cancel hy) : ((p.2 : ℕ) : ℝ) - 1 = ((q.2 : ℕ) : ℝ) - 1)
    have hval : ((p.2 : ℕ) : ℝ) = ((q.2 : ℕ) : ℝ) := by linarith only [hy']
    exact Fin.ext (by exact_mod_cast hval)

/-- A fitted six-element neighborhood of the central vertex in Figure 6.15.
The vertex field records the physical placements of the labelled cells. -/
structure FittedP1TrianglePatch {Ω : Opens V} (T : Triangulation Ω) (h : ℝ) (z : V) where
  cell : Fin 6 ↪ T.elems
  vertex_eq : ∀ t k, (cell t).val k = triangularPatchPoint h z (p1TrianglePatchVertices t k)
  incident : ∀ e : T.elems, (∃ k, e.val k = z) → e ∈ Set.range cell

private theorem triangularPatchPoint_center (h : ℝ) (z : V) :
    triangularPatchPoint h z (1, 1) = z := by
  ext a
  fin_cases a <;> norm_num [triangularPatchPoint]

private theorem p1TrianglePatch_center_slot (t : Fin 6) :
    p1TrianglePatchVertices t (![0, 1, 2, 2, 1, 0] t) = (1, 1) := by
  fin_cases t <;> rfl

private theorem patchLeg_difference (h : ℝ) (z : V) (t : Fin 6) :
    let v := fun k => triangularPatchPoint h z (p1TrianglePatchVertices t k)
    v 1 - v 0 = (localPatchSign t * h) • EuclideanSpace.single 0 1 ∧
      v 2 - v 0 = (localPatchSign t * h) • EuclideanSpace.single 1 1 := by
  intro v
  fin_cases t <;> constructor <;> ext a <;> fin_cases a <;>
    norm_num [v, triangularPatchPoint, p1TrianglePatchVertices, localPatchSign, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.single_apply]

private theorem patchSign_sq (t : Fin 6) : localPatchSign t ^ 2 = 1 := by
  fin_cases t <;> norm_num [localPatchSign]

private theorem localPatchGradient_incident (t : Fin 6) (k : Fin 3) (a : Fin 2) :
    localPatchGradient t (p1TrianglePatchVertices t k) a =
      localPatchSign t * p1BaryLinear k (EuclideanSpace.single a 1) := by
  fin_cases t <;> fin_cases k <;> fin_cases a <;>
    norm_num [localPatchGradient, p1TrianglePatchVertices, p1BaryLinear,
      PiLp.single_apply, EuclideanSpace.coe_proj, sub_apply, neg_apply, Prod.ext_iff]

set_option maxHeartbeats 1200000 in
-- Resolve the affine geometry of the signed legs and the scaled local gradients.
private theorem FittedP1TrianglePatch.gradient_eq {Ω : Opens V} {T : Triangulation Ω}
    {h : ℝ} {z : V} (P : FittedP1TrianglePatch T h z) (hh : 0 < h) (t : Fin 6) :
    volume.real (T.K (P.cell t)) = h ^ 2 / 2 ∧
      ∀ (k : Fin 3) (a : Fin 2), triangleP1ShapeGradient T (P.cell t) k a =
        localPatchGradient t (p1TrianglePatchVertices t k) a / h := by
  have hsign : localPatchSign t ≠ 0 := by
    intro he
    simpa [he] using patchSign_sq t
  have hlegs := patchLeg_difference h z t
  dsimp only at hlegs
  have h := triangleP1_axisLegs T (P.cell t) (mul_ne_zero hsign hh.ne')
    (by simpa only [P.vertex_eq] using hlegs.1)
    (by simpa only [P.vertex_eq] using hlegs.2)
  constructor
  · rw [h.1, mul_pow, patchSign_sq, one_mul]
  · intro k a
    rw [h.2, localPatchGradient_incident]
    have hσ := patchSign_sq t
    field_simp [hsign, hh.ne']
    simp only [hσ, mul_one]

private theorem p1GlobalNode_val {Ω : Opens V} (T : Triangulation Ω)
    (e : T.elems) (j : Fin 3) :
    (triangleGlobalNode T (conformingTriangleP1 T).node e j).val = e.val j := by
  exact T.affine_referenceTriangleVertex e j

end
end ElmanSilvesterWathen.Chapter06

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "μG[" Ω "]" => volume.restrict (Ω : Set V)

private def p1PatchCellCoefficient (h ε δ : ℝ) (w : V) (t : Fin 6)
    (p : Fin 3 × Fin 3) : ℝ :=
  let g := localPatchGradient t p
  let b := localPatchGradient t (1, 1)
  (ε / 2) * (g 0 * b 0 + g 1 * b 1) + (h / 6) * (w 0 * g 0 + w 1 * g 1) +
    (δ / 2) * (w 0 * g 0 + w 1 * g 1) * (w 0 * b 0 + w 1 * b 1)

private theorem FittedP1TrianglePatch.cellCoefficient_eq {Ω : Opens V} {T : Triangulation Ω}
    {h : ℝ} {z : V} (P : FittedP1TrianglePatch T h z) (hh : 0 < h)
    (ε δ : ℝ) (w : V) (t : Fin 6) (i j : Fin 3)
    (hi : p1TrianglePatchVertices t i = (1, 1)) :
    streamlineNodalCellBlock (T.Kopens (P.cell t)) (triangleP1Shape T (P.cell t))
      ε δ (fun _ => w) i j =
      p1PatchCellCoefficient h ε δ w t (p1TrianglePatchVertices t j) := by
  have hg := P.gradient_eq hh t
  rw [triangleP1StreamlineBlock_eq]
  simp only [hg.1, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    hg.2, hi, Fin.sum_univ_two, p1PatchCellCoefficient]
  field_simp [hh.ne']
  ring

private theorem p1PatchCellCoefficient_eq_zero (h ε δ : ℝ) (w : V) (t : Fin 6)
    (p : Fin 3 × Fin 3) (hp : ∀ j, p ≠ p1TrianglePatchVertices t j) :
    p1PatchCellCoefficient h ε δ w t p = 0 := by
  have h (a : Fin 2) : localPatchGradient t p a = 0 := by
    simp only [localPatchGradient, hp, ite_false, mul_zero]
  simp [p1PatchCellCoefficient, h]

set_option maxHeartbeats 2000000 in
-- Sum the physical cell blocks over exactly the six triangles incident with the test node.
/-- **Figure 6.15** of [elman2014finite]. The physical weak matrix entry in a
fitted interior patch is the printed triangular diffusion, convection, and
streamline coefficient. Wind and streamline weights are constant on the patch. -/
theorem FittedP1TrianglePatch.streamlineMatrix_apply {Ω : Opens V} {T : Triangulation Ω}
    {h : ℝ} {z : V} (P : FittedP1TrianglePatch T h z) (hh : 0 < h)
    (ε δ : ℝ) (w : V) (W : Lp V ⊤ μG[Ω])
    (hW : (W : V → V) =ᵐ[μG[Ω]] fun _ => w)
    (i j : p1Node T) (hi : i.val = z) (p : Fin 3 × Fin 3)
    (hj : j.val = triangularPatchPoint h z p) :
    streamlineDiffusionMatrix ε W (fun _ => δ) (restrictWindDerivative T.Kopens T.Kopens_le W)
      (p1Basis T) i j = p1ConvectionDiffusionMolecule h ε (w 0) (w 1) δ p.1 p.2 := by
  classical
  rw [triangularP1_streamlineDiffusion_assembly, Matrix.sum_apply]
  let ip : T.elems → Fin 3 → p1Node T := triangleGlobalNode T (conformingTriangleP1 T).node
  let B (e : T.elems) :=
    streamlineNodalCellBlock (T.Kopens e) (triangleP1Shape T e) ε δ W
  let S (e : T.elems) : Matrix (p1Node T) (Fin 3) ℝ := connectivity (ip e)
  let A (e : T.elems) : Matrix (p1Node T) (p1Node T) ℝ := S e * B e * (S e)ᵀ
  let block (e : T.elems) : ℝ := A e i j
  unfold p1ConvectionDiffusionMolecule
  change ∑ e, block e = ∑ t : Fin 6, p1PatchCellCoefficient h ε δ w t p
  let cells := Finset.univ.map P.cell
  have houtside (e : T.elems) (he : e ∉ cells) : block e = 0 := by
    have hn (k : Fin 3) : i ≠ ip e k := by
      intro hnode
      have hval : e.val k = z := (p1GlobalNode_val T e k).symm.trans
        ((congrArg Subtype.val hnode).symm.trans hi)
      rcases P.incident e ⟨k, hval⟩ with ⟨t, rfl⟩
      exact he (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    simp only [block, A, S, Matrix.mul_apply, transpose_apply, connectivity_apply,
      hn, ite_false, zero_mul, Finset.sum_const_zero]
  rw [← Finset.sum_subset (Finset.subset_univ cells) (fun e _ he => houtside e he)]
  dsimp only [cells]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  let a : Fin 3 := ![0, 1, 2, 2, 1, 0] t
  have ha : p1TrianglePatchVertices t a = (1, 1) := p1TrianglePatch_center_slot t
  have hie : i = ip (P.cell t) a := by
    apply Subtype.ext
    rw [hi, show (ip (P.cell t) a).val = (P.cell t).val a from p1GlobalNode_val _ _ _,
      P.vertex_eq, ha, triangularPatchPoint_center]
  have hloc : B (P.cell t) =
      streamlineNodalCellBlock (T.Kopens (P.cell t)) (triangleP1Shape T (P.cell t))
        ε δ (fun _ => w) := by
    ext u v
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (T.Kopens_le (P.cell t)) le_rfl) hW] with x hx
    simp only [hx]
  have hinj : Function.Injective (ip (P.cell t)) :=
    triangleGlobalNode_injective (conformingTriangleP1 T) (P.cell t)
  by_cases htrial : ∃ b, p1TrianglePatchVertices t b = p
  · obtain ⟨b, hb⟩ := htrial
    have hje : j = ip (P.cell t) b := by
      apply Subtype.ext
      rw [hj, show (ip (P.cell t) b).val = (P.cell t).val b from p1GlobalNode_val _ _ _,
        P.vertex_eq, hb]
    simp only [block, A, S, hie, hje, Matrix.mul_apply, transpose_apply, connectivity_apply,
      hinj.eq_iff, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hloc, P.cellCoefficient_eq hh ε δ w t a b ha, hb]
  · have hn (b : Fin 3) : j ≠ ip (P.cell t) b := by
      intro hnode
      have he : triangularPatchPoint h z p =
          triangularPatchPoint h z (p1TrianglePatchVertices t b) := by
        have hv : (ip (P.cell t) b).val = (P.cell t).val b := p1GlobalNode_val _ _ _
        rw [← hj, hnode, hv, P.vertex_eq]
      exact htrial ⟨b, ((triangularPatchPoint_injective hh z) he).symm⟩
    rw [p1PatchCellCoefficient_eq_zero h ε δ w t p (fun b hb => htrial ⟨b, hb.symm⟩)]
    simp only [block, A, S, Matrix.mul_apply, transpose_apply, connectivity_apply,
      hn, ite_false, mul_zero, Finset.sum_const_zero]

end
end ElmanSilvesterWathen.Chapter06
