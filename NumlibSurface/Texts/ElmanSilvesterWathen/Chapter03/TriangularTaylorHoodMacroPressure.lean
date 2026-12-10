/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure

/-!
# Elman, Silvester and Wathen, Chapter 3: Piecewise constant pressures on groups of triangles

This module accompanies Chapter 3 of [elman2014finite]. Give each triangle the constant of its
designated macroelement. The representation is in physical volume (L^2).
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "P[" Ω "]" => StokesPressure Ω

variable {Ω : Opens V} (T : Triangulation Ω) {M : Type*} (owner : T.elems → M)

private theorem finite_cell (i : T.elems) :
    IsFiniteMeasure (volume.restrict (T.K i)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (T.K_subset_closedK i)).trans_lt (T.isCompact_closedK i).measure_lt_top

private def cellIndicator (i : T.elems) : P[Ω] :=
  stokesCellConstantPressure (StokesElementPartition.ofTriangulation T) i (finite_cell T i)

private theorem cellIndicator_ae (i : T.elems) :
    (cellIndicator T i : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      (T.K i).indicator (fun _ => 1) := by
  unfold cellIndicator stokesCellConstantPressure
  exact stokesCellPressureExtension_ae _ _ _ _

/-- Give each triangle the constant of its designated macroelement. The
representation is in physical volume (L^2). -/
def stokesTriangleMacroExpansion : (M → ℝ) →ₗ[ℝ] P[Ω] :=
  ∑ i, (LinearMap.proj (owner i)).smulRight (cellIndicator T i)

/-- A macroelement constant expansion agrees with its assigned value in
the open triangle, almost everywhere for physical volume. -/
theorem stokesTriangleMacroExpansion_ae (c : M → ℝ) (i : T.elems) :
    (stokesTriangleMacroExpansion T owner c : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun _ => c (owner i) := by
  classical
  have he : stokesTriangleMacroExpansion T owner c = ∑ j, c (owner j) • cellIndicator T j := by
    simp [stokesTriangleMacroExpansion]
  let μ := volume.restrict (T.K i)
  let ν := volume.restrict (Ω : Set V)
  have hμ : μ ≤ ν := Measure.restrict_mono (T.K_subset i) le_rfl
  have hs (j : T.elems) : ((c (owner j) • cellIndicator T j : P[Ω]) : V → ℝ) =ᵐ[μ]
      fun x => c (owner j) * (T.K j).indicator (fun _ => (1 : ℝ)) x :=
    ((Lp.coeFn_smul (c (owner j)) (cellIndicator T j)).filter_mono (ae_mono hμ)).trans
      (((cellIndicator_ae T j).filter_mono (ae_mono hμ)).mono fun _ hx =>
        congrArg ((c (owner j)) * ·) hx)
  rw [he]
  filter_upwards [(Lp.coeFn_finsetSum Finset.univ
    (fun j => c (owner j) • cellIndicator T j)).filter_mono (ae_mono hμ),
    ae_all_iff.2 hs, ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hxs hi
  rw [hx, Finset.sum_apply]
  simp_rw [hxs]
  rw [Finset.sum_eq_single i]
  · simp [indicator_of_mem hi]
  · intro j _ hj
    rw [indicator_of_notMem (fun hm => Set.disjoint_left.mp (T.pairwise_disjoint_K hj.symm) hi hm)]
    simp
  · simp

/-- Pairing a macroelement-constant pressure against an $L^2$ field sums the
physical cell integrals weighted by the assigned constants. -/
theorem stokesTriangleMacroExpansion_inner (c : M → ℝ) (g : P[Ω]) :
    ⟪stokesTriangleMacroExpansion T owner c, g⟫_ℝ =
      ∑ i, c (owner i) * (∫ x in T.K i, g x) := by
  rw [L2.inner_eq_integral_mul,
    (StokesElementPartition.ofTriangulation T).integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ x in T.K i, stokesTriangleMacroExpansion T owner c x * g x) = _
  rw [integral_congr_ae ((stokesTriangleMacroExpansion_ae T owner c i).mono
    fun x hx => congrArg (· * g x) hx), integral_const_mul]

/-- The physical divergence pairing against a macroelement-constant pressure
uses only the integrated weak divergence on the open cells. -/
theorem stokesPressureForm_triangleMacroExpansion (c : M → ℝ) (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesTriangleMacroExpansion T owner c) u =
      ∑ i, c (owner i) * (∫ x in T.K i, stokesDivergence Ω u x) :=
  stokesTriangleMacroExpansion_inner T owner c (stokesDivergence Ω u)

/-- The real area of a macroelement is the sum of the areas of its open triangles. -/
def stokesTriangleMacroArea (m : M) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => owner i = m), volume.real (T.K i)

/-- The cell sum of a coefficient times the area groups by macroelement. -/
theorem stokesTriangle_sum_cellArea [Fintype M] (c : M → ℝ) :
    (∑ i, c (owner i) * volume.real (T.K i)) =
      ∑ m, c m * stokesTriangleMacroArea T owner m := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ owner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [stokesTriangleMacroArea, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- The squared physical pressure norm is the area-weighted sum of squared
macroelement coefficients. -/
theorem stokesTriangleMacroExpansion_norm_sq [Fintype M] (c : M → ℝ) :
    ‖stokesTriangleMacroExpansion T owner c‖ ^ 2 =
      ∑ m, c m ^ 2 * stokesTriangleMacroArea T owner m := by
  rw [← real_inner_self_eq_norm_sq, stokesTriangleMacroExpansion_inner]
  calc
    _ = ∑ i, c (owner i) ^ 2 * volume.real (T.K i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_congr_ae (stokesTriangleMacroExpansion_ae T owner c i),
        integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      ring
    _ = _ := stokesTriangle_sum_cellArea T owner (fun m => c m ^ 2)

/-- The physical subspace of constants on the specified macroelements. -/
def stokesTriangleMacroPressure : Submodule ℝ P[Ω] :=
  LinearMap.range (stokesTriangleMacroExpansion T owner)

instance [Finite M] : FiniteDimensional ℝ (stokesTriangleMacroPressure T owner) := by
  let := Fintype.ofFinite M
  exact LinearMap.finiteDimensional_range _

/-- Assigning one on every macroelement yields the constant-one pressure. -/
theorem stokesTriangleMacroExpansion_one [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    stokesTriangleMacroExpansion T owner (fun _ => 1) = stokesConstantPressure Ω := by
  apply Lp.ext
  let g : P[Ω] := stokesTriangleMacroExpansion T owner (fun _ => 1)
  let f : V → ℝ := g
  let k : V → ℝ := stokesConstantPressure Ω
  change f =ᵐ[volume.restrict (Ω : Set V)] k
  rw [(stokesTriangleAffinePartition T).volume_restrict_eq_sum]
  rw [← Measure.sum_fintype]
  apply Measure.ae_sum_iff.mpr
  intro i
  have hc := (memLp_const (μ := volume.restrict (Ω : Set V)) (p := 2) (1 : ℝ)).coeFn_toLp
  exact (stokesTriangleMacroExpansion_ae T owner (fun _ => 1) i).trans
    (hc.symm.filter_mono (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl)))

/-- The gauge on the physical macroelement constants is the vanishing
of the area-weighted sum of their coefficients. -/
theorem stokesTriangleMacroExpansion_mem_meanZero_iff [Fintype M]
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (c : M → ℝ) :
    stokesTriangleMacroExpansion T owner c ∈ stokesMeanZeroPressure Ω ↔
      (∑ m, c m * stokesTriangleMacroArea T owner m) = 0 := by
  rw [mem_stokesMeanZeroPressure_iff_inner, real_inner_comm,
    ← stokesTriangleMacroExpansion_one T owner, stokesTriangleMacroExpansion_inner,
    ← stokesTriangle_sum_cellArea]
  apply Iff.of_eq
  apply congrArg (fun t : ℝ => t = 0)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_congr_ae (stokesTriangleMacroExpansion_ae T owner (fun _ => 1) i),
    integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]

/-- The macroelement pressure space contains the constant on the whole domain. -/
theorem stokesConstantPressure_mem_triangleMacroPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    stokesConstantPressure Ω ∈ stokesTriangleMacroPressure T owner :=
  ⟨fun _ => 1, stokesTriangleMacroExpansion_one T owner⟩

/-- A mean-zero pressure constant on a single macroelement covering the whole mesh is zero. -/
theorem stokesTriangleMacroPressure_onePatch_eq_zero {owner : T.elems → Unit}
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] {p : P[Ω]}
    (hp : p ∈ stokesTriangleMacroPressure T owner) (hzero : p ∈ stokesMeanZeroPressure Ω) :
    p = 0 := by
  obtain ⟨c, hc⟩ := hp
  have he : c = c () • (fun _ => (1 : ℝ)) := by
    funext u
    cases u
    simp
  have hconst : p = c () • stokesConstantPressure Ω := calc
    _ = stokesTriangleMacroExpansion T owner c := hc.symm
    _ = stokesTriangleMacroExpansion T owner (c () • fun _ => 1) :=
      congrArg (stokesTriangleMacroExpansion T owner) he
    _ = _ := by rw [map_smul, stokesTriangleMacroExpansion_one]
  have hinner := (mem_stokesMeanZeroPressure_iff_inner Ω p).mp hzero
  have hnorm : ‖p‖ ^ 2 = 0 := calc
    _ = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
    _ = (c ()) * ⟪stokesConstantPressure Ω, p⟫_ℝ := by
      nth_rw 1 [hconst]
      rw [real_inner_smul_left]
    _ = 0 := by rw [hinner, mul_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hnorm))

/-- The orthogonal macroelement projection preserves the mean-zero gauge. -/
theorem stokesTriangleMacroPressure_project_meanZero [Finite M]
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (p : stokesMeanZeroPressure Ω) :
    (stokesTriangleMacroPressure T owner).starProjection p.val ∈ stokesMeanZeroPressure Ω := by
  let A := stokesTriangleMacroPressure T owner
  let one := stokesConstantPressure Ω
  have ho := A.starProjection_inner_eq_zero p.val one
    (stokesConstantPressure_mem_triangleMacroPressure T owner)
  have hp := (mem_stokesMeanZeroPressure_iff_inner Ω p.val).mp p.property
  apply (mem_stokesMeanZeroPressure_iff_inner Ω _).mpr
  change ⟪one, A.starProjection p.val⟫_ℝ = 0
  change ⟪p.val - A.starProjection p.val, one⟫_ℝ = 0 at ho
  have hp' : ⟪one, p.val⟫_ℝ = 0 := hp
  rw [inner_sub_left, real_inner_comm one p.val, hp', zero_sub, neg_eq_zero] at ho
  simpa only [real_inner_comm one (A.starProjection p.val)] using ho

end

end ElmanSilvesterWathen.Chapter03
