/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-! # Mesh-uniform approximation on fitted rectangular Q₁ grids

Theorem 1.19 gives the homogeneous Galerkin gradient estimate on the assembled
rectangular space. Theorem 2.9 then gives the two-grid approximation property for
nested pairs with a common essential boundary condition and a fine mass bound.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

noncomputable section

universe u

local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

/-- A fitted axis-aligned rectangular mesh with the sides selected for
homogeneous Dirichlet data. -/
structure PoissonQ1MeshData (Ω : Opens (FlowSpace 2)) (I : Type*) where
  /-- The conforming rectangular mesh and its triangular refinement. -/
  mesh : PoissonRectangleQ1Mesh Ω I
  /-- The interior-edge condition used to construct the trace. -/
  interiorEdges : mesh.triangulation.InteriorEdgesSubset
  /-- The selected whole sides on which Dirichlet data are imposed. -/
  essentialSides : Finset (I × Fin 4)
  /-- Each selected side is a boundary edge of the refinement. -/
  boundarySides : mesh.AreBoundarySides essentialSides

variable {Ω : Opens (FlowSpace 2)}

/-- The physical trace on the selected essential sides. -/
noncomputable abbrev PoissonQ1MeshData.traceD {I : Type*} (D : PoissonQ1MeshData Ω I) :=
  poissonBoundaryTrace (D.mesh.triangulation.traceFamily D.interiorEdges)
    (D.mesh.essentialSides D.essentialSides)

/-- The assembled conforming rectangular Q₁ space with zero essential trace. -/
noncomputable abbrev PoissonQ1MeshData.free {I : Type*} (D : PoissonQ1MeshData Ω I) :
    Submodule ℝ H₁[Ω] :=
  D.mesh.q1TestSpace (D.mesh.triangulation.traceFamily D.interiorEdges) D.essentialSides

/-- Theorem 1.19 of [elman2014finite] gives the homogeneous first-order gradient
bound on fitted rectangular meshes. The constant is uniform in the domain and
the mesh, with the dependence on the common aspect-ratio bound `β` explicit.
Equality of trace kernels allows use of a fixed continuous essential trace on
every mesh. -/
theorem poissonGalerkinGradientEstimate_q1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Opens (FlowSpace 2)} {I : Type*} [Fintype I] [Nonempty I]
      (D : PoissonQ1MeshData Ω I) (_hExt : IsSobolevExtensionDomainAll 2 Ω)
      {σD σN : Measure (FlowSpace 2)}
      (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN),
      D.traceD.ker = traceD.ker →
      ∀ {β h : ℝ}, 0 ≤ β → 0 ≤ h → D.mesh.meshSize ≤ h →
      (∀ i, (D.mesh.cells i).aspect ≤ β) →
      poissonGalerkinGradientEstimate traceD traceN D.free h (K * β) := by
  obtain ⟨K, hK, hrate⟩ := theorem_1_19
  refine ⟨K, hK, fun {Ω I} _ _ D hExt {σD σN} traceD traceN hker {β h} hβ hh hsize
    haspect f u uh hu hg => ?_⟩
  have hweak : isWeakPoissonSolution Ω D.traceD traceN 0 0 f (poissonH2InEnergy u) := by
    refine ⟨(mem_poissonEssentialTraceSpaces Ω).2 ?_, fun v => ?_⟩
    · have hmem : poissonH2InEnergy u ∈ traceD.ker := (mem_poissonEssentialTraceSpaces Ω).1 hu.1
      change poissonH2InEnergy u ∈ D.traceD.ker
      rwa [hker]
    · have hv : (v : H₁[Ω]) ∈ traceD.ker := by
        rw [← hker]
        exact v.property
      exact hu.2 ⟨v, hv⟩
  have hLift : D.mesh.q1EssentialLift 0 = 0 := D.mesh.q1InterpLinear.map_zero
  have hgrad := hrate D.mesh D.interiorEdges D.essentialSides D.boundarySides hExt u 0
    continuousOn_const β hβ haspect traceN
    (Lp.coeFn_zero ℝ 2 _) hweak (hLift.symm ▸ hg)
  have hHess : Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
    have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hn, definition_1_8]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hKβ : 0 ≤ K * β := mul_nonneg hK hβ
  calc
    gradNorm (poissonH2InEnergy u - uh)
      ≤ K * β * D.mesh.meshSize * Real.sqrt (poissonHessianSq u) := hgrad
    _ ≤ K * β * h * Real.sqrt (poissonHessianSq u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hKβ) (Real.sqrt_nonneg _)
    _ ≤ K * β * h * ‖u‖ := mul_le_mul_of_nonneg_left hHess (mul_nonneg hKβ hh)

/-- Weak solvability rules out a nonzero zero-energy function on the homogeneous
trace space by testing the solution with that function as its volume source. -/
private theorem poissonStiffness_posDef_of_weak_solvability
    {I : Type*} [Finite I] {S : Submodule ℝ H₁[Ω]} (basis : Module.Basis I ℝ S)
    {σD σN : Measure (FlowSpace 2)} {traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD}
    {traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN} (hS : S ≤ traceD.ker)
    (hsolve : ∀ f : poissonL2 Ω, ∃ u : H₁[Ω], isWeakPoissonSolution Ω traceD traceN 0 0 f u) :
    (poissonStiffness basis).PosDef := by
  let _ := Fintype.ofFinite I
  apply poissonStiffness_posDef basis
  intro v hv
  by_contra! hgrad
  have hz := le_antisymm hgrad (gradNorm_nonneg (v : H₁[Ω]))
  let f : poissonL2 Ω := poissonVolumeValue (v : H₁[Ω])
  obtain ⟨u, hu⟩ := hsolve f
  have he := hu.2 ⟨v, hS v.property⟩
  have hzero : Elliptic.dirichletForm Ω u v = 0 := by
    have hb := Elliptic.abs_dirichletForm_le Ω u v
    rw [hz, mul_zero] at hb
    exact abs_nonpos_iff.mp hb
  have hf : f = 0 := by
    rw [hzero, poissonWeakLoad_apply, inner_zero_left, add_zero] at he
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp he.symm
  have hinj : Function.Injective (poissonVolumeValue : H₁[Ω] → poissonL2 Ω) := fnL_injective
  exact hv (Subtype.ext (hinj (hf.trans poissonVolumeValue.map_zero.symm)))

/-- **Theorem 2.9** of [elman2014finite] for nested conforming rectangular Q₁
spaces. The fine and coarse spaces have the same homogeneous essential
condition and a common aspect-ratio bound. The fine and coarse mesh sizes
are at most `h` and `2 * h`, respectively. The quadratic fine mass bound and
the continuous H² regularity estimate yield (2.54), with transfer given by
the inclusion of the coarse Q₁ space into the fine Q₁ space. For a Galerkin
gradient coefficient $K\beta$, the approximation constant is $3K\beta C_\Omega / \sqrt c$. -/
theorem theorem_2_9_q1 {ι : Type*} {IF IC : ι → Type u} {I J : ι → Type*}
    [∀ i, Fintype (IF i)] [∀ i, Fintype (IC i)] [∀ i, Nonempty (IF i)] [∀ i, Nonempty (IC i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {σD σN : Measure (FlowSpace 2)}
    (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
    (hExt : IsSobolevExtensionDomainAll 2 Ω)
    (F : ∀ i, PoissonQ1MeshData Ω (IF i)) (C : ∀ i, PoissonQ1MeshData Ω (IC i))
    (fine : ∀ i, Module.Basis (I i) ℝ (F i).free)
    (coarse : ∀ i, Module.Basis (J i) ℝ (C i).free)
    (inc : ∀ i, (C i).free ≤ (F i).free)
    (hTraceF : ∀ i, (F i).traceD.ker = traceD.ker)
    (hTraceC : ∀ i, (C i).traceD.ker = traceD.ker)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (hSizeF : ∀ i, (F i).mesh.meshSize ≤ h i) (hSizeC : ∀ i, (C i).mesh.meshSize ≤ 2 * h i)
    {β c CΩ : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (hCΩ : 0 < CΩ)
    (hAspectF : ∀ i j, ((F i).mesh.cells j).aspect ≤ β)
    (hAspectC : ∀ i j, ((C i).mesh.cells j).aspect ≤ β)
    (hmass : ∀ i (a : I i → ℝ), c * (h i) ^ 2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (I i))‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix (fine i) *ᵥ a))
    (hreg : ∀ f : poissonL2 Ω, ∃ u : H₂[Ω],
      isWeakPoissonSolution Ω traceD traceN 0 0 f (poissonH2InEnergy u) ∧ ‖u‖ ≤ CΩ * ‖f‖) :
    ∃ K : ℝ, 0 ≤ K ∧
      poissonApproximationProperty (fun i => poissonStiffness (fine i))
        (fun i => poissonBasisProlongation (coarse i) (fine i) (Submodule.inclusion (inc i)))
        (fun _ => 1) (3 * (K * β) * CΩ / Real.sqrt c) := by
  obtain ⟨K, hK, hrate⟩ := poissonGalerkinGradientEstimate_q1
  have hsolve (f : poissonL2 Ω) :
      ∃ u : H₁[Ω], isWeakPoissonSolution Ω traceD traceN 0 0 f u := by
    obtain ⟨u, hu, _⟩ := hreg f
    exact ⟨poissonH2InEnergy u, hu⟩
  have hA (i : ι) : (poissonStiffness (fine i)).PosDef := by
    have hfree : (F i).free ≤ traceD.ker := by
      rw [← hTraceF i]
      exact inf_le_right
    exact poissonStiffness_posDef_of_weak_solvability (fine i) hfree hsolve
  have hgF (i : ι) : poissonGalerkinGradientEstimate traceD traceN (F i).free (h i) (K * β) :=
    hrate (F i) hExt traceD traceN (hTraceF i) hβ (hh i).le (hSizeF i) (hAspectF i)
  have hgC (i : ι) : poissonGalerkinGradientEstimate traceD traceN (C i).free (2 * h i) (K * β) :=
    hrate (C i) hExt traceD traceN (hTraceC i) (h := 2 * h i) hβ
      (mul_nonneg zero_le_two (hh i).le) (hSizeC i) (hAspectC i)
  exact ⟨K, hK, theorem_2_9 fine coarse inc traceD traceN h hh hc (mul_nonneg hK hβ) hCΩ
    hA hreg hgF hgC rfl hmass⟩

end

end ElmanSilvesterWathen.Chapter02
