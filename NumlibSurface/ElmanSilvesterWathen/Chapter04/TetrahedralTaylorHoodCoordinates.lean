/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TetrahedralPressureMass

/-!
# Physical coefficient spaces for tetrahedral Taylor–Hood

The pressure coefficients are all physical vertex values. A velocity
coefficient names one component and a free quadratic node. The resulting
pressure block is exactly the tetrahedral volume mass matrix of
Remark 4.4 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood

open Approximation.SimplexLagrange Chapter01 Chapter03 EuclideanSpace Filter Matrix MeasureTheory
  Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "μ" => volume.restrict (Ω : Set V)

/-- Pressure coefficients are indexed by all fitted tetrahedral vertices. -/
abbrev PressureNode := (M.nodes (p1Node (d := 3)) : Type)

/-- Velocity coefficients are indexed by a component and a free quadratic node. -/
abbrev VelocityNode := Fin 3 × (M.freeNodes (p2Node (d := 3)) : Type)

local notation "N" => M.nodes (p1Node (d := 3))
local notation "W" => VelocityNode M
local notation "N₂" => (M.freeNodes (p2Node (d := 3)) : Type)

variable [Finite I]

/-- The physical pressure node set has a finite enumeration. -/
instance pressureNodeFintype : Fintype N :=
  (Set.finite_range fun ia : I × Fin 4 =>
    M.linear ia.1 (WithLp.toLp 2 (p1Node ia.2)) + M.origin ia.1).fintype

/-- The homogeneous velocity coefficient indices have a finite enumeration. -/
instance velocityNodeFintype : Fintype W := by
  let _ : Fintype N₂ := (M.finite_freeNodes (p2Node (d := 3))).fintype
  change Fintype (Fin 3 × N₂)
  infer_instance

private def pressureFunctionL : (N → ℝ) →ₗ[ℝ] (V → ℝ) :=
  M.p1InterpolateL.comp (PoissonTetrahedralMesh.tetraNodalDataL N)

private theorem pressureFunction_memLp (a : N → ℝ) : MemLp (pressureFunctionL M a) 2 μ :=
  (M.p1Interpolate_memSobolev (PoissonTetrahedralMesh.tetraNodalDataL N a) 2).memLp

/-- Realize the physical continuous affine nodal interpolant in volume $L^2$. -/
def pressureExpansion : (N → ℝ) →ₗ[ℝ] StokesPressure Ω where
  toFun a := (pressureFunction_memLp M a).toLp (pressureFunctionL M a)
  map_add' a b := by
    have he := EventuallyEq.of_eq (l := ae μ) (map_add (pressureFunctionL M) a b)
    exact ((pressureFunction_memLp M (a + b)).toLp_congr
      ((pressureFunction_memLp M a).add (pressureFunction_memLp M b)) he).trans
      ((pressureFunction_memLp M a).toLp_add (pressureFunction_memLp M b))
  map_smul' t a := by
    have he := EventuallyEq.of_eq (l := ae μ) (map_smul (pressureFunctionL M) t a)
    exact ((pressureFunction_memLp M (t • a)).toLp_congr
      ((pressureFunction_memLp M a).const_smul t) he).trans
      (MemLp.toLp_const_smul t (pressureFunction_memLp M a))

/-- The volume pressure expansion has the fitted affine interpolant as its
almost-everywhere representative. -/
theorem pressureExpansion_ae (a : N → ℝ) :
    (pressureExpansion M a : V → ℝ) =ᵐ[μ]
      M.p1Interpolate (PoissonTetrahedralMesh.tetraNodalDataL N a) :=
  (pressureFunction_memLp M a).coeFn_toLp

private theorem pressureExpansion_injective : Function.Injective (pressureExpansion M) := by
  intro a b hab
  have hB := pressureExpansion_ae M b
  rw [← hab] at hB
  have he := (pressureExpansion_ae M a).symm.trans hB
  have hcon := M.p1Interpolate_continuousOn (PoissonTetrahedralMesh.tetraNodalDataL N a)
  have hc := hcon.eqOn_closure_of_ae_eq Ω.isOpen (M.p1Interpolate_continuousOn _) he
  funext x
  have hmem := M.nodes_subset_closure p1Node_mem x.property
  have hx := hc hmem
  rw [M.p1Interpolate_node_value _ x.property, M.p1Interpolate_node_value _ x.property,
    PoissonTetrahedralMesh.tetraNodalDataL_at N a x,
    PoissonTetrahedralMesh.tetraNodalDataL_at N b x] at hx
  exact hx

omit [Finite I] in
private theorem p1Interpolate_eqOn_of_node_values (f g : V → ℝ)
    (h : ∀ a : N, f a = g a) :
    EqOn (M.p1Interpolate f) (M.p1Interpolate g) (closure (Ω : Set V)) := by
  intro x hx
  rw [M.partition.closure_eq] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [M.p1Interpolate_eqOn f i hi, M.p1Interpolate_eqOn g i hi]
  unfold poissonTetrahedronP1Interpolate poissonTetrahedronNodalInterpolate
  apply Finset.sum_congr rfl
  intro a _
  let φ := MvPolynomial.eval (fun j => (M.linear i).symm (x - M.origin i) j) (bary a)
  let t := TetrahedralPressure.node M i a
  change φ • f (t : V) = φ • g (t : V)
  rw [h t]

/-- The full ungauged pressure space of the physical tetrahedral pair. -/
def pressureSpace : Submodule ℝ (StokesPressure Ω) := LinearMap.range (pressureExpansion M)

local notation "Q" => pressureSpace M
local notation "X" => stokesTetrahedronP2Velocity M

/-- The pressure space is precisely the volume realization of the continuous
piecewise affine nodal interpolants. -/
theorem mem_pressureSpace_iff (p : StokesPressure Ω) :
    p ∈ Q ↔ ∃ g : V → ℝ, (p : V → ℝ) =ᵐ[μ] M.p1Interpolate g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, pressureExpansion_ae M a⟩
  · rintro ⟨g, hg⟩
    let a : N → ℝ := fun x => g x.val
    refine ⟨a, Lp.ext ?_⟩
    refine (pressureExpansion_ae M a).trans (Filter.EventuallyEq.trans ?_ hg.symm)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact p1Interpolate_eqOn_of_node_values M _ _
      (fun y => PoissonTetrahedralMesh.tetraNodalDataL_at N a y) (subset_closure hx)

private def pressureEquiv : (N → ℝ) ≃ₗ[ℝ] Q :=
  LinearEquiv.ofInjective (pressureExpansion M) (pressureExpansion_injective M)

/-- The nodal coefficient basis of the full pressure space. -/
def pressureBasis : Basis N ℝ Q :=
  Basis.ofEquivFun (pressureEquiv M).symm

/-- Reconstructing a pressure coefficient vector agrees with volume
interpolation of those physical vertex values. -/
theorem pressureBasis_equivFun_symm (a : N → ℝ) :
    ((pressureBasis M).equivFun.symm a : StokesPressure Ω) = pressureExpansion M a := by
  rw [pressureBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  rfl

/-- The pressure basis is represented by the same physical hats as the
assembled tetrahedral pressure mass. -/
theorem pressureBasis_ae (a : N) :
    ((pressureBasis M a : StokesPressure Ω) : V → ℝ) =ᵐ[μ] TetrahedralPressure.hat M a := by
  classical
  rw [pressureBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  exact pressureExpansion_ae M (Pi.single a 1)

private theorem velocityExpansion_injective :
    Function.Injective (stokesTetrahedronP2VelocityExpansion M) := by
  intro a b h
  funext k
  apply M.p2FreeExpansion_injective
  apply Subtype.ext
  exact congrArg (fun v : StokesVelocity Ω => v k) h

private def velocityCurry : (W → ℝ) ≃ₗ[ℝ] (Fin 3 → N₂ → ℝ) where
  toFun a k x := a (k, x)
  invFun a ix := a ix.1 ix.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def velocityEquiv : (W → ℝ) ≃ₗ[ℝ] X :=
  (velocityCurry M).trans (LinearEquiv.ofInjective (stokesTetrahedronP2VelocityExpansion M)
    (velocityExpansion_injective M))

/-- The basis of the actual homogeneous quadratic velocity space, with a
free physical node index in each component. -/
def velocityBasis : Basis W ℝ X :=
  Basis.ofEquivFun (velocityEquiv M).symm

/-- Reconstructing velocity coefficients uses the actual free quadratic
nodal expansion separately in each component. -/
theorem velocityBasis_equivFun_symm_component (a : W → ℝ) (k : Fin 3) :
    ((velocityBasis M).equivFun.symm a).val k =
      (M.p2FreeExpansion (fun x => a (k, x))).val := by
  rw [velocityBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  rfl

/-- The physical stiffness, signed divergence and full pressure mass formed
in the fitted tetrahedral Taylor–Hood bases. -/
def matrices : StokesMatrixForms W N :=
  stokesMatrixForms Ω (velocityBasis M) (pressureBasis M) 0

/-- The pressure block is the actual global tetrahedral pressure mass, hence
it has the existing element-scatter formula. -/
theorem pressureMass_eq : (matrices M).pressureMass = TetrahedralPressure.mass M := by
  ext a b
  change ⟪(pressureBasis M a : StokesPressure Ω), (pressureBasis M b : StokesPressure Ω)⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [pressureBasis_ae M a, pressureBasis_ae M b] with x ha hb
  rw [ha, hb]

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- The physical pressure represented by the all-ones coefficients is the
constant pressure one, including at the boundary nodes. -/
theorem pressureBasis_one :
    ((pressureBasis M).equivFun.symm (1 : N → ℝ) : StokesPressure Ω) =
      stokesConstantPressure Ω := by
  rw [pressureBasis_equivFun_symm]
  apply Lp.ext
  refine (pressureExpansion_ae M 1).trans ?_
  have hI := p1Interpolate_eqOn_of_node_values M
    (PoissonTetrahedralMesh.tetraNodalDataL N (1 : N → ℝ)) (fun _ => 1)
    (fun y => PoissonTetrahedralMesh.tetraNodalDataL_at N (1 : N → ℝ) y)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, (memLp_const (1 : ℝ)).coeFn_toLp]
    with x hx hc
  exact (hI (subset_closure hx)).trans ((M.p1Interpolate_const 1 (subset_closure hx)).trans hc.symm)

/-- A full pressure in the coefficient space with zero volume mean is a
pressure admitted by the physical tetrahedral Taylor–Hood stability theorem. -/
theorem isTaylorHoodPressure_of_meanZero (p : Q)
    (hp : p.val ∈ stokesMeanZeroPressure Ω) : IsTetrahedronTaylorHoodPressure M p.val :=
  ⟨hp, (mem_pressureSpace_iff M p.val).1 p.property⟩

end

end ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood
