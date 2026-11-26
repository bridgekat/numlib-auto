/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodEdges

/-!
# Physical Taylor–Hood spaces and edge test reconstruction

The velocity consists of the three homogeneous conforming quadratic
expansions. The continuous affine pressure uses all physical vertex values,
including at the boundary. These spaces use the genuine Sobolev realizations
of the fitted mesh.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
local notation "H₀" => SobolevEuclideanZero 3 1 2
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "N₂" => M.freeNodes (p2Node (d := 3))
local notation "β(" i ", " a ")" => stokesTetrahedronPhysicalBarycentric M i a
local notation "Dβ(" i ", " a ")" => stokesTetrahedronPhysicalBarycentricDerivative M i a
local notation "node(" i ", " a ")" => stokesTetrahedronP2Node M i a

/-- The edge slots whose midpoint belongs to the actual free quadratic nodes. -/
def stokesTetrahedronFreeEdges (i : I) : Finset (Edge 3) :=
  (Finset.univ : Finset (Edge 3)).filter
    (fun e => @decide (node(i, Sum.inr e) ∈ N₂) (Classical.propDecidable _) = true)

/-- Membership in the local free-edge list is the physical free-node condition. -/
theorem mem_stokesTetrahedronFreeEdges {i : I} {e : Edge 3} :
    e ∈ stokesTetrahedronFreeEdges M i ↔ node(i, Sum.inr e) ∈ N₂ := by
  simp [stokesTetrahedronFreeEdges]

/-- The physical quadratic edge shape of the actual local nodal basis. -/
def stokesTetrahedronP2EdgeShape (i : I) (e : Edge 3) (x : V) : ℝ :=
  eval (fun k => (M.linear i).symm (x - M.origin i) k) (p2Shape (Sum.inr e))

/-- In physical coordinates the quadratic edge shape is four times the
product of its two endpoint barycentric coordinates. -/
theorem stokesTetrahedronP2EdgeShape_eq (i : I) (e : Edge 3) {a b : Fin 4} (hab : a ≠ b)
    (he : e.val = {a, b}) (x : V) :
    stokesTetrahedronP2EdgeShape M i e x = 4 * β(i, a) x * β(i, b) x := by
  simp [stokesTetrahedronP2EdgeShape, p2Shape, stokesTetrahedronPhysicalBarycentric, he,
    Finset.prod_pair hab, mul_assoc]

/-- The quadratic edge shape integrates to one fifth of the physical cell volume. -/
theorem stokesTetrahedronP2EdgeShape_integral (i : I) (e : Edge 3) :
    (∫ x in K(i), stokesTetrahedronP2EdgeShape M i e x) = volume.real K(i) / 5 := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.card
  simp_rw [stokesTetrahedronP2EdgeShape_eq M i e hab he, mul_assoc]
  rw [integral_const_mul, stokesTetrahedronBarycentric_pair_integral M i hab]
  ring

/-- The actual linear directional derivative of the affine pressure piece. -/
def stokesTetrahedronP1Derivative (p : V → ℝ) (i : I) : V →L[ℝ] ℝ :=
  ∑ r : Fin 4, p (v(i, r)) • Dβ(i, r)

local notation "Dp(" p ", " i ")" => stokesTetrahedronP1Derivative M p i

/-- The affine interpolant on the cell has the stated physical derivative. -/
theorem stokesTetrahedronP1Derivative_hasFDerivAt (p : V → ℝ) (i : I) (x : V) :
    HasFDerivAt (poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) p) (Dp(p, i)) x := by
  have h : HasFDerivAt (fun y => ∑ r : Fin 4, p (v(i, r)) * β(i, r) y) (Dp(p, i)) x :=
    HasFDerivAt.fun_sum fun r _ =>
      (stokesTetrahedronBarycentric_hasFDerivAt M i r x).const_mul (p (v(i, r)))
  convert h using 1
  funext y
  change (∑ r : Fin 4, β(i, r) y • p (v(i, r))) = _
  simp only [smul_eq_mul, mul_comm]

/-- A physical edge chord measures the same pressure difference on every
incident affine cell. -/
theorem stokesTetrahedronP1Derivative_chord (p : V → ℝ) (i : I) (a b : Fin 4) :
    Dp(p, i) (v(i, b) - v(i, a)) = p (v(i, b)) - p (v(i, a)) := by
  simp only [stokesTetrahedronP1Derivative, sum_apply, smul_apply, smul_eq_mul,
    stokesTetrahedronBarycentricDerivative_vertex_sub, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The affine derivative tests the symmetric edge coefficient by the
squared pressure difference, independently of endpoint ordering. -/
theorem stokesTetrahedronP1Derivative_edgeCoefficient (p : V → ℝ) (i : I) (e : Edge 3)
    {a b : Fin 4} (hab : a ≠ b) (he : e.val = {a, b}) :
    Dp(p, i) (stokesTetrahedronEdgeCoefficient M p i e) =
      (p (v(i, b)) - p (v(i, a))) ^ 2 := by
  rw [stokesTetrahedronEdgeCoefficient_eq M p i e hab he, map_smul, smul_eq_mul,
    stokesTetrahedronP1Derivative_chord, pow_two]

variable [Finite I]

/-- Three homogeneous conforming quadratic nodal expansions produce one
physical velocity. -/
def stokesTetrahedronP2VelocityExpansion : (Fin 3 → N₂ → ℝ) →ₗ[ℝ] StokesVelocity Ω where
  toFun a := WithLp.toLp 2 (fun k => (M.p2FreeExpansion (a k)).val)
  map_add' a b := by
    apply WithLp.ofLp_injective
    funext k
    exact congrArg Subtype.val (map_add M.p2FreeExpansion (a k) (b k))
  map_smul' t a := by
    apply WithLp.ofLp_injective
    funext k
    exact congrArg Subtype.val (map_smul M.p2FreeExpansion t (a k))

/-- The unenriched physical no-slip tetrahedral quadratic velocity space. -/
def stokesTetrahedronP2Velocity : Submodule ℝ (StokesVelocity Ω) :=
  LinearMap.range (stokesTetrahedronP2VelocityExpansion M)

/-- The velocity space consists of precisely the componentwise homogeneous
quadratic nodal expansions. -/
theorem mem_stokesTetrahedronP2Velocity_iff (u : StokesVelocity Ω) :
    u ∈ stokesTetrahedronP2Velocity M ↔
      ∃ a : Fin 3 → N₂ → ℝ, ∀ k, u k = (M.p2FreeExpansion (a k)).val := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ => rfl⟩
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    apply WithLp.ofLp_injective
    exact funext fun k => (h k).symm

/-- Every unenriched quadratic velocity has the exact homogeneous Sobolev
boundary condition. -/
theorem stokesTetrahedronP2Velocity_le_zeroBoundary :
    stokesTetrahedronP2Velocity M ≤ stokesZeroBoundaryVelocity Ω := by
  intro u hu
  obtain ⟨a, ha⟩ := (mem_stokesTetrahedronP2Velocity_iff M u).1 hu
  intro k
  rw [ha k]
  exact (M.p2FreeExpansion (a k)).property

/-- The actual globally conforming quadratic chord test. -/
def stokesTetrahedronChordTest (p : V → ℝ) : stokesTetrahedronP2Velocity M :=
  ⟨stokesTetrahedronP2VelocityExpansion M (fun k x => stokesTetrahedronChordData M p x.val k),
    LinearMap.mem_range_self _ _⟩

/-- The polynomial of the chord test on a cell uses only its free edges. -/
def stokesTetrahedronCellChord (p : V → ℝ) (i : I) (x : V) : V :=
  ∑ e ∈ stokesTetrahedronFreeEdges M i,
    stokesTetrahedronP2EdgeShape M i e x • stokesTetrahedronEdgeCoefficient M p i e

/-- The homogeneous quadratic expansion has the prescribed polynomial on
the physical cell in each component. -/
theorem stokesTetrahedronChordTest_ae (p : V → ℝ) (i : I) (k : Fin 3) :
    fn ((stokesTetrahedronChordTest M p).val k) =ᵐ[volume.restrict K(i)]
      fun x => stokesTetrahedronCellChord M p i x k := by
  classical
  let a (x : N₂) := stokesTetrahedronChordData M p x.val k
  let data := PoissonTetrahedralMesh.tetraNodalDataL N₂ a
  have h : fn (M.p2FreeExpansion a).val =ᵐ[volume.restrict (Ω : Set V)]
      M.p2Interpolate data := M.p2FreeExpansion_ae_eq a
  change fn (M.p2FreeExpansion a).val =ᵐ[volume.restrict K(i)] _
  have hμ : volume.restrict K(i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hμ h) ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  rw [M.p2Interpolate_eqOn data i (subset_closure hx)]
  change (∑ q : P2Index 3,
    eval (fun j => (M.linear i).symm (x - M.origin i) j) (p2Shape q) • data (node(i, q))) = _
  rw [Fintype.sum_sum_type]
  have hz (r : Fin 4) : data (node(i, Sum.inl r)) = 0 := by
    by_cases hf : node(i, Sum.inl r) ∈ N₂
    · rw [show data (node(i, Sum.inl r)) = a ⟨_, hf⟩ from
          PoissonTetrahedralMesh.tetraNodalDataL_at N₂ a ⟨_, hf⟩]
      simp [a, stokesTetrahedronChordData_vertex]
    · simp [data, PoissonTetrahedralMesh.tetraNodalDataL, hf]
  simp only [hz, smul_zero, Finset.sum_const_zero, zero_add]
  unfold stokesTetrahedronCellChord stokesTetrahedronFreeEdges
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : node(i, Sum.inr e) ∈ N₂
  · rw [show data (node(i, Sum.inr e)) = a ⟨_, he⟩ from
        PoissonTetrahedralMesh.tetraNodalDataL_at N₂ a ⟨_, he⟩]
    simp [a, stokesTetrahedronChordData_midpoint, stokesTetrahedronP2EdgeShape, he,
      PiLp.smul_apply]
  · simp [data, PoissonTetrahedralMesh.tetraNodalDataL, he]

/-- The physical continuous affine pressures, with the global mean-zero gauge. -/
def IsTetrahedronTaylorHoodPressure (q : StokesPressure Ω) : Prop := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  exact q ∈ stokesMeanZeroPressure Ω ∧
    ∃ p : V → ℝ, (q : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p

/-- Nodal affine pressure data have a global Sobolev realization. -/
theorem exists_stokesTetrahedronP1Pressure (p : V → ℝ) :
    ∃ w : H Ω, fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p :=
  ((M.p1Interpolate_memSobolev p 2).memSobolevMultiIndex
    (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex

end
end ElmanSilvesterWathen.Chapter03
