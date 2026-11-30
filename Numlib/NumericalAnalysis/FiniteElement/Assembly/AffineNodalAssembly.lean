/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Interpolation.NodalInterpolation
import Numlib.Analysis.Sobolev.Domain.AffineCellPartition
import Numlib.Analysis.Sobolev.Zero

/-!
# Conforming nodal assembly on affine cell partitions
-/

open Approximation MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal

noncomputable section

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Local nodal families on an affine partition that preserve shared and
homogeneous boundary traces. -/
structure AffineNodalAssembly {d : ℕ} {Ω : Opens V[d]} {I S : Type*}
    (P : AffineCellPartition Ω I S) (J : Type*) [Fintype J] where
  node : I → J → V[d]
  shape : I → J → V[d] → ℝ
  node_mem : ∀ i j, node i j ∈ closure (P.cell i : Set V[d])
  nodal : ∀ i, IsNodalBasis (node i) (shape i)
  smooth : ∀ i j, ContDiff ℝ 1 (shape i j)
  compatible : ∀ u : V[d] → ℝ, P.Compatible fun i => nodalInterp (node i) (shape i) u
  zero_trace : ∀ u : V[d] → ℝ, EqOn u 0 (frontier (Ω : Set V[d])) →
    EqOn (P.glue fun i => nodalInterp (node i) (shape i) u) 0 (frontier (Ω : Set V[d]))

namespace AffineNodalAssembly

variable {d : ℕ} {Ω : Opens V[d]} {I S J : Type*} [Fintype J]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

/-- Global physical nodes, identified by their points. -/
def nodes : Set V[d] := Set.range fun ij : I × J => E.node ij.1 ij.2

/-- Free physical nodes off the homogeneous boundary. -/
def freeNodes : Set V[d] := E.nodes \ frontier (Ω : Set V[d])

instance [Finite I] : Finite E.freeNodes :=
  ((Set.finite_range (fun ij : I × J => E.node ij.1 ij.2)).subset Set.sdiff_subset).to_subtype

/-- The piecewise nodal interpolant of a function on the physical points. -/
def interpolate : (V[d] → ℝ) →ₗ[ℝ] (V[d] → ℝ) where
  toFun u := P.glue fun i => nodalInterp (E.node i) (E.shape i) u
  map_add' u v := by
    funext x
    simp only [AffineCellPartition.glue, Pi.add_apply]
    split
    · simp only [nodalInterp_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    · rw [add_zero]
  map_smul' r u := by
    funext x
    simp only [AffineCellPartition.glue, Pi.smul_apply, RingHom.id_apply]
    split
    · simp only [nodalInterp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · exact (smul_zero r).symm

/-- The global interpolant agrees with the local polynomial on the closed cell. -/
theorem interpolate_eqOn (u : V[d] → ℝ) (i : I) :
    EqOn (E.interpolate u) (nodalInterp (E.node i) (E.shape i) u) (closure (P.cell i : Set V[d])) :=
  P.glue_eqOn (E.compatible u) i

private theorem localInterpolate_smooth (u : V[d] → ℝ) (i : I) :
    ContDiff ℝ 1 (nodalInterp (E.node i) (E.shape i) u) := by
  unfold nodalInterp
  exact ContDiff.sum fun j _ => (E.smooth i j).smul contDiff_const

/-- The glued interpolant is continuous on the closed mesh. -/
theorem interpolate_continuousOn [Finite I] (u : V[d] → ℝ) :
    ContinuousOn (E.interpolate u) (closure (Ω : Set V[d])) :=
  P.continuousOn_glue (E.compatible u) fun i =>
    (E.localInterpolate_smooth u i).continuous.continuousOn

/-- The glued interpolant has a weak first derivative assembled cellwise. -/
theorem interpolate_memSobolev [Finite I] [Finite S] (hd : 2 ≤ d)
    (u : V[d] → ℝ) (p : ℝ≥0∞) :
    MemSobolev (E.interpolate u) 1 p Ω volume := by
  let _ := Fintype.ofFinite I
  exact P.memSobolev_glue hd (E.compatible u) (E.localInterpolate_smooth u) p

/-- Interpolation recovers the data at every physical node. -/
theorem interpolate_node_value (u : V[d] → ℝ) {x : V[d]} (hx : x ∈ E.nodes) :
    E.interpolate u x = u x := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hx
  exact (E.interpolate_eqOn u i (E.node_mem i j)).trans ((E.nodal i).nodalInterp_apply_node u j)

/-- The Sobolev realization of an interpolant with homogeneous boundary values. -/
theorem interpolate_exists_mem_zero [Finite I] [Finite S] (hd : 2 ≤ d)
    (u : V[d] → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V[d]))) :
    ∃ v : SobolevEuclideanZero d 1 2 Ω,
      fn v.val =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate u := by
  obtain ⟨v, hv⟩ := ((E.interpolate_memSobolev hd u 2).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).exists_sobolevMultiIndex
  exact ⟨⟨v, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top v hv (E.interpolate_continuousOn u) (E.zero_trace u hu)⟩, hv⟩

private def extendData (s : Set V[d]) : (s → ℝ) →ₗ[ℝ] (V[d] → ℝ) := by
  classical
  refine
    { toFun := fun a x => if hx : x ∈ s then a ⟨x, hx⟩ else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro r a
    funext x
    by_cases hx : x ∈ s <;> simp [hx]

/-- Coefficients extended by zero away from the free physical nodes. -/
def freeData : (E.freeNodes → ℝ) →ₗ[ℝ] (V[d] → ℝ) := extendData E.freeNodes

/-- The extended data recover the free coefficient at its node. -/
theorem freeData_at (a : E.freeNodes → ℝ) (x : E.freeNodes) :
    E.freeData a x = a x := by
  classical
  simp [freeData, extendData, x.property]

/-- The extended data vanish off the free nodes. -/
theorem freeData_eqOn_zero (a : E.freeNodes → ℝ) : EqOn (E.freeData a) 0 E.freeNodesᶜ := by
  classical
  intro x hx
  simp [freeData, extendData, show x ∉ E.freeNodes from hx]

/-- The closed cells incident to a physical node. -/
def nodalPatch (z : V[d]) : Set V[d] :=
  ⋃ i ∈ {i | ∃ j, E.node i j = z}, closure (P.cell i : Set V[d])

/-- The continuous nodal hat on the closed mesh. -/
def nodalHat (z : E.freeNodes) : V[d] → ℝ := by
  classical
  exact E.interpolate (E.freeData (Pi.single z 1))

/-- The nodal hat vanishes outside the patch of its physical node. -/
theorem nodalHat_support (z : E.freeNodes) :
    Function.support (E.nodalHat z) ⊆ E.nodalPatch z := by
  classical
  intro x hx
  by_contra hn
  apply hx
  change P.glue (fun i =>
    nodalInterp (E.node i) (E.shape i) (E.freeData (Pi.single z 1))) x = 0
  unfold AffineCellPartition.glue
  split
  · rename_i h
    simp only [nodalInterp_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : E.node h.choose j ≠ (z : V[d]) := by
      intro he
      exact hn (Set.mem_iUnion.2 ⟨h.choose, Set.mem_iUnion.2 ⟨⟨j, he⟩, h.choose_spec⟩⟩)
    have he : E.freeData (Pi.single z 1) (E.node h.choose j) = 0 := by
      by_cases hn' : E.node h.choose j ∈ E.freeNodes
      · have hne' : (⟨_, hn'⟩ : E.freeNodes) ≠ z :=
          fun hh => hne (congrArg Subtype.val hh)
        simpa only [Pi.single_eq_of_ne hne'] using E.freeData_at (Pi.single z 1) ⟨_, hn'⟩
      · exact E.freeData_eqOn_zero (Pi.single z 1) hn'
    rw [he, smul_zero]
  · rfl

section Homogeneous

variable [Finite I] [Finite S]

private theorem freeExpansion_exists (hd : 2 ≤ d) (a : E.freeNodes → ℝ) :
    ∃ v : SobolevEuclideanZero d 1 2 Ω,
      fn v.val =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate (E.freeData a) :=
  E.interpolate_exists_mem_zero hd (E.freeData a) (fun _ hx =>
    E.freeData_eqOn_zero a (fun hin => hin.2 hx))

/-- The homogeneous Sobolev realization of the free coefficient expansion. -/
def freeExpansion (hd : 2 ≤ d) :
    (E.freeNodes → ℝ) →ₗ[ℝ] SobolevEuclideanZero d 1 2 Ω where
  toFun a := (E.freeExpansion_exists hd a).choose
  map_add' a b := by
    apply Subtype.ext
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    let F := E.interpolate.comp E.freeData
    let h := E.freeExpansion_exists hd
    change fn ((h (a + b)).choose.val) =ᵐ[volume.restrict (Ω : Set V[d])]
      fn ((h a).choose.val + (h b).choose.val)
    have he : F (a + b) =ᵐ[volume.restrict (Ω : Set V[d])] F a + F b :=
      Filter.EventuallyEq.of_eq (map_add F a b)
    exact (h (a + b)).choose_spec.trans
      (he.trans ((fn_add _ _).trans ((h a).choose_spec.add (h b).choose_spec)).symm)
  map_smul' r a := by
    apply Subtype.ext
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    let F := E.interpolate.comp E.freeData
    let h := E.freeExpansion_exists hd
    change fn ((h (r • a)).choose.val) =ᵐ[volume.restrict (Ω : Set V[d])]
      fn (r • (h a).choose.val)
    have he : F (r • a) =ᵐ[volume.restrict (Ω : Set V[d])] r • F a :=
      Filter.EventuallyEq.of_eq (map_smul F r a)
    exact (h (r • a)).choose_spec.trans
      (he.trans ((fn_smul _ _).trans ((h a).choose_spec.const_smul r)).symm)

/-- The interpolated data give the physical representative of the Sobolev expansion. -/
theorem freeExpansion_ae_eq (hd : 2 ≤ d) (a : E.freeNodes → ℝ) :
    fn (E.freeExpansion hd a).val =ᵐ[volume.restrict (Ω : Set V[d])]
      E.interpolate (E.freeData a) :=
  (E.freeExpansion_exists hd a).choose_spec

/-- The homogeneous finite element expansion has unique nodal coefficients. -/
theorem freeExpansion_injective (hd : 2 ≤ d) : Function.Injective (E.freeExpansion hd) := by
  intro a b hab
  have ha := E.freeExpansion_ae_eq hd a
  rw [hab] at ha
  have heq := (E.interpolate_continuousOn (E.freeData a)).eqOn_closure_of_ae_eq Ω.isOpen
    (E.interpolate_continuousOn (E.freeData b)) (ha.symm.trans (E.freeExpansion_ae_eq hd b))
  funext x
  obtain ⟨⟨i, j⟩, hx⟩ := x.property.1
  have hxcl : (x : V[d]) ∈ closure (Ω : Set V[d]) := hx ▸
    closure_mono (SetLike.coe_subset_coe.2 (P.cell_le i)) (E.node_mem i j)
  calc
    a x = E.interpolate (E.freeData a) x :=
      ((E.interpolate_node_value _ x.property.1).trans (E.freeData_at a x)).symm
    _ = E.interpolate (E.freeData b) x := heq hxcl
    _ = b x := (E.interpolate_node_value _ x.property.1).trans (E.freeData_at b x)

/-- The conforming homogeneous finite element space of the assembly. -/
def space (hd : 2 ≤ d) : Submodule ℝ (SobolevEuclideanZero d 1 2 Ω) :=
  LinearMap.range (E.freeExpansion hd)

/-- The Sobolev basis indexed by the free physical nodes. -/
def basis (hd : 2 ≤ d) : Module.Basis E.freeNodes ℝ (E.space hd) :=
  (Pi.basisFun ℝ E.freeNodes).map
    (LinearEquiv.ofInjective (E.freeExpansion hd) (E.freeExpansion_injective hd))

/-- The nodal basis vector expands the associated coordinate vector. -/
theorem basis_apply (hd : 2 ≤ d) [DecidableEq E.freeNodes] (i : E.freeNodes) :
    (E.basis hd i).val = E.freeExpansion hd (Pi.single i 1) := by
  change E.freeExpansion hd (Pi.basisFun ℝ E.freeNodes i) = _
  rw [Pi.basisFun_apply]

/-- A basis vector has its physical nodal hat as representative. -/
theorem basis_ae_eq (hd : 2 ≤ d) (i : E.freeNodes) :
    fn (E.basis hd i).val.val =ᵐ[volume.restrict (Ω : Set V[d])] E.nodalHat i := by
  classical
  rw [E.basis_apply]
  exact E.freeExpansion_ae_eq hd _

end Homogeneous

instance [Finite I] : Finite E.nodes :=
  (Set.finite_range (fun ij : I × J => E.node ij.1 ij.2)).to_subtype

/-- Extend prescribed nodal values by zero off the physical nodes. -/
def nodeData : (E.nodes → ℝ) →ₗ[ℝ] (V[d] → ℝ) := extendData E.nodes

/-- The data extension takes the prescribed value at each physical node. -/
theorem nodeData_at (a : E.nodes → ℝ) (x : E.nodes) :
    E.nodeData a x = a x := by
  classical
  simp [nodeData, extendData, x.property]

/-- Expand a family of nodal values into a continuous physical interpolant. -/
def expansion : (E.nodes → ℝ) →ₗ[ℝ] (V[d] → ℝ) :=
  E.interpolate.comp E.nodeData

/-- The physical expansion recovers the prescribed nodal values. -/
theorem expansion_at (a : E.nodes → ℝ) (x : E.nodes) :
    E.expansion a x = a x :=
  (E.interpolate_node_value _ x.property).trans (E.nodeData_at _ x)

/-- The physical expansion has unique nodal coefficients. -/
theorem expansion_injective : Function.Injective E.expansion := by
  intro a b h
  funext x
  rw [← E.expansion_at a x, ← E.expansion_at b x, h]

/-- The global finite element space of continuous physical representatives. -/
def physicalSpace : Submodule ℝ (V[d] → ℝ) := LinearMap.range E.expansion

/-- The global nodal basis, including the boundary nodes. -/
def physicalBasis [Finite I] : Module.Basis E.nodes ℝ E.physicalSpace :=
  (Pi.basisFun ℝ E.nodes).map (LinearEquiv.ofInjective E.expansion E.expansion_injective)

/-- The physical nodal basis recovers the Kronecker delta at the nodes. -/
theorem physicalBasis_at [Finite I] [DecidableEq E.nodes] (z x : E.nodes) :
    (E.physicalBasis z).val x = (Pi.single z 1 : E.nodes → ℝ) x := by
  change E.expansion (Pi.basisFun ℝ E.nodes z) x = _
  rw [E.expansion_at, Pi.basisFun_apply]

/-- Every nodal interpolant belongs to the physical finite element space. -/
theorem interpolate_mem_physicalSpace (u : V[d] → ℝ) :
    E.interpolate u ∈ E.physicalSpace := by
  classical
  refine ⟨fun a => u a, ?_⟩
  funext x
  change P.glue (fun i => nodalInterp (E.node i) (E.shape i) (E.nodeData (fun a => u a))) x =
    P.glue (fun i => nodalInterp (E.node i) (E.shape i) u) x
  unfold AffineCellPartition.glue
  split
  · rename_i h
    simp only [nodalInterp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ • ·) (E.nodeData_at (fun a => u a) ⟨_, ⟨(h.choose, j), rfl⟩⟩)
  · rfl

/-- Every physical finite element function is continuous on the closed domain. -/
theorem continuousOn_mem_physicalSpace [Finite I] {u : V[d] → ℝ}
    (hu : u ∈ E.physicalSpace) : ContinuousOn u (closure (Ω : Set _)) := by
  obtain ⟨a, rfl⟩ := hu
  exact E.interpolate_continuousOn _

/-- Every physical finite element function has a cellwise weak first derivative. -/
theorem memSobolev_of_mem_physicalSpace [Finite I] [Finite S] (hd : 2 ≤ d)
    {u : V[d] → ℝ} (hu : u ∈ E.physicalSpace) (p : ℝ≥0∞) :
    MemSobolev u 1 p Ω volume := by
  obtain ⟨a, rfl⟩ := hu
  exact E.interpolate_memSobolev hd _ p

/-- The local-to-global index map for the physical mesh nodes. -/
def nodeIndex (i : I) (j : J) : E.nodes :=
  ⟨E.node i j, ⟨(i, j), rfl⟩⟩

/-- Two local nodal indices can represent the same physical node only if they coincide. -/
theorem node_injective (i : I) : Function.Injective (E.node i) := by
  intro a b h
  by_contra hab
  have hn := (E.nodal i).eval_of_ne a b hab
  rw [← h, (E.nodal i).eval_self a] at hn
  exact one_ne_zero hn

/-- The local-to-global node map is injective on every cell. -/
theorem nodeIndex_injective (i : I) : Function.Injective (E.nodeIndex i) :=
  fun _ _ h => E.node_injective i (congrArg Subtype.val h)

/-- The global basis function restricts on an incident cell to its local nodal shape. -/
theorem physicalBasis_eqOn_shape [Finite I] (i : I) (j : J) :
    EqOn (E.physicalBasis (E.nodeIndex i j)).val (E.shape i j) (closure (P.cell i : Set V[d])) := by
  classical
  intro x hx
  change E.interpolate (E.nodeData (Pi.basisFun ℝ E.nodes (E.nodeIndex i j))) x = _
  rw [Pi.basisFun_apply, E.interpolate_eqOn _ i hx, nodalInterp_apply, Finset.sum_eq_single j]
  · rw [show E.node i j = (E.nodeIndex i j : V[d]) from rfl, E.nodeData_at,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro a _ ha
    rw [show E.node i a = (E.nodeIndex i a : V[d]) from rfl, E.nodeData_at,
      Pi.single_eq_of_ne (fun h => ha (E.nodeIndex_injective i h)), smul_zero]
  · simp

/-- A global basis function vanishes on every closed cell that omits its node. -/
theorem physicalBasis_eqOn_zero [Finite I] (i : I) (z : E.nodes)
    (hz : z ∉ range (E.nodeIndex i)) :
    EqOn (E.physicalBasis z).val 0 (closure (P.cell i : Set V[d])) := by
  classical
  intro x hx
  change E.interpolate (E.nodeData (Pi.basisFun ℝ E.nodes z)) x = 0
  rw [Pi.basisFun_apply, E.interpolate_eqOn _ i hx, nodalInterp_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [show E.node i j = (E.nodeIndex i j : V[d]) from rfl, E.nodeData_at,
      Pi.single_eq_of_ne (fun h => hz ⟨j, h⟩), smul_zero]


end AffineNodalAssembly
end
