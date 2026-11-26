/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarFaceBubble
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarInteriorBubble

/-!
# The pressure kernel of the conforming tetrahedral $P_{2^*}$–$P_{-1}$ pair

In §3.3.4 of [elman2014finite], printed p. 153, the quartic interior
tests detect the affine slopes on each tetrahedron, and the physical cubic face
tests identify the remaining constants across whole interior facets. Connectedness
of the facet graph leaves a single global constant. The pressure gauge removes
this mode and gives a positive inf–sup constant on the fixed finite mesh.
The quartic tests also control the affine fluctuation uniformly under a common
affine chart shape bound.

## Main definitions

* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronP2StarVelocity` takes the
  full homogeneous Sobolev space with reference-enriched polynomial cell restrictions.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronPMinusOneMeanZero` is the
  discontinuous affine pressure space with zero physical volume mean.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorFacetGraph` connects
  the cells across certified whole interior facets.

## Main results

* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronP2StarPMinusOne_kernel_iff`
  characterizes the ungauged annihilator by global constants.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronP2StarPMinusOne_finiteMeshInfSup`
  gives the gauged lower bound for a fixed mesh.
* `ElmanSilvesterWathen.Chapter03.exists_stokesTetrahedronBubbleFluctuationTest`
  controls the orthogonal fluctuation from cellwise constants in the physical norms.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronP2Star_finiteMeshCoarseLift`
  transports every zero-mean volume datum's cell moments by whole-facet walks.

## Not formalized

* §3.3.4. A mesh-independent energy bound on a coarse lift remains to be shown.
  Such a bound suffices for full uniform stability by
  `ElmanSilvesterWathen.Chapter03.stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_coarseLift`.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory MvPolynomial Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

universe u

local notation "V" => FlowSpace 3
local notation "Kref" => EuclideanSpace.referenceTetrahedron

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K" i:arg => (M.partition.cell i : Set V)
local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "H" => SobolevEuclidean 3 1 2 Ω

private theorem cell_restrict_le (i : I) : volume.restrict (K i) ≤ μΩ :=
  Measure.restrict_mono (M.cell_le i) le_rfl

private theorem finiteVolume (M : PoissonTetrahedralMesh Ω I) : IsFiniteMeasure μΩ :=
  isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne

private theorem cellVolume_pos (i : I) : 0 < volume.real (K i) := by
  have hne : (K i).Nonempty := by
    change (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V).Nonempty
    rw [← poissonAffineTetrahedron_image]
    let y : V := !₂[1 / 4, 1 / 4, 1 / 4]
    have hy : y ∈ Kref := by
      refine mem_referenceTetrahedron.2 ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> norm_num [y]
      · norm_num [y]
    exact (show (Kref : Set V).Nonempty from ⟨y, hy⟩).image _
  have hfin : volume (K i) ≠ ⊤ := (M.bounded.subset (M.cell_le i)).measure_lt_top.ne
  exact ENNReal.toReal_pos ((M.partition.cell i).isOpen.measure_ne_zero volume hne) hfin

private def cellP2StarSpace (i : I) : Submodule ℝ H where
  carrier := {u | ∃ p ∈ stokesTetrahedronP2Star,
    fn u =ᵐ[volume.restrict (K i)] fun x =>
      eval (fun j => (M.linear i).symm (x - M.origin i) j) p}
  zero_mem' := by
    refine ⟨0, stokesTetrahedronP2Star.zero_mem, ?_⟩
    have hz : fn (0 : H) =ᵐ[volume.restrict (K i)] 0 :=
      ae_mono (cell_restrict_le M i) fn_zero
    simpa only [map_zero, Pi.zero_def] using hz
  add_mem' := by
    rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
    refine ⟨p + q, stokesTetrahedronP2Star.add_mem hp hq, ?_⟩
    filter_upwards [ae_mono (cell_restrict_le M i) (fn_add u v), hu, hv] with x h hp hq
    rw [h, Pi.add_apply, hp, hq, map_add]
  smul_mem' := by
    rintro c u ⟨p, hp, hu⟩
    refine ⟨c • p, stokesTetrahedronP2Star.smul_mem c hp, ?_⟩
    filter_upwards [ae_mono (cell_restrict_le M i) (fn_smul c u), hu] with x h hp
    rw [h, Pi.smul_apply, hp, smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]

/-- The full physical conforming enriched velocity space has homogeneous Sobolev
boundary values and enriched quadratic restrictions on each tetrahedron. -/
def stokesTetrahedronP2StarVelocity : Submodule ℝ (StokesVelocity Ω) :=
  stokesZeroBoundaryVelocity Ω ⊓
    ⨅ i : I, ⨅ k : Fin 3, (cellP2StarSpace M i).comap
      (PiLp.proj 2 (fun _ : Fin 3 => H) k).toLinearMap

/-- Membership is the global homogeneous Sobolev condition and polynomial
membership after pulling each physical cell back to the reference tetrahedron. -/
theorem mem_stokesTetrahedronP2StarVelocity_iff (u : StokesVelocity Ω) :
    u ∈ stokesTetrahedronP2StarVelocity M ↔
      u ∈ stokesZeroBoundaryVelocity Ω ∧
      ∀ i : I, ∀ k : Fin 3, ∃ p ∈ stokesTetrahedronP2Star,
        fn (u k) =ᵐ[volume.restrict (K i)] fun x =>
          eval (fun j => (M.linear i).symm (x - M.origin i) j) p := by
  simp only [stokesTetrahedronP2StarVelocity, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

/-- Connecting two cells requires a whole shared facet with the geometric
interior and two-cell incidence data used by the physical face tests. -/
def stokesTetrahedronInteriorFacetGraph : SimpleGraph I where
  Adj i j := ∃ F : StokesTetrahedronInteriorFace M,
    (F.left = i ∧ F.right = j) ∨ (F.left = j ∧ F.right = i)
  symm := ⟨fun _ _ ⟨F, h⟩ => ⟨F, h.symm⟩⟩
  loopless := ⟨fun i ⟨F, h⟩ => by
    rcases h with h | h <;> exact F.distinct (h.1.trans h.2.symm)⟩

variable [Finite I]

private abbrev stokesPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint

private theorem ae_of_ae_cells {p : V → Prop}
    (hp : ∀ i : I, ∀ᵐ x ∂volume.restrict (K i), p x) : ∀ᵐ x ∂μΩ, p x := by
  let _ := Fintype.ofFinite I
  rw [M.partition.volume_restrict_eq_sum, ← Measure.sum_fintype]
  exact Measure.ae_sum_iff.2 hp


private abbrev VelocityCellCoefficients (I : Type*) := I → Fin 3 → stokesTetrahedronP2Star

private def velocityCoefficientGraph :
    Submodule ℝ (stokesTetrahedronP2StarVelocity M × VelocityCellCoefficients I) where
  carrier := {z | ∀ i k, fn (z.1.val k) =ᵐ[volume.restrict (K i)] fun x =>
    eval (fun j => (M.linear i).symm (x - M.origin i) j) (z.2 i k).val}
  zero_mem' := by
    intro i k
    have hz : fn (0 : H) =ᵐ[volume.restrict (K i)] 0 :=
      ae_mono (cell_restrict_le M i) fn_zero
    change fn (0 : H) =ᵐ[volume.restrict (K i)]
      fun x => eval (fun j => (M.linear i).symm (x - M.origin i) j) 0
    simpa only [map_zero, Pi.zero_def] using hz
  add_mem' := by
    intro z w hz hw i k
    change fn (z.1.val k + w.1.val k) =ᵐ[volume.restrict (K i)] fun x =>
      eval (fun j => (M.linear i).symm (x - M.origin i) j)
        ((z.2 i k).val + (w.2 i k).val)
    filter_upwards [ae_mono (cell_restrict_le M i) (fn_add (z.1.val k) (w.1.val k)),
      hz i k, hw i k] with x he hz hw
    rw [he, Pi.add_apply, hz, hw, map_add]
  smul_mem' := by
    intro t z hz i k
    change fn (t • z.1.val k) =ᵐ[volume.restrict (K i)] fun x =>
      eval (fun j => (M.linear i).symm (x - M.origin i) j) (t • (z.2 i k).val)
    filter_upwards [ae_mono (cell_restrict_le M i) (fn_smul t (z.1.val k)),
      hz i k] with x he hz
    rw [he, Pi.smul_apply, hz, smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]

/-- On a finite mesh the physical enriched velocity space is finite-dimensional.
Its functions are determined by the finite family of their cell polynomials. -/
instance : FiniteDimensional ℝ (stokesTetrahedronP2StarVelocity M) := by
  classical
  let _ := Fintype.ofFinite I
  have : FiniteDimensional ℝ stokesTetrahedronP2Star :=
    Module.finite_of_finrank_pos (by rw [finrank_stokesTetrahedronP2Star]; decide)
  let X := stokesTetrahedronP2StarVelocity M
  let A := VelocityCellCoefficients I
  let G := velocityCoefficientGraph M
  let v : G →ₗ[ℝ] X := (LinearMap.fst ℝ X A).comp G.subtype
  let c : G →ₗ[ℝ] A := (LinearMap.snd ℝ X A).comp G.subtype
  have hc : Function.Injective c := by
    intro f g h
    have hc' : f.val.2 = g.val.2 := h
    have hv : f.val.1 = g.val.1 := by
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      funext k
      apply SobolevMultiIndex.ext_of_fn_ae_eq
      apply ae_of_ae_cells M
      intro i
      have hf := f.property i k
      have hg := g.property i k
      change fn (f.val.1.val k) =ᵐ[volume.restrict (K i)] fun x =>
        eval (fun j => (M.linear i).symm (x - M.origin i) j) (f.val.2 i k).val at hf
      rw [hc'] at hf
      exact hf.trans hg.symm
    exact Subtype.ext (Prod.ext hv hc')
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective c hc
  apply FiniteDimensional.of_surjective v
  intro u
  choose p hp he using (mem_stokesTetrahedronP2StarVelocity_iff M u.val).1 u.property |>.2
  let a : A := fun i k => ⟨p i k, hp i k⟩
  exact ⟨⟨(u, a), he⟩, rfl⟩

/-- A quartic interior velocity is a member of the physical enriched space. -/
theorem stokesTetrahedronInteriorBubbleVelocity_mem_p2Star (i : I) (a : V) :
    (stokesTetrahedronInteriorBubbleVelocity M i a).val ∈ stokesTetrahedronP2StarVelocity M :=
  (mem_stokesTetrahedronP2StarVelocity_iff M _).2
    ⟨(stokesTetrahedronInteriorBubbleVelocity M i a).property,
      fun j k => stokesTetrahedronInteriorBubbleVelocity_cellPolynomial M i j a k⟩

/-- A glued cubic interior-facet velocity is a member of the physical enriched space. -/
theorem StokesTetrahedronInteriorFace.velocity_mem_p2Star
    {M : PoissonTetrahedralMesh Ω I} (F : StokesTetrahedronInteriorFace M) (a : V) :
    (F.velocity a).val ∈ stokesTetrahedronP2StarVelocity M :=
  (mem_stokesTetrahedronP2StarVelocity_iff M _).2
    ⟨(F.velocity a).property, fun j k => F.velocity_cellPolynomial a k j⟩

private theorem affineCellPressure_ae_indicator (i : I) (c : ℝ) (L : V →L[ℝ] ℝ) :
    (stokesTetrahedronAffineCellPressure M i c L : V → ℝ) =ᵐ[μΩ]
      (K i).indicator (fun x => c + L (x - M.origin i)) := by
  unfold stokesTetrahedronAffineCellPressure
  exact stokesCellPressureExtension_ae _ _ _ _

private def affineCellPressureL (i : I) : (ℝ × (V →L[ℝ] ℝ)) →ₗ[ℝ] StokesPressure Ω where
  toFun z := stokesTetrahedronAffineCellPressure M i z.1 z.2
  map_add' z w := by
    apply Lp.ext
    filter_upwards [affineCellPressure_ae_indicator M i (z + w).1 (z + w).2,
      affineCellPressure_ae_indicator M i z.1 z.2, affineCellPressure_ae_indicator M i w.1 w.2,
      Lp.coeFn_add (stokesTetrahedronAffineCellPressure M i z.1 z.2)
        (stokesTetrahedronAffineCellPressure M i w.1 w.2)] with x h hz hw hs
    rw [hs, Pi.add_apply, h, hz, hw]
    by_cases hx : x ∈ K i
    · simp only [indicator_of_mem hx, Prod.fst_add, Prod.snd_add, add_apply]
      ring
    · simp [indicator_of_notMem hx]
  map_smul' t z := by
    apply Lp.ext
    filter_upwards [affineCellPressure_ae_indicator M i (t • z).1 (t • z).2,
      affineCellPressure_ae_indicator M i z.1 z.2,
      Lp.coeFn_smul t (stokesTetrahedronAffineCellPressure M i z.1 z.2)] with x h hz hs
    rw [RingHom.id_apply, hs, Pi.smul_apply, h, hz]
    by_cases hx : x ∈ K i
    · simp only [indicator_of_mem hx, Prod.smul_fst, Prod.smul_snd, smul_apply,
        smul_eq_mul, mul_add]
    · simp [indicator_of_notMem hx]

/-- Assemble independent physical affine data, with the constant coefficient
measured at each tetrahedron's affine origin. -/
def stokesTetrahedronAffinePressureExpansion :
    (I → ℝ × (V →L[ℝ] ℝ)) →ₗ[ℝ] StokesPressure Ω :=
  let _ := Fintype.ofFinite I
  ∑ i : I, (affineCellPressureL M i).comp (LinearMap.proj i)

/-- The assembled pressure agrees almost everywhere with the specified affine
function on each open tetrahedron. -/
theorem stokesTetrahedronAffinePressureExpansion_ae (a : I → ℝ × (V →L[ℝ] ℝ)) (i : I) :
    (stokesTetrahedronAffinePressureExpansion M a : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun x => (a i).1 + (a i).2 (x - M.origin i) := by
  classical
  let _ := Fintype.ofFinite I
  let f (j : I) := stokesTetrahedronAffineCellPressure M j (a j).1 (a j).2
  have he : stokesTetrahedronAffinePressureExpansion M a = ∑ j, f j := by
    simp only [stokesTetrahedronAffinePressureExpansion, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hj (j : I) := ae_mono (cell_restrict_le M i)
    (affineCellPressure_ae_indicator M j (a j).1 (a j).2)
  rw [he]
  filter_upwards [ae_mono (cell_restrict_le M i) (Lp.coeFn_fun_finsetSum Finset.univ f),
    ae_all_iff.2 hj, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hj hi
  rw [hx]
  change ∑ j, f j x = _
  rw [Finset.sum_eq_single i]
  · rw [hj i, indicator_of_mem hi]
  · intro j _ hji
    exact (hj j).trans (indicator_of_notMem
      (fun hx => (Set.disjoint_left.1 (M.partition.cell_disjoint hji) hx hi)) _)
  · simp

/-- The discontinuous $P_{-1}$ pressure space consists of independent affine
functions on the open physical tetrahedra. -/
def stokesTetrahedronPMinusOne : Submodule ℝ (StokesPressure Ω) :=
  LinearMap.range (stokesTetrahedronAffinePressureExpansion M)

instance : FiniteDimensional ℝ (stokesTetrahedronPMinusOne M) := by
  let _ := Fintype.ofFinite I
  exact LinearMap.finiteDimensional_range _

/-- An ambient pressure belongs to the discontinuous space exactly when it has
a physical affine representative on each cell. -/
theorem mem_stokesTetrahedronPMinusOne_iff (p : StokesPressure Ω) :
    p ∈ stokesTetrahedronPMinusOne M ↔
      ∀ i : I, ∃ (c : ℝ) (L : V →L[ℝ] ℝ),
        (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun x => c + L (x - M.origin i) := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨(a i).1, (a i).2, stokesTetrahedronAffinePressureExpansion_ae M a i⟩
  · intro hp
    choose c L h using hp
    let a : I → ℝ × (V →L[ℝ] ℝ) := fun i => (c i, L i)
    refine ⟨a, Lp.ext (ae_of_ae_cells M fun i => ?_)⟩
    exact (stokesTetrahedronAffinePressureExpansion_ae M a i).trans (h i).symm

/-- The pressure gauge is the vanishing of the global physical volume mean. -/
def stokesTetrahedronPMinusOneMeanZero : Submodule ℝ (StokesPressure Ω) :=
  let _ := finiteVolume M
  stokesTetrahedronPMinusOne M ⊓ stokesMeanZeroPressure Ω

/-- The gauged space consists of the discontinuous affine pressures with zero
integral over the physical domain. -/
theorem mem_stokesTetrahedronPMinusOneMeanZero_iff (p : StokesPressure Ω) :
    p ∈ stokesTetrahedronPMinusOneMeanZero M ↔
      p ∈ stokesTetrahedronPMinusOne M ∧ (∫ x in (Ω : Set V), p x) = 0 := by
  let _ := finiteVolume M
  change (p ∈ stokesTetrahedronPMinusOne M ∧ p ∈ stokesMeanZeroPressure Ω) ↔ _
  rw [mem_stokesMeanZeroPressure_iff_inner, stokesConstantPressure_inner]

instance : FiniteDimensional ℝ (stokesTetrahedronPMinusOneMeanZero M) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (show stokesTetrahedronPMinusOneMeanZero M ≤
      stokesTetrahedronPMinusOne M from inf_le_left)) (Submodule.inclusion_injective _)

private theorem cell_slope_eq_zero (p : StokesPressure Ω) (i : I) (c : ℝ) (L : V →L[ℝ] ℝ)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun x => c + L (x - M.origin i))
    (h : ∀ u ∈ stokesTetrahedronP2StarVelocity M, stokesPressureForm Ω p u = 0) : L = 0 := by
  ext a
  have hz := h _ (stokesTetrahedronInteriorBubbleVelocity_mem_p2Star M i a)
  rw [stokesPressureForm_tetrahedronInteriorBubble_of_ae_eq M i p c L a hp,
    neg_eq_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_pos (by norm_num) (cellVolume_pos M i)).ne'

private theorem facet_constant_eq (p : StokesPressure Ω) (c : I → ℝ)
    (hp : ∀ i : I, (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => c i)
    (h : ∀ u ∈ stokesTetrahedronP2StarVelocity M, stokesPressureForm Ω p u = 0)
    (F : StokesTetrahedronInteriorFace M) : c F.left = c F.right := by
  let r := stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite
  have hz := h _ (F.velocity_mem_p2Star r)
  change stokesPressureForm Ω p (F.velocity r).val = 0 at hz
  rw [F.pressureForm_outwardNormal p c hp] at hz
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left
      (mul_pos (by norm_num) (stokesTetrahedronFaceArea_pos M F.left F.leftOpposite)).ne')

/-- On a connected whole-facet graph, every discontinuous affine pressure
annihilating the enriched velocity space is a global constant. -/
theorem stokesTetrahedronP2StarPMinusOne_kernel_constants
    (hconn : (stokesTetrahedronInteriorFacetGraph M).Connected)
    (p : StokesPressure Ω) (hp : p ∈ stokesTetrahedronPMinusOne M)
    (h : ∀ u ∈ stokesTetrahedronP2StarVelocity M, stokesPressureForm Ω p u = 0) :
    let _ := finiteVolume M
    ∃ c : ℝ, p = c • stokesConstantPressure Ω := by
  let _ := finiteVolume M
  choose c L hrep using (mem_stokesTetrahedronPMinusOne_iff M p).1 hp
  have hcell (i : I) : (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => c i := by
    simpa only [cell_slope_eq_zero M p i (c i) (L i) (hrep i) h,
      zero_apply, add_zero] using hrep i
  let G := stokesTetrahedronInteriorFacetGraph M
  have hedge {i j : I} (e : G.Adj i j) : c i = c j := by
    obtain ⟨F, hF | hF⟩ := e
    · rw [← hF.1, ← hF.2]
      exact facet_constant_eq M p c hcell h F
    · rw [← hF.1, ← hF.2]
      exact (facet_constant_eq M p c hcell h F).symm
  have hwalk {i j : I} (w : G.Walk i j) : c i = c j := by
    induction w with
    | nil => rfl
    | cons e w hw => exact (hedge e).trans hw
  obtain ⟨i₀⟩ := hconn.nonempty
  have hc (i : I) : c i = c i₀ := hwalk (hconn i i₀).some
  refine ⟨c i₀, Lp.ext (ae_of_ae_cells M fun i => ?_)⟩
  have hconst := (Lp.coeFn_smul (c i₀) (stokesConstantPressure Ω)).trans
    ((memLp_const (μ := μΩ) (p := 2) (1 : ℝ)).coeFn_toLp.const_smul (c i₀))
  have he := ae_mono (cell_restrict_le M i) hconst
  filter_upwards [hcell i, he] with x hx hy
  rw [hx, hc i, hy, Pi.smul_apply, smul_eq_mul, mul_one]


/-- The exact ungauged nullspace consists of global constants on a connected
whole-facet graph. Homogeneous traces ensure that every such constant annihilates. -/
theorem stokesTetrahedronP2StarPMinusOne_kernel_iff
    (hconn : (stokesTetrahedronInteriorFacetGraph M).Connected)
    (p : StokesPressure Ω) (hp : p ∈ stokesTetrahedronPMinusOne M) :
    let _ := finiteVolume M
    (∀ u ∈ stokesTetrahedronP2StarVelocity M, stokesPressureForm Ω p u = 0) ↔
      ∃ c : ℝ, p = c • stokesConstantPressure Ω := by
  let _ := finiteVolume M
  refine ⟨stokesTetrahedronP2StarPMinusOne_kernel_constants M hconn p hp, ?_⟩
  rintro ⟨c, rfl⟩ u hu
  let v : stokesZeroBoundaryVelocity Ω :=
    ⟨u, (mem_stokesTetrahedronP2StarVelocity_iff M u).1 hu |>.1⟩
  have hm := stokesDivergence_mem_meanZero_of_zeroBoundary (d := 1) v
  have hh := (mem_stokesMeanZeroPressure_iff_inner Ω (stokesDivergence Ω v)).1 hm
  change ⟪c • stokesConstantPressure Ω, stokesDivergence Ω u⟫_ℝ = 0
  rw [real_inner_smul_left]
  exact mul_eq_zero_of_right c hh

/-- The mean-zero discontinuous affine pressure annihilating all enriched
homogeneous velocities is zero. -/
theorem stokesTetrahedronP2StarPMinusOneMeanZero_kernel
    (hconn : (stokesTetrahedronInteriorFacetGraph M).Connected)
    (p : stokesTetrahedronPMinusOneMeanZero M)
    (h : ∀ u ∈ stokesTetrahedronP2StarVelocity M, stokesPressureForm Ω p.val u = 0) :
    p = 0 := by
  let _ := finiteVolume M
  have hp : p.val ∈ stokesTetrahedronPMinusOne M := p.property.1
  have hz : p.val ∈ stokesMeanZeroPressure Ω := p.property.2
  obtain ⟨c, hc⟩ := stokesTetrahedronP2StarPMinusOne_kernel_constants M hconn p.val hp h
  have hinner := (mem_stokesMeanZeroPressure_iff_inner Ω p.val).1 hz
  apply Subtype.ext
  have he : ⟪p.val, p.val⟫_ℝ = 0 := calc
    ⟪p.val, p.val⟫_ℝ = ⟪c • stokesConstantPressure Ω, p.val⟫_ℝ :=
      congrArg (fun q => ⟪q, p.val⟫_ℝ) hc
    _ = 0 := by rw [real_inner_smul_left, hinner, mul_zero]
  rw [real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

private def gaugedCoupling :
    stokesTetrahedronPMinusOneMeanZero M →ₗ[ℝ]
      (stokesTetrahedronP2StarVelocity M →L[ℝ] ℝ) where
  toFun p := (stokesPressureForm Ω p.val).comp (stokesTetrahedronP2StarVelocity M).subtypeL
  map_add' p q := by
    ext u
    simp
  map_smul' c p := by
    ext u
    simp

set_option maxHeartbeats 1000000 in
-- The physical Sobolev and pressure subtypes meet in the operator norm.
/-- Every fixed finite tetrahedral mesh with connected whole-facet graph has
a positive gauged inf–sup constant in the physical $L^2$ and $H^1$ norms. -/
theorem stokesTetrahedronP2StarPMinusOne_finiteMeshInfSup
    (hconn : (stokesTetrahedronInteriorFacetGraph M).Connected) :
    ∃ β > 0, ∀ p : stokesTetrahedronPMinusOneMeanZero M,
      β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesTetrahedronP2StarVelocity M).subtypeL‖ := by
  let X := stokesTetrahedronP2StarVelocity M
  let Q := stokesTetrahedronPMinusOneMeanZero M
  let B : Q →ₗ[ℝ] (X →L[ℝ] ℝ) := gaugedCoupling M
  have hk : LinearMap.ker B = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro p hp
    have he : B p = 0 := LinearMap.mem_ker.1 hp
    refine (Submodule.mem_bot ℝ).2 (stokesTetrahedronP2StarPMinusOneMeanZero_kernel M hconn p ?_)
    intro u hu
    let w : X := ⟨u, hu⟩
    have hh := congrArg (fun b : X →L[ℝ] ℝ => b w) he
    change stokesPressureForm Ω p.val u = 0 at hh
    exact hh
  obtain ⟨C, hC, hanti⟩ := LinearMap.exists_antilipschitzWith B hk
  have hpos : 0 < (C : ℝ) := hC
  refine ⟨(C : ℝ)⁻¹, inv_pos.2 hpos, fun p => ?_⟩
  have he := hanti.le_mul_dist p 0
  rw [map_zero, dist_zero_right, dist_zero_right] at he
  change (C : ℝ)⁻¹ * ‖p‖ ≤ ‖B p‖
  rw [← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
  exact he

/-! ### Quantitative control of the affine fluctuation -/

/-- Assign one independent constant pressure coefficient per cell. -/
def stokesTetrahedronCellConstantExpansion : (I → ℝ) →ₗ[ℝ] StokesPressure Ω :=
  (stokesTetrahedronAffinePressureExpansion M).comp
    (LinearMap.pi fun i => ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod
      (0 : ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))).comp (LinearMap.proj i))

/-- Each independent constant coefficient is the physical pressure value on its cell. -/
theorem stokesTetrahedronCellConstantExpansion_ae (c : I → ℝ) (i : I) :
    (stokesTetrahedronCellConstantExpansion M c : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun _ => c i := by
  change (stokesTetrahedronAffinePressureExpansion M (fun j => (c j, 0)) : V → ℝ)
    =ᵐ[volume.restrict (K i)] fun _ => c i
  simpa only [zero_apply, add_zero] using
    stokesTetrahedronAffinePressureExpansion_ae M (fun j => (c j, 0)) i

/-- The physical cellwise constants are the coarse pressure subspace. -/
def stokesTetrahedronCellConstants : Submodule ℝ (StokesPressure Ω) :=
  LinearMap.range (stokesTetrahedronCellConstantExpansion M)

instance : FiniteDimensional ℝ (stokesTetrahedronCellConstants M) := by
  let _ := Fintype.ofFinite I
  exact LinearMap.finiteDimensional_range _

instance : CompleteSpace (stokesTetrahedronCellConstants M) :=
  FiniteDimensional.complete ℝ _

/-- Every cellwise constant pressure belongs to the discontinuous affine space. -/
theorem stokesTetrahedronCellConstants_le_pMinusOne :
    stokesTetrahedronCellConstants M ≤ stokesTetrahedronPMinusOne M := by
  rintro p ⟨c, rfl⟩
  exact ⟨fun i => (c i, 0), rfl⟩

omit [Finite I] in
private theorem cell_origin_dist_le (i : I) {x : V} (hx : x ∈ K i) :
    ‖x - M.origin i‖ ≤ ‖(M.linear i).toContinuousLinearMap‖ := by
  change x ∈ (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V) at hx
  rw [← poissonAffineTetrahedron_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hcoord, hsum⟩ := mem_referenceTetrahedron.1 hy
  have hnorm : ‖y‖ ≤ 1 := by
    refine (PiLp.norm_le_sum_norm y).trans ?_
    change (∑ k : Fin 3, ‖y k‖) ≤ 1
    have h : (∑ k : Fin 3, ‖y k‖) = ∑ k : Fin 3, y k :=
      Finset.sum_congr rfl fun k _ => Real.norm_of_nonneg (hcoord k).le
    rw [h, Fin.sum_univ_three]
    exact hsum.le
  rw [add_sub_cancel_right]
  have h := ((M.linear i).toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg (M.linear i).toContinuousLinearMap))
  change ‖(M.linear i).toContinuousLinearMap y‖ ≤ _
  simpa only [mul_one] using h

/-- The squared pressure fluctuation off the orthogonal cellwise-constant
projection is bounded by the sum of the volumes times the squared chart-scaled slopes. -/
theorem stokesTetrahedron_pressureFluctuation_sq_le (p : StokesPressure Ω)
    (c : I → ℝ) (L : I → V →L[ℝ] ℝ)
    (hp : ∀ i : I, (p : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun x => c i + L i (x - M.origin i)) :
    let _ := Fintype.ofFinite I
    ‖p - (stokesTetrahedronCellConstants M).starProjection p‖ ^ 2 ≤
      ∑ i : I, volume.real (K i) * (‖(M.linear i).toContinuousLinearMap‖ * ‖L i‖) ^ 2 := by
  let _ := Fintype.ofFinite I
  let A := stokesTetrahedronCellConstants M
  let q := stokesTetrahedronCellConstantExpansion M c
  let g := p - q
  have hmin : ‖p - A.starProjection p‖ ≤ ‖g‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le ?_ (⟨q, ⟨c, rfl⟩⟩ : A)
    use 0
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hmin).trans ?_
  rw [← real_inner_self_eq_norm_sq g, L2.inner_eq_integral_mul,
    (stokesPartition M).integral_mul_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let h := ‖(M.linear i).toContinuousLinearMap‖
  change (∫ x in K i, g x * g x) ≤ volume.real (K i) * (h * ‖L i‖) ^ 2
  have hg : (g : V → ℝ) =ᵐ[volume.restrict (K i)] fun x => L i (x - M.origin i) := by
    filter_upwards [ae_mono (cell_restrict_le M i) (Lp.coeFn_sub p q), hp i,
      stokesTetrahedronCellConstantExpansion_ae M c i] with x hx hp hq
    rw [hx]
    change p x - q x = _
    rw [hp, show q x = c i from hq, add_sub_cancel_left]
  have hbound : ∀ᵐ x ∂volume.restrict (K i), g x * g x ≤ (h * ‖L i‖) ^ 2 := by
    filter_upwards [hg, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hxK
    rw [hx, ← pow_two, ← sq_abs]
    have hh : 0 ≤ h := norm_nonneg _
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hh (norm_nonneg _))).2
    exact ((L i).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (cell_origin_dist_le M i hxK) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  let _ : IsFiniteMeasure (volume.restrict (K i)) :=
    isFiniteMeasure_restrict.2 (M.bounded.subset (M.cell_le i)).measure_lt_top.ne
  have hI : Integrable (fun x => g x * g x) (volume.restrict (K i)) :=
    ((Lp.memLp g).integrable_mul (Lp.memLp g)).mono_measure (cell_restrict_le M i)
  calc
    _ ≤ ∫ _ in K i, (h * ‖L i‖) ^ 2 := integral_mono_ae hI (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- The sum of independent quartic interior tests remains a homogeneous velocity. -/
def stokesTetrahedronInteriorBubbleSum (a : I → V) : stokesZeroBoundaryVelocity Ω :=
  let _ := Fintype.ofFinite I
  ∑ i : I, stokesTetrahedronInteriorBubbleVelocity M i (a i)

/-- The sum of the interior tests belongs to the full enriched conforming velocity space. -/
theorem stokesTetrahedronInteriorBubbleSum_mem_p2Star (a : I → V) :
    (stokesTetrahedronInteriorBubbleSum M a).val ∈ stokesTetrahedronP2StarVelocity M := by
  let _ := Fintype.ofFinite I
  rw [stokesTetrahedronInteriorBubbleSum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => stokesTetrahedronInteriorBubbleVelocity_mem_p2Star M i (a i)

private theorem interiorBubble_partial_ae_zero (a : V) {i j : I} (hij : i ≠ j) (k l : Fin 3) :
    (weakDeriv ((stokesTetrahedronInteriorBubbleVelocity M i a).val k)
      (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict (K j)] 0 := by
  let u := (stokesTetrahedronInteriorBubbleVelocity M i a).val k
  have hrep : fn u =ᵐ[volume.restrict (K j)] fun _ => 0 := by
    filter_upwards [ae_mono (cell_restrict_le M j)
      (stokesTetrahedronInteriorBubbleVelocity_ae_eq M i a k),
      ae_restrict_mem (M.partition.cell j).isOpen.measurableSet] with x hx hxK
    rw [hx, stokesTetrahedronInteriorBubble_eqOn_zero M i j hij (subset_closure hxK),
      Pi.zero_apply, mul_zero]
  have h := (stokesPartition M).weakDeriv_eq_fderiv j u contDiffOn_const hrep l
  simpa only [u, fderiv_const_apply, zero_apply, Pi.zero_def] using h

private theorem interiorBubble_energy_offDiagonal {i j : I} (hij : i ≠ j) (a b : V) :
    stokesVelocityForm Ω (stokesTetrahedronInteriorBubbleVelocity M i a).val
      (stokesTetrahedronInteriorBubbleVelocity M j b).val = 0 := by
  let _ := Fintype.ofFinite I
  rw [stokesVelocityForm_apply]
  simp_rw [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul,
    (stokesPartition M).integral_mul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun e _ => ?_
  by_cases he : i = e
  · subst e
    have h := interiorBubble_partial_ae_zero M b hij.symm k l
    apply integral_eq_zero_of_ae
    exact h.mono fun x hx => by simp only [hx, Pi.zero_apply, mul_zero]
  · have h := interiorBubble_partial_ae_zero M a he k l
    apply integral_eq_zero_of_ae
    exact h.mono fun x hx => by simp only [hx, Pi.zero_apply, zero_mul]

/-- Disjoint open-cell supports make the energy of the quartic sum the sum
of the individual physical cell energies. -/
theorem stokesTetrahedronInteriorBubbleSum_energy (a : I → V) :
    let _ := Fintype.ofFinite I
    let u := (stokesTetrahedronInteriorBubbleSum M a).val
    stokesVelocityForm Ω u u =
      ∑ i : I, stokesVelocityForm Ω (stokesTetrahedronInteriorBubbleVelocity M i (a i)).val
        (stokesTetrahedronInteriorBubbleVelocity M i (a i)).val := by
  classical
  let _ := Fintype.ofFinite I
  let v (i : I) := (stokesTetrahedronInteriorBubbleVelocity M i (a i)).val
  change stokesVelocityForm Ω (stokesTetrahedronInteriorBubbleSum M a).val
    (stokesTetrahedronInteriorBubbleSum M a).val = _
  rw [stokesTetrahedronInteriorBubbleSum, Submodule.coe_sum]
  change stokesVelocityForm Ω (∑ i : I, v i) (∑ j : I, v j) = _
  have he : stokesVelocityForm Ω (∑ i : I, v i) = ∑ i : I, stokesVelocityForm Ω (v i) :=
    map_sum (stokesVelocityForm Ω) v Finset.univ
  rw [he]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    exact interiorBubble_energy_offDiagonal M hji (a j) (a i)
  · simp

private theorem bubbleSum_pressureForm_eq (a : I → V) (p : StokesPressure Ω)
    (c : I → ℝ) (L : I → V →L[ℝ] ℝ)
    (hp : ∀ i : I, (p : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun x => c i + L i (x - M.origin i)) :
    let _ := Fintype.ofFinite I
    stokesPressureForm Ω p (stokesTetrahedronInteriorBubbleSum M a).val =
      ∑ i : I, -((32 / 105) * volume.real (K i) * L i (a i)) := by
  let _ := Fintype.ofFinite I
  rw [stokesTetrahedronInteriorBubbleSum, Submodule.coe_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    stokesPressureForm_tetrahedronInteriorBubble_of_ae_eq M i p (c i) (L i) (a i) (hp i)


/-- A common bound on the product of the forward and inverse chart norms gives
a mesh-independent energy bound for chart-scaled quartic amplitudes. -/
theorem exists_stokesTetrahedronInteriorBubbleSum_energy_le {σ : ℝ} (hσ : 0 < σ) :
    ∃ B > 0, ∀ {D : Opens V} {J : Type u} [Finite J] (N : PoissonTetrahedralMesh D J),
      (∀ i, ‖(N.linear i).toContinuousLinearMap‖ *
        ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ b : J → V,
        let _ := Fintype.ofFinite J
        let a i := ‖(N.linear i).toContinuousLinearMap‖ • b i
        let u := (stokesTetrahedronInteriorBubbleSum N a).val
        stokesVelocityForm D u u ≤
          B * ∑ i : J, volume.real (N.partition.cell i : Set V) * ‖b i‖ ^ 2 := by
  let C := 18 * (1 +
    ∫ x in (Kref : Set V), ‖fderiv ℝ stokesTetrahedronReferenceInteriorBubble x‖ ^ 2)
  have hC : 0 < C := by
    have hn : 0 ≤
        ∫ x in (Kref : Set V), ‖fderiv ℝ stokesTetrahedronReferenceInteriorBubble x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    dsimp only [C]
    positivity
  refine ⟨C * σ ^ 2, by positivity, ?_⟩
  intro D J _ N hshape b
  let _ := Fintype.ofFinite J
  let h (i : J) := ‖(N.linear i).toContinuousLinearMap‖
  let g (i : J) := ‖(N.linear i).symm.toContinuousLinearMap‖
  let a (i : J) := h i • b i
  let v (i : J) := (stokesTetrahedronInteriorBubbleVelocity N i (a i)).val
  let μ (i : J) := volume.real (N.partition.cell i : Set V)
  change stokesVelocityForm D (stokesTetrahedronInteriorBubbleSum N a).val
    (stokesTetrahedronInteriorBubbleSum N a).val ≤ C * σ ^ 2 * ∑ i, μ i * ‖b i‖ ^ 2
  rw [stokesTetrahedronInteriorBubbleSum_energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : stokesVelocityForm D (v i) (v i) ≤ C * μ i * g i ^ 2 * ‖a i‖ ^ 2 :=
    stokesTetrahedronInteriorBubbleVelocity_energy_le N i (a i)
  have ha : ‖a i‖ = h i * ‖b i‖ := by
    change ‖h i • b i‖ = _
    have hh : 0 ≤ h i := norm_nonneg _
    rw [norm_smul, Real.norm_of_nonneg hh]
  rw [ha] at hi
  have hs : (h i * g i) ^ 2 ≤ σ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hshape i) 2
  calc
    _ ≤ C * μ i * g i ^ 2 * (h i * ‖b i‖) ^ 2 := hi
    _ = (h i * g i) ^ 2 * (C * (μ i * ‖b i‖ ^ 2)) := by ring
    _ ≤ σ ^ 2 * (C * (μ i * ‖b i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right hs
        (mul_nonneg hC.le (mul_nonneg (measureReal_nonneg) (sq_nonneg _)))
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
-- The orthogonal pressure projection and velocity subtypes elaborate together.
/-- On any finite tetrahedral mesh in a fixed bounded domain with a common
affine chart shape bound, a sum of quartic interior velocities controls the
orthogonal $L^2$ fluctuation off the cellwise constants. Its full $H^1$ norm
is bounded by a uniform multiple of the fluctuation norm. -/
theorem exists_stokesTetrahedronBubbleFluctuationTest
    (hb : Bornology.IsBounded (Ω : Set V)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {J : Type u} [Finite J] (N : PoissonTetrahedralMesh Ω J),
      (∀ i, ‖(N.linear i).toContinuousLinearMap‖ *
        ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ p ∈ stokesTetrahedronPMinusOne N, ∃ v : stokesTetrahedronP2StarVelocity N,
        let r := p - (stokesTetrahedronCellConstants N).starProjection p
        ‖v‖ ≤ C * ‖r‖ ∧ (32 / 105) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p v.val := by
  obtain ⟨B, hB, henergy⟩ := exists_stokesTetrahedronInteriorBubbleSum_energy_le hσ
  obtain ⟨R, hR, hΩ⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let C := Real.sqrt (B / α)
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos hB hα)
  refine ⟨C, hC, ?_⟩
  intro J _ N hshape p hp
  let _ := Fintype.ofFinite J
  choose c L hrep using (mem_stokesTetrahedronPMinusOne_iff N p).1 hp
  let h (i : J) := ‖(N.linear i).toContinuousLinearMap‖
  let E := ∑ i : J, volume.real (N.partition.cell i : Set V) * (h i * ‖L i‖) ^ 2
  let r := p - (stokesTetrahedronCellConstants N).starProjection p
  have hfl : ‖r‖ ^ 2 ≤ E := stokesTetrahedron_pressureFluctuation_sq_le N p c L hrep
  have hE : 0 ≤ E := (sq_nonneg ‖r‖).trans hfl
  by_cases h0 : E = 0
  · have hz : ‖r‖ = 0 := sq_eq_zero_iff.mp
      (le_antisymm (hfl.trans_eq h0) (sq_nonneg _))
    refine ⟨0, ?_⟩
    change ‖(0 : stokesTetrahedronP2StarVelocity N)‖ ≤ C * ‖r‖ ∧
      (32 / 105) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p 0
    simp [hz]
  let G (i : J) : V := (InnerProductSpace.toDual ℝ V).symm (L i)
  let b (i : J) : V := -(h i • G i)
  let a (i : J) : V := h i • b i
  have hh (i : J) : 0 ≤ h i := norm_nonneg _
  have hG (i : J) : ‖G i‖ = ‖L i‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map (L i)
  have hg (i : J) : L i (G i) = ‖L i‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, hG i]
  have hbn (i : J) : ‖b i‖ = h i * ‖L i‖ := by
    simp [b, norm_smul, Real.norm_of_nonneg (hh i), hG i]
  let u := (stokesTetrahedronInteriorBubbleSum N a).val
  let w : stokesTetrahedronP2StarVelocity N :=
    ⟨u, stokesTetrahedronInteriorBubbleSum_mem_p2Star N a⟩
  have hpw : stokesPressureForm Ω p w.val = (32 / 105) * E := by
    change stokesPressureForm Ω p (stokesTetrahedronInteriorBubbleSum N a).val = _
    rw [bubbleSum_pressureForm_eq N a p c L hrep]
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, b, map_smul, map_neg, smul_eq_mul, hg]
    ring
  have hwenergy : stokesVelocityForm Ω u u ≤ B * E := by
    simpa only [u, E, hbn] using henergy N hshape b
  have hwsq : α * ‖w‖ ^ 2 ≤ B * E :=
    (hcoer u (stokesTetrahedronInteriorBubbleSum N a).property).trans hwenergy
  have hws : ‖w‖ ≤ C * Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C * Real.sqrt E)).mp
    rw [mul_pow, show C ^ 2 = B / α from Real.sq_sqrt (div_nonneg hB.le hα.le), Real.sq_sqrt hE]
    have ht : ‖w‖ ^ 2 ≤ (B * E) / α :=
      (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hwsq)
    exact ht.trans_eq (by ring)
  have hroot : 0 < Real.sqrt E := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm h0))
  have hr : ‖r‖ ≤ Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) hroot.le).mp
    rwa [Real.sq_sqrt hE]
  let t := ‖r‖ / Real.sqrt E
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hroot.le
  have htRoot : t * Real.sqrt E = ‖r‖ := div_mul_cancel₀ _ hroot.ne'
  refine ⟨t • w, ?_, ?_⟩
  · change ‖t • w‖ ≤ C * ‖r‖
    rw [norm_smul, Real.norm_of_nonneg ht]
    calc
      _ ≤ t * (C * Real.sqrt E) := mul_le_mul_of_nonneg_left hws ht
      _ = C * (t * Real.sqrt E) := by ring
      _ = _ := by rw [htRoot]
  · change (32 / 105) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p (t • w.val)
    rw [map_smul, smul_eq_mul, hpw]
    calc
      _ ≤ ((32 / 105) * ‖r‖) * Real.sqrt E := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (32 / 105) * (t * Real.sqrt E) * Real.sqrt E := by rw [htRoot]
      _ = t * (32 / 105) * (Real.sqrt E) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hE]; ring

/-! ### Reduction of uniform stability to a bounded coarse lift -/

/-- Assigning one on every tetrahedron gives the global constant-one pressure. -/
theorem stokesTetrahedronCellConstantExpansion_one :
    let _ := finiteVolume M
    stokesTetrahedronCellConstantExpansion M (fun _ => 1) = stokesConstantPressure Ω := by
  let _ := finiteVolume M
  apply Lp.ext
  exact ae_of_ae_cells M fun i =>
    (stokesTetrahedronCellConstantExpansion_ae M (fun _ => 1) i).trans
      (ae_mono (cell_restrict_le M i)
        (memLp_const (μ := μΩ) (p := 2) (1 : ℝ)).coeFn_toLp.symm)

/-- The orthogonal projection onto the physical cell constants preserves the
total volume integral, including the zero-mean pressure gauge. -/
theorem stokesTetrahedronCellConstants_project_integral (p : StokesPressure Ω) :
    (∫ x in (Ω : Set V), (stokesTetrahedronCellConstants M).starProjection p x) =
      ∫ x in (Ω : Set V), p x := by
  let _ := finiteVolume M
  let A := stokesTetrahedronCellConstants M
  let q := A.starProjection p
  let one := stokesConstantPressure Ω
  have hone : stokesTetrahedronCellConstantExpansion M (fun _ => 1) = one :=
    stokesTetrahedronCellConstantExpansion_one M
  have hmem : one ∈ A := ⟨fun _ => 1, hone⟩
  have h := A.starProjection_inner_eq_zero p one hmem
  change ⟪p - q, one⟫_ℝ = 0 at h
  rw [inner_sub_left, real_inner_comm one p, real_inner_comm one q] at h
  change _ - _ = 0 at h
  exact ((stokesConstantPressure_inner Ω q).symm.trans
    ((sub_eq_zero.mp h).symm.trans (stokesConstantPressure_inner Ω p)))

/-- Testing a cellwise constant pressure against an ambient $L^2$ field
weights the physical cell integrals of that field by the cell constants. -/
theorem stokesTetrahedronCellConstantExpansion_inner (c : I → ℝ) (d : StokesPressure Ω) :
    let _ := Fintype.ofFinite I
    ⟪stokesTetrahedronCellConstantExpansion M c, d⟫_ℝ =
      ∑ i : I, c i * (∫ x in K i, d x) := by
  let _ := Fintype.ofFinite I
  rw [L2.inner_eq_integral_mul, (stokesPartition M).integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_congr_ae ((stokesTetrahedronCellConstantExpansion_ae M c i).mono
    fun x hx => congrArg (· * d x) hx), integral_const_mul]

/-- Matching the physical cell divergence moments of a cellwise constant
pressure gives its exact coarse pressure test. -/
theorem stokesTetrahedron_pressureForm_eq_norm_sq_of_cellMoments
    {q : StokesPressure Ω} (hq : q ∈ stokesTetrahedronCellConstants M)
    (v : StokesVelocity Ω)
    (hm : ∀ i : I, (∫ x in K i, stokesDivergence Ω v x) = ∫ x in K i, q x) :
    stokesPressureForm Ω q v = ‖q‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := hq
  rw [← real_inner_self_eq_norm_sq]
  change ⟪stokesTetrahedronCellConstantExpansion M c, stokesDivergence Ω v⟫_ℝ =
    ⟪stokesTetrahedronCellConstantExpansion M c, stokesTetrahedronCellConstantExpansion M c⟫_ℝ
  rw [stokesTetrahedronCellConstantExpansion_inner M c (stokesDivergence Ω v),
    stokesTetrahedronCellConstantExpansion_inner M c (stokesTetrahedronCellConstantExpansion M c)]
  simp only [hm]


/-! ### Physical divergence transfer on the connected facet graph -/

private def cellIndicator (i : I) : I → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

private def cellPressureMoment (i : I) : StokesPressure Ω →L[ℝ] ℝ :=
  innerSL ℝ (stokesTetrahedronCellConstantExpansion M (cellIndicator i))

private theorem cellPressureMoment_apply (i : I) (q : StokesPressure Ω) :
    cellPressureMoment M i q = ∫ x in K i, q x := by
  classical
  let _ := Fintype.ofFinite I
  change ⟪stokesTetrahedronCellConstantExpansion M (cellIndicator i), q⟫_ℝ = _
  rw [stokesTetrahedronCellConstantExpansion_inner M, Finset.sum_eq_single i]
  · simp [cellIndicator]
  · intro j _ hji
    simp [cellIndicator, hji]
  · simp

/-- The physical divergence integrals on all tetrahedra, assembled as a linear map. -/
def stokesTetrahedronCellDivergenceMoments : StokesVelocity Ω →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => ((cellPressureMoment M i).comp (stokesDivergence Ω)).toLinearMap

/-- A cell component of the moment map is the integral of the actual weak divergence. -/
theorem stokesTetrahedronCellDivergenceMoments_apply (v : StokesVelocity Ω) (i : I) :
    stokesTetrahedronCellDivergenceMoments M v i = ∫ x in K i, stokesDivergence Ω v x :=
  cellPressureMoment_apply M i (stokesDivergence Ω v)

private theorem exists_facet_unit_transfer (F : StokesTetrahedronInteriorFace M) :
    ∃ v : stokesTetrahedronP2StarVelocity M,
      stokesTetrahedronCellDivergenceMoments M v.val =
        cellIndicator F.left - cellIndicator F.right := by
  classical
  let n := stokesTetrahedronFaceOutwardNormal M F.left F.leftOpposite
  let v : stokesTetrahedronP2StarVelocity M := ⟨(F.velocity n).val, F.velocity_mem_p2Star n⟩
  let s := (9 / 20) * stokesTetrahedronFaceArea M F.left F.leftOpposite
  have hs : 0 < s := mul_pos (by norm_num) (stokesTetrahedronFaceArea_pos M _ _)
  let d := stokesTetrahedronCellDivergenceMoments M
  have hl : d v.val F.left = s := by
    change stokesTetrahedronCellDivergenceMoments M (F.velocity n).val F.left = s
    rw [stokesTetrahedronCellDivergenceMoments_apply, F.velocity_integral_divergence_left_eq_area,
      real_inner_self_eq_norm_sq, (stokesTetrahedronFaceOutwardNormal_geometry M
        F.left F.leftOpposite).1]
    simp [s]
  have hr : d v.val F.right = -s := by
    dsimp only [d, v] at hl ⊢
    rw [stokesTetrahedronCellDivergenceMoments_apply] at hl ⊢
    exact (F.velocity_integral_divergence_balance n).trans (congrArg Neg.neg hl)
  refine ⟨s⁻¹ • v, ?_⟩
  change d (s⁻¹ • v.val) = _
  rw [map_smul]
  funext j
  change s⁻¹ * d v.val j = cellIndicator F.left j - cellIndicator F.right j
  by_cases hleft : j = F.left
  · subst j
    rw [hl, inv_mul_cancel₀ hs.ne']
    simp [cellIndicator, F.distinct]
  by_cases hright : j = F.right
  · subst j
    rw [hr, mul_neg, inv_mul_cancel₀ hs.ne']
    simp [cellIndicator, F.distinct.symm]
  have hz : d v.val j = 0 := by
    apply (stokesTetrahedronCellDivergenceMoments_apply M _ j).trans
    exact integral_eq_zero_of_ae (F.velocity_divergence_ae_zero n hleft hright)
  simp [hz, cellIndicator, hleft, hright]

private theorem exists_walk_unit_transfer {i j : I}
    (w : (stokesTetrahedronInteriorFacetGraph M).Walk i j) :
    ∃ v : stokesTetrahedronP2StarVelocity M,
      stokesTetrahedronCellDivergenceMoments M v.val =
        cellIndicator i - cellIndicator j := by
  induction w with
  | nil =>
      exact ⟨0, by rw [Submodule.coe_zero, map_zero, sub_self]⟩
  | @cons i j k e _ ih =>
      have he : ∃ v : stokesTetrahedronP2StarVelocity M,
          stokesTetrahedronCellDivergenceMoments M v.val =
            cellIndicator i - cellIndicator j := by
        obtain ⟨F, hF | hF⟩ := e
        · rw [← hF.1, ← hF.2]
          exact exists_facet_unit_transfer M F
        · rw [← hF.1, ← hF.2]
          obtain ⟨v, hv⟩ := exists_facet_unit_transfer M F
          exact ⟨-v, by rw [Submodule.coe_neg, map_neg, hv, neg_sub]⟩
      obtain ⟨v, hv⟩ := he
      obtain ⟨z, hz⟩ := ih
      exact ⟨v + z, by rw [Submodule.coe_add, map_add, hv, hz, sub_add_sub_cancel]⟩

set_option maxHeartbeats 1500000 in
-- The assembled linear transfer takes values in the enriched Sobolev subtype.
/-- On a fixed connected mesh, transport each cell moment along facet walks to a
root cell. Zero total mass cancels the root contribution. The resulting lift
has a finite Dirichlet-energy bound which can depend on the mesh. -/
theorem stokesTetrahedronP2Star_finiteMeshCoarseLift
    (hconn : (stokesTetrahedronInteriorFacetGraph M).Connected) :
    ∃ D > 0, ∀ q : StokesPressure Ω, (∫ x in (Ω : Set V), q x) = 0 →
      ∃ w : stokesTetrahedronP2StarVelocity M,
        stokesVelocityForm Ω w.val w.val ≤ D * ‖q‖ ^ 2 ∧
        ∀ i : I, (∫ x in K i, stokesDivergence Ω w.val x) = ∫ x in K i, q x := by
  classical
  let _ := Fintype.ofFinite I
  let _ := finiteVolume M
  obtain ⟨root⟩ := hconn.nonempty
  let X := stokesTetrahedronP2StarVelocity M
  choose w hw using fun i : I => exists_walk_unit_transfer M (hconn i root).some
  let L : StokesPressure Ω →L[ℝ] X := ∑ i : I, (cellPressureMoment M i).smulRight (w i)
  let D := 1 + ‖stokesVelocityForm Ω‖ * ‖L‖ ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, fun q hq => ⟨L q, ?_, ?_⟩⟩
  · have hnorm : ‖L q‖ ≤ ‖L‖ * ‖q‖ := L.le_opNorm q
    change stokesVelocityForm Ω (L q).val (L q).val ≤ D * ‖q‖ ^ 2
    calc
      _ ≤ ‖stokesVelocityForm Ω‖ * ‖L q‖ * ‖L q‖ :=
        (le_abs_self _).trans ((stokesVelocityForm Ω).le_opNorm₂ _ _)
      _ = ‖stokesVelocityForm Ω‖ * ‖L q‖ ^ 2 := by ring
      _ ≤ ‖stokesVelocityForm Ω‖ * (‖L‖ * ‖q‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg _)
      _ ≤ D * ‖q‖ ^ 2 := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  · have hm (i : I) : cellPressureMoment M i q = ∫ x in K i, q x :=
      cellPressureMoment_apply M i q
    have hsum : (∑ i : I, cellPressureMoment M i q) = 0 := by
      simp only [hm]
      rw [← stokesConstantPressure_inner] at hq
      rw [← stokesTetrahedronCellConstantExpansion_one M,
        stokesTetrahedronCellConstantExpansion_inner M] at hq
      simpa only [one_mul] using hq
    have hL : L q = ∑ i : I, cellPressureMoment M i q • w i := by
      simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    have htransfer : stokesTetrahedronCellDivergenceMoments M (L q).val =
        ∑ i : I, cellPressureMoment M i q • (cellIndicator i - cellIndicator root) := by
      rw [hL, Submodule.coe_sum, map_sum]
      simp only [Submodule.coe_smul, map_smul, hw]
    intro j
    rw [← stokesTetrahedronCellDivergenceMoments_apply, htransfer]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero, Finset.sum_eq_single j]
    · simp [cellIndicator, hm]
    · intro i _ hij
      simp [cellIndicator, Ne.symm hij]
    · simp


set_option maxHeartbeats 1500000 in
-- The coarse projection and the two physical normed subtypes elaborate together.
/-- A family-uniform coarse divergence lift with bounded Dirichlet energy
suffices for the full gauged inf–sup bound. The lift is required to reproduce
every physical cell moment of its mean-zero cellwise constant datum. -/
theorem stokesTetrahedronP2StarPMinusOne_uniformInfSup_of_coarseLift
    (hb : Bornology.IsBounded (Ω : Set V)) {σ : ℝ} (hσ : 0 < σ)
    {D : ℝ} (hD : 0 ≤ D)
    (hcoarse : ∀ {J : Type u} [Finite J] (N : PoissonTetrahedralMesh Ω J),
      (stokesTetrahedronInteriorFacetGraph N).Connected →
      (∀ i, ‖(N.linear i).toContinuousLinearMap‖ *
        ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ q ∈ stokesTetrahedronCellConstants N,
        (∫ x in (Ω : Set V), q x) = 0 →
        ∃ w : stokesTetrahedronP2StarVelocity N,
          stokesVelocityForm Ω w.val w.val ≤ D * ‖q‖ ^ 2 ∧
          ∀ i : J, (∫ x in (N.partition.cell i : Set V), stokesDivergence Ω w.val x) =
            ∫ x in (N.partition.cell i : Set V), q x) :
    ∃ β > 0, ∀ {J : Type u} [Finite J] (N : PoissonTetrahedralMesh Ω J),
      (stokesTetrahedronInteriorFacetGraph N).Connected →
      (∀ i, ‖(N.linear i).toContinuousLinearMap‖ *
        ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      ∀ p : stokesTetrahedronPMinusOneMeanZero N,
        β * ‖p‖ ≤
          ‖(stokesPressureForm Ω p.val).comp (stokesTetrahedronP2StarVelocity N).subtypeL‖ := by
  obtain ⟨C, hC, hlocal⟩ := exists_stokesTetrahedronBubbleFluctuationTest hb hσ
  obtain ⟨R, hR, hΩ⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let E := Real.sqrt (D / α)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  obtain ⟨β, hβ, hInf⟩ := macroelementInfSup_of_pressureSplit Ω
    (show 0 < (32 / 105 : ℝ) by norm_num) hC.le hE
  refine ⟨β, hβ, ?_⟩
  intro J _ N hconn hshape p
  let X := stokesTetrahedronP2StarVelocity N
  let Q := stokesTetrahedronPMinusOneMeanZero N
  let A := stokesTetrahedronCellConstants N
  refine hInf X Q A ?_ ?_ p
  · intro q
    exact hlocal N hshape q.val q.property.1
  · intro p
    let q := A.starProjection p.val
    have hq : q ∈ A := A.starProjection_apply_mem _
    have hp0 : (∫ x in (Ω : Set V), p.val x) = 0 :=
      ((mem_stokesTetrahedronPMinusOneMeanZero_iff N p.val).1 p.property).2
    have hq0 : (∫ x in (Ω : Set V), q x) = 0 :=
      (stokesTetrahedronCellConstants_project_integral N p.val).trans hp0
    obtain ⟨w, hw, hmoment⟩ := hcoarse (J := J) N hconn hshape q hq hq0
    refine ⟨w, ?_, stokesTetrahedron_pressureForm_eq_norm_sq_of_cellMoments N hq w.val hmoment⟩
    have ht : w.val ∈ stokesZeroBoundaryVelocity Ω :=
      ((mem_stokesTetrahedronP2StarVelocity_iff N w.val).1 w.property).1
    have he := hcoer w.val ht
    have hs : α * ‖w‖ ^ 2 ≤ D * ‖q‖ ^ 2 := he.trans hw
    change ‖w‖ ≤ E * ‖q‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))).mp
    rw [mul_pow, show E ^ 2 = D / α from Real.sq_sqrt (div_nonneg hD hα.le)]
    have hh : ‖w‖ ^ 2 ≤ (D * ‖q‖ ^ 2) / α :=
      (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hs)
    exact hh.trans_eq (by ring)

end
end ElmanSilvesterWathen.Chapter03
