/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickNodalSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodScaledCell
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04

/-! # Physical pressure kernel from overlapping Cartesian Taylor–Hood plates -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H₀" Ω => SobolevEuclideanZero 3 1 2 Ω
local notation "mΩ" Ω => volume.restrict (Ω : Set V)

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)
local notation "E₁" => M.nodalAssembly poissonQ1BrickFamily
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily
local notation "K" i => (M.partition.cell i : Set V)

/-- The local quadratic slot of a plate interior node on one of its four cells. -/
def stokesBrickPlateLocalNode (i j : Fin 3) (c : Fin 2 × Fin 2) :
    Option (Fin 3 → Fin 3) := do
  let u ← stokesTwoCellQ2LocalNode i c.1
  let v ← stokesTwoCellQ2LocalNode j c.2
  return ![1, u, v]

/-- A plate in a fitted brick mesh, with physical cell charts, pressure
vertex identifications, and the restrictions of its nine actual free
quadratic nodal hats. Its hats have no support on the other open cells. -/
structure StokesBrickTaylorHoodPlatePatch where
  cell : (Fin 2 × Fin 2) ↪ I
  width : StokesBrickPlateWidths
  lower : (Fin 2 × Fin 2) → Fin 3 → ℝ
  cell_eq : ∀ c, M.partition.cell (cell c) =
    axisBox (lower c) (lower c + ![width.thin, width.first c.1, width.second c.2])
  vertex : Fin 2 → Fin 3 → Fin 3 → (E₁).nodes
  vertex_eq : ∀ c (b : Fin 3 → Fin 2), (E₁).nodeIndex (cell c) b =
    vertex (b 0) (stokesTwoCellQ1Vertex c.1 (b 1)) (stokesTwoCellQ1Vertex c.2 (b 2))
  pressure_shape : ∀ c b,
    EqOn ((E₁).shape (cell c) b)
      (stokesUnitBrickQ1Shape b ∘ stokesBrickUnitCoordinates (lower c)
        ![width.thin, width.first c.1, width.second c.2]) (K (cell c))
  test : Fin 3 → Fin 3 → (E₂).freeNodes
  test_on : ∀ i j c, EqOn ((E₂).nodalHat (test i j))
    ((stokesBrickPlateLocalNode i j c).elim 0 (fun a =>
      stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates (lower c)
        ![width.thin, width.first c.1, width.second c.2])) (K (cell c))
  test_off : ∀ i j e, e ∉ range cell → EqOn ((E₂).nodalHat (test i j)) 0 (K e)

/-- Two plates share an actual global pressure vertex. -/
def StokesBrickTaylorHoodPlatePatch.Overlap (P Q : StokesBrickTaylorHoodPlatePatch M) : Prop :=
  ∃ a i j b k l, P.vertex a i j = Q.vertex b k l

/-- A whole-cell cover with a connected shared-pressure-vertex relation.
The tests and restrictions come from the fitted physical meshes. -/
structure StokesBrickTaylorHoodPlateCover (A : Type*) [Nonempty A] where
  plate : A → StokesBrickTaylorHoodPlatePatch M
  covers : ∀ e : I, ∃ z c, (plate z).cell c = e
  connected : ∀ z w, Relation.ReflTransGen (fun u v => (plate u).Overlap M (plate v)) z w

variable [Finite I]

private theorem pressureMemLp (q : (E₁).nodes → ℝ) : MemLp ((E₁).expansion q) 2 (mΩ Ω) :=
  ((E₁).interpolate_memSobolev (by decide) _ 2).memLp

/-- The physical continuous trilinear pressure in volume $L^2$ with its
unrestricted physical vertex coefficients. -/
def stokesBrickTaylorHoodPressure : ((E₁).nodes → ℝ) →ₗ[ℝ] StokesPressure Ω where
  toFun q := (pressureMemLp M q).toLp ((E₁).expansion q)
  map_add' x y := by
    exact ((pressureMemLp M (x + y)).toLp_congr
      ((pressureMemLp M x).add (pressureMemLp M y))
      (Filter.EventuallyEq.of_eq (map_add (E₁).expansion x y))).trans
      ((pressureMemLp M x).toLp_add (pressureMemLp M y))
  map_smul' t x := by
    exact ((pressureMemLp M (t • x)).toLp_congr ((pressureMemLp M x).const_smul t)
      (Filter.EventuallyEq.of_eq (map_smul (E₁).expansion t x))).trans
      (MemLp.toLp_const_smul t (pressureMemLp M x))

/-- The actual homogeneous triquadratic velocity test space uses the three
componentwise free nodal expansions. -/
def stokesBrickTaylorHoodVelocity : Submodule ℝ (StokesVelocity Ω) :=
  ⨅ i : Fin 3, (((E₂).space (by decide)).map (H₀ Ω).subtype).comap (PiLp.projₗ 2 _ i)

private def partition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

/-- The physical homogeneous Sobolev hat at a free quadratic node. -/
def stokesBrickTaylorHoodScalarHat (z : (E₂).freeNodes) : H₀ Ω :=
  (E₂).freeExpansion (by decide) (Pi.single z 1)

/-- An actual free scalar hat in one component is a homogeneous Q₂ test. -/
theorem stokesBrickTaylorHoodScalarHat_single_mem (z : (E₂).freeNodes) (a : Fin 3) :
    PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M z).val ∈ stokesBrickTaylorHoodVelocity M := by
  classical
  rw [stokesBrickTaylorHoodVelocity, Submodule.mem_iInf]
  intro i
  change (PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M z).val : StokesVelocity Ω) i ∈
    ((E₂).space (by decide)).map (H₀ Ω).subtype
  by_cases h : a = i
  · subst i
    rw [PiLp.single_eq_same]
    exact ⟨stokesBrickTaylorHoodScalarHat M z, ⟨_, rfl⟩, rfl⟩
  · rw [PiLp.single_eq_of_ne 2 (Ne.symm h)]
    exact Submodule.zero_mem _

/-- The physical Q₁ pressure on an open cell has its actual nodal expansion. -/
theorem stokesBrickTaylorHoodPressure_ae_cell (q : (E₁).nodes → ℝ) (e : I) :
    (stokesBrickTaylorHoodPressure M q : V → ℝ) =ᵐ[volume.restrict (K e)]
      fun x => ∑ b, q ((E₁).nodeIndex e b) * (E₁).shape e b x := by
  have hμ := Measure.restrict_mono (M.partition.cell_le e) (μ := (volume : Measure V)) le_rfl
  refine ((pressureMemLp M q).coeFn_toLp.filter_mono (ae_mono hμ)).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx
  change (E₁).interpolate ((E₁).nodeData q) x = _
  rw [(E₁).interpolate_eqOn _ e (subset_closure hx), nodalInterp_apply]
  exact Finset.sum_congr rfl fun b _ => by
    rw [show (E₁).node e b = ((E₁).nodeIndex e b : V) from rfl,
      (E₁).nodeData_at, smul_eq_mul, mul_comm]

/-- The physical Sobolev hat has the fitted nodal representative on each cell. -/
theorem stokesBrickTaylorHoodScalarHat_ae_cell (z : (E₂).freeNodes) (e : I) :
    fn (stokesBrickTaylorHoodScalarHat M z).val =ᵐ[volume.restrict (K e)] (E₂).nodalHat z :=
  ((E₂).freeExpansion_ae_eq (by decide) (Pi.single z 1)).filter_mono
    (ae_mono (Measure.restrict_mono (M.partition.cell_le e) le_rfl))

omit [Finite I] in
private theorem ae_of_eqOn_cell {f g : V → ℝ} {e : I} (h : EqOn f g (K e)) :
    f =ᵐ[volume.restrict (K e)] g := by
  filter_upwards [ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx
  exact h hx

/-- The normalized physical Q₂ shape is continuously differentiable. -/
theorem stokesBrickScaledQ2Shape_contDiff (l h : Fin 3 → ℝ) (a : Fin 3 → Fin 3) :
    ContDiff ℝ 1 (stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates l h) := by
  change ContDiff ℝ 1 (fun x : V =>
    ∏ k, (stokesUnitP2Polynomial (a k)).eval ((x k - l k) / h k))
  apply contDiff_prod
  intro k _
  exact (Polynomial.contDiff_eval _ _).comp
    ((((EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff).sub contDiff_const).div_const (h k))


private def widths (w : StokesBrickPlateWidths) (c : Fin 2 × Fin 2) : Fin 3 → ℝ :=
  ![w.thin, w.first c.1, w.second c.2]

private theorem widths_pos (w : StokesBrickPlateWidths) (c : Fin 2 × Fin 2) (k : Fin 3) :
    0 < widths w c k := by
  fin_cases k <;> simp [widths, w.thin_pos, w.first_pos, w.second_pos]

private def pressureIndices : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun b := ![b.1, b.2.1, b.2.2]
  invFun b := (b 0, b 1, b 2)
  left_inv b := by obtain ⟨x, y, z⟩ := b; rfl
  right_inv b := by funext k; fin_cases k <;> rfl

private def cellMoment (w : StokesBrickPlateWidths) (c : Fin 2 × Fin 2)
    (a i j : Fin 3) (b : Fin 3 → Fin 2) : ℝ :=
  (stokesBrickPlateLocalNode i j c).elim 0 (fun t =>
    ∏ k, stokesBrickScaledAxisMoment (decide (a = k)) (widths w c k) (t k) (b k))

private theorem cellMoment_eq (w : StokesBrickPlateWidths) (c : Fin 2 × Fin 2)
    (a i j : Fin 3) (b : Fin 3 → Fin 2) :
    cellMoment w c a i j b =
      stokesBrickScaledAxisMoment (decide (a = 0)) w.thin 1 (b 0) *
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 1)) (w.first c.1))
        i c.1 (b 1) *
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 2)) (w.second c.2))
        j c.2 (b 2) := by
  cases h₁ : stokesTwoCellQ2LocalNode i c.1 <;>
    cases h₂ : stokesTwoCellQ2LocalNode j c.2 <;>
    simp [cellMoment, stokesBrickPlateLocalNode, stokesTwoCellP2P1LocalMoment, h₁, h₂,
      widths, Fin.prod_univ_three]

private theorem plateRow_eq_cells (w : StokesBrickPlateWidths)
    (p : Fin 2 → Fin 3 → Fin 3 → ℝ) (a i j : Fin 3) :
    stokesBrickTaylorHoodScaledPlateRow w p a i j =
      ∑ c : Fin 2 × Fin 2, ∑ b : Fin 3 → Fin 2, cellMoment w c a i j b *
        p (b 0) (stokesTwoCellQ1Vertex c.1 (b 1)) (stokesTwoCellQ1Vertex c.2 (b 2)) := by
  let f (c₁ c₂ b₀ b₁ b₂ : Fin 2) : ℝ :=
    stokesBrickScaledAxisMoment (decide (a = 0)) w.thin 1 b₀ *
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 1)) (w.first c₁))
        i c₁ b₁ *
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 2)) (w.second c₂))
        j c₂ b₂ * p b₀ (stokesTwoCellQ1Vertex c₁ b₁) (stokesTwoCellQ1Vertex c₂ b₂)
  calc
    _ = ∑ b₀, ∑ c₁, ∑ b₁, ∑ c₂, ∑ b₂, f c₁ c₂ b₀ b₁ b₂ := by
      unfold stokesBrickTaylorHoodScaledPlateRow
      simp only [f, Finset.mul_sum, mul_assoc]
    _ = ∑ c₁, ∑ c₂, ∑ b₀, ∑ b₁, ∑ b₂, f c₁ c₂ b₀ b₁ b₂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      calc
        _ = ∑ b₀, ∑ c₂, ∑ b₁, ∑ b₂, f c₁ c₂ b₀ b₁ b₂ := by
          exact Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      let g (b : Fin 3 → Fin 2) : ℝ := cellMoment w (c₁, c₂) a i j b *
        p (b 0) (stokesTwoCellQ1Vertex c₁ (b 1)) (stokesTwoCellQ1Vertex c₂ (b 2))
      change _ = ∑ b, g b
      rw [← pressureIndices.sum_comp g, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, g, cellMoment_eq]
      rfl

private theorem cellMoment_pairing (lo : Fin 3 → ℝ)
    (w : StokesBrickPlateWidths) (c : Fin 2 × Fin 2)
    (a i j : Fin 3) (b : Fin 3 → Fin 2) :
    216 * (∫ x in (axisBox lo (lo + widths w c) : Set V),
      stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates lo (widths w c) x) *
        fderiv ℝ ((stokesBrickPlateLocalNode i j c).elim 0 (fun t =>
          stokesUnitBrickQ2Shape t ∘ stokesBrickUnitCoordinates lo (widths w c))) x (single a 1)) =
      cellMoment w c a i j b := by
  cases h : stokesBrickPlateLocalNode i j c with
  | none => simp [cellMoment, h, Pi.zero_def]
  | some t =>
    simp only [h, Option.elim_some, cellMoment]
    simp_rw [mul_comm (stokesUnitBrickQ1Shape b _)]
    rw [stokesBrickScaledCell_pairing _ _ (widths_pos w c)]
    simp only [Fin.prod_univ_three]
    ring

private theorem physicalCell_integral (P : StokesBrickTaylorHoodPlatePatch M)
    (q : (E₁).nodes → ℝ) (a i j : Fin 3) (c : Fin 2 × Fin 2) :
    216 * (∫ x in K (P.cell c), stokesBrickTaylorHoodPressure M q x *
      weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val (MultiIndexLE.single a) x) =
      ∑ b : Fin 3 → Fin 2, cellMoment P.width c a i j b * q ((E₁).nodeIndex (P.cell c) b) := by
  let l := P.lower c
  let h := widths P.width c
  let t := (stokesBrickPlateLocalNode i j c).elim 0
    (fun r => stokesUnitBrickQ2Shape r ∘ stokesBrickUnitCoordinates l h)
  let φ (b : Fin 3 → Fin 2) (x : V) := stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates l h x)
  let D (x : V) := fderiv ℝ t x (single a 1)
  have ht : ContDiff ℝ 1 t := by
    dsimp only [t]
    cases stokesBrickPlateLocalNode i j c with
    | none => exact contDiff_const
    | some r => exact stokesBrickScaledQ2Shape_contDiff l h r
  have he := (stokesBrickTaylorHoodScalarHat_ae_cell M (P.test i j) (P.cell c)).trans
    (ae_of_eqOn_cell M (P.test_on i j c))
  have hd := (partition M).weakDeriv_eq_fderiv (P.cell c)
    (stokesBrickTaylorHoodScalarHat M (P.test i j)).val ht.contDiffOn he a
  have hp := stokesBrickTaylorHoodPressure_ae_cell M q (P.cell c)
  have hI :
      (∫ x in K (P.cell c), stokesBrickTaylorHoodPressure M q x *
          weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val (MultiIndexLE.single a) x) =
      ∫ x in K (P.cell c), ∑ b, q ((E₁).nodeIndex (P.cell c) b) * (φ b x * D x) := by
    apply integral_congr_ae
    filter_upwards [hd, hp, ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet]
      with x hx hg hmem
    rw [hx, hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [P.pressure_shape c b hmem, mul_assoc]
    rfl
  rw [hI, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, mul_left_comm, mul_comm (q _)]
    change (216 * (∫ x in K (P.cell c), φ b x * D x)) * q _ = _
    have hk : (K (P.cell c)) = (axisBox l (l + h) : Set V) :=
      congrArg (fun o : Opens V => (o : Set V)) (P.cell_eq c)
    rw [hk, cellMoment_pairing]
  · intro b _
    have hφ : Continuous (φ b) := by
      change Continuous (fun x : V =>
        ∏ k, (stokesUnitP1Polynomial (b k)).eval ((x k - l k) / h k))
      apply continuous_finsetProd
      intro k _
      exact (Polynomial.continuous _).comp
        (((EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.sub continuous_const).div_const _)
    have hD : Continuous D := (ht.continuous_fderiv (by decide)).clm_apply continuous_const
    exact memLp_one_iff_integrable.1
      ((continuous_const.mul (hφ.mul hD)).memLp_restrict_of_isBounded
        (M.bounded.subset (M.partition.cell_le (P.cell c))) 1)

set_option maxHeartbeats 1800000 in
-- Restrict a physical Sobolev shape and assemble only its four possible cell incidences.
/-- The actual weak-divergence test from a free plate node gives its
scaled plate row. The factor 216 is the common interval normalization. -/
theorem stokesBrickTaylorHoodPlatePatch_row (P : StokesBrickTaylorHoodPlatePatch M)
    (q : (E₁).nodes → ℝ) (a i j : Fin 3) :
    216 * stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q)
      (PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val) =
      stokesBrickTaylorHoodScaledPlateRow P.width (fun b k l => q (P.vertex b k l)) a i j := by
  classical
  let _ := Fintype.ofFinite I
  change 216 * ⟪stokesBrickTaylorHoodPressure M q,
    stokesDivergence Ω
      (PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val)⟫_ℝ = _
  rw [stokesDivergence_single, L2.inner_eq_integral_mul, (partition M).integral_mul_eq_sum,
    Finset.mul_sum, plateRow_eq_cells]
  let f (e : I) := 216 * (∫ x in K e, stokesBrickTaylorHoodPressure M q x *
    weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val (MultiIndexLE.single a) x)
  change (∑ e, f e) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map P.cell)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun c _ => ?_
    change f (P.cell c) = _
    dsimp only [f]
    rw [physicalCell_integral]
    simp only [P.vertex_eq]
  · intro e _ he
    have he' : e ∉ range P.cell := by simpa using he
    have hh := (partition M).weakDeriv_eq_zero e (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
      ((stokesBrickTaylorHoodScalarHat_ae_cell M (P.test i j) e).trans
        (ae_of_eqOn_cell M (P.test_off i j e he'))) a
    unfold f
    rw [show (∫ x in K e, stokesBrickTaylorHoodPressure M q x *
        weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
          (MultiIndexLE.single a) x) = 0 by
      rw [← integral_zero (α := V) (μ := volume.restrict (K e)) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hh] with x hx
      rw [hx, Pi.zero_apply, mul_zero], mul_zero]

/-- Any pressure in the physical velocity test kernel has a single
coefficient value on the entire connected plate cover. -/
theorem stokesBrickTaylorHood_pressureKernel_of_plateCover {A : Type*} [Nonempty A]
    (C : StokesBrickTaylorHoodPlateCover M A) (q : (E₁).nodes → ℝ)
    (hq : ∀ u : stokesBrickTaylorHoodVelocity M,
      stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) u.val = 0) :
    ∃ t : ℝ, ∀ z, q z = t := by
  have hp (z : A) : ∃ t : ℝ, ∀ b i j, q ((C.plate z).vertex b i j) = t := by
    refine (stokesBrickTaylorHoodScaledPlateRows_kernel (C.plate z).width
      (fun b k l => q ((C.plate z).vertex b k l))).1 ?_
    intro a i j
    rw [← stokesBrickTaylorHoodPlatePatch_row M (C.plate z) q a i j]
    rw [hq ⟨_, stokesBrickTaylorHoodScalarHat_single_mem M ((C.plate z).test i j) a⟩, mul_zero]
  choose t ht using hp
  obtain ⟨z⟩ := ‹Nonempty A›
  have ht' (y : A) : t y = t z := by
    induction C.connected z y with
    | refl => rfl
    | tail _ hov hprev =>
      obtain ⟨b, i, j, b', i', j', hv⟩ := hov
      exact ((ht _ b' i' j').symm.trans ((congrArg q hv).symm.trans (ht _ b i j))).trans hprev
  refine ⟨t z, ?_⟩
  rintro ⟨x, ⟨⟨e, b⟩, rfl⟩⟩
  obtain ⟨y, c, rfl⟩ := C.covers e
  change q ((E₁).nodeIndex _ b) = _
  rw [(C.plate y).vertex_eq]
  exact (ht _ _ _ _).trans (ht' y)

/-- The unit-brick trilinear nodal shapes form a partition of unity. -/
theorem stokesUnitBrickQ1Shape_sum (x : V) :
    (∑ b, stokesUnitBrickQ1Shape b x) = 1 := by
  classical
  unfold stokesUnitBrickQ1Shape
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Fin 2) =>
    (stokesUnitP1Polynomial b).eval (x i))]
  have h (k : Fin 3) : (∑ b, (stokesUnitP1Polynomial b).eval (x k)) = 1 := by
    simp [Fin.sum_univ_two, stokesUnitP1Polynomial]
  simp only [h, Finset.prod_const_one]

/-- Common physical Q₁ vertex coefficients reconstruct the constant
pressure on a whole-cell plate cover. -/
theorem stokesBrickTaylorHoodPressure_eq_const_of_plateCover
    {A : Type*} [Nonempty A] (C : StokesBrickTaylorHoodPlateCover M A)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (q : (E₁).nodes → ℝ) (t : ℝ) (ht : ∀ z, q z = t) :
    stokesBrickTaylorHoodPressure M q = t • stokesConstantPressure Ω := by
  classical
  let _ := Fintype.ofFinite I
  apply Lp.ext
  have he : (stokesBrickTaylorHoodPressure M q : V → ℝ) =ᵐ[mΩ Ω] fun _ => t := by
    let f : V → ℝ := stokesBrickTaylorHoodPressure M q
    change f =ᵐ[mΩ Ω] fun _ => t
    rw [M.partition.volume_restrict_eq_sum, ← Measure.sum_fintype]
    change ∀ᵐ x ∂Measure.sum (fun e : I => volume.restrict (K e)), f x = t
    refine Measure.ae_sum_iff.2 (fun e => ?_)
    obtain ⟨z, c, rfl⟩ := C.covers e
    let P := C.plate z
    filter_upwards [stokesBrickTaylorHoodPressure_ae_cell M q (P.cell c),
      ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet] with x hx hmem
    change stokesBrickTaylorHoodPressure M q x = t
    rw [hx]
    have hshape (b : Fin 3 → Fin 2) := P.pressure_shape c b hmem
    simp_rw [ht, hshape, ← Finset.mul_sum]
    change t * (∑ b, stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates (P.lower c)
      (widths P.width c) x)) = t
    rw [stokesUnitBrickQ1Shape_sum, mul_one]
  refine he.trans ?_
  have hone : (stokesConstantPressure Ω : V → ℝ) =ᵐ[mΩ Ω] fun _ => 1 :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [Lp.coeFn_smul t (stokesConstantPressure Ω), hone] with x hx h1
  rw [hx, Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- The homogeneous quadratic test space has actual zero Sobolev trace. -/
theorem stokesBrickTaylorHoodVelocity_le_zeroBoundary :
    stokesBrickTaylorHoodVelocity M ≤ stokesZeroBoundaryVelocity Ω := by
  intro u hu a
  rw [stokesBrickTaylorHoodVelocity, Submodule.mem_iInf] at hu
  have ha := hu a
  obtain ⟨w, _, hw⟩ := ha
  change w.val = u a at hw
  rw [← hw]
  exact w.property

/-- The physical ungauged divergence kernel on the plate cover consists
of the constant pressures. -/
theorem stokesBrickTaylorHood_pressureForm_eq_zero_iff_of_plateCover
    {A : Type*} [Nonempty A] (C : StokesBrickTaylorHoodPlateCover M A)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {B : BoundaryData Ω} (T : B.TraceFamily) (q : (E₁).nodes → ℝ) :
    (∀ u : stokesBrickTaylorHoodVelocity M,
        stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) u.val = 0) ↔
      ∃ t : ℝ, stokesBrickTaylorHoodPressure M q = t • stokesConstantPressure Ω := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := stokesBrickTaylorHood_pressureKernel_of_plateCover M C q h
    exact ⟨t, stokesBrickTaylorHoodPressure_eq_const_of_plateCover M C q t ht⟩
  · rintro ⟨t, ht⟩ u
    have hz : stokesBoundaryTrace Ω T Set.univ u.val = 0 :=
      stokesZeroBoundaryVelocity_le_ker_trace Ω T Set.univ
        (stokesBrickTaylorHoodVelocity_le_zeroBoundary M u.property)
    have hflux := stokesDivergence_integral_eq_zero_of_fullTrace Ω T hz
    have hc : stokesPressureForm Ω (stokesConstantPressure Ω) u.val = 0 :=
      (stokesConstantPressure_inner Ω (stokesDivergence Ω u.val)).trans hflux
    rw [ht, map_smul, smul_apply, hc, smul_zero]

/-- The physical pressure space with zero volume mean and all
continuous trilinear pressure degrees of freedom. -/
def stokesBrickTaylorHoodMeanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    Submodule ℝ (StokesPressure Ω) :=
  LinearMap.range (stokesBrickTaylorHoodPressure M) ⊓ stokesMeanZeroPressure Ω

private instance finiteMeanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    FiniteDimensional ℝ (stokesBrickTaylorHoodMeanZero M) := by
  let _ := Fintype.ofFinite (E₁).nodes
  let Q := LinearMap.range (stokesBrickTaylorHoodPressure M)
  let _ : FiniteDimensional ℝ Q := LinearMap.finiteDimensional_range _
  exact FiniteDimensional.of_injective
    (Submodule.inclusion (show stokesBrickTaylorHoodMeanZero M ≤ Q from inf_le_left))
    (Submodule.inclusion_injective _)

private def gaugedCoupling [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    stokesBrickTaylorHoodMeanZero M →ₗ[ℝ] (stokesBrickTaylorHoodVelocity M →L[ℝ] ℝ) where
  toFun p := (stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL
  map_add' p q := by ext u; simp
  map_smul' t p := by ext u; simp

set_option maxHeartbeats 1500000 in
-- Use finite-dimensional injectivity in the physical L² and H¹ norms.
/-- Each fixed mesh with a connected plate cover has a positive
mean-zero inf–sup constant in the physical velocity and pressure norms. -/
theorem stokesBrickTaylorHood_finiteMeshInfSup_of_plateCover
    {A : Type*} [Nonempty A] (C : StokesBrickTaylorHoodPlateCover M A)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    ∃ β > 0, ∀ p : stokesBrickTaylorHoodMeanZero M,
      β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let F := gaugedCoupling M
  have hk : F.ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro p hp
    have hz : F p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨q, hq⟩ := p.property.1
    have htest (u : stokesBrickTaylorHoodVelocity M) :
        stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) u.val = 0 :=
      hq.symm ▸ congrArg (fun f : stokesBrickTaylorHoodVelocity M →L[ℝ] ℝ => f u) hz
    obtain ⟨t, ht⟩ := stokesBrickTaylorHood_pressureKernel_of_plateCover M C q htest
    have hc := hq.symm.trans (stokesBrickTaylorHoodPressure_eq_const_of_plateCover M C q t ht)
    have hi := (mem_stokesMeanZeroPressure_iff_inner Ω p.val).1 p.property.2
    have hs : ⟪p.val, p.val⟫_ℝ = 0 := calc
      _ = ⟪t • stokesConstantPressure Ω, p.val⟫_ℝ :=
        congrArg (fun q => ⟪q, p.val⟫_ℝ) hc
      _ = 0 := by rw [real_inner_smul_left, hi, mul_zero]
    exact (Submodule.mem_bot ℝ).2 (Subtype.ext (inner_self_eq_zero.mp hs))
  obtain ⟨L, hL, hb⟩ := LinearMap.exists_antilipschitzWith F hk
  have hpos : 0 < (L : ℝ) := hL
  refine ⟨(L : ℝ)⁻¹, inv_pos.2 hpos, fun p => ?_⟩
  have hp := hb.le_mul_dist p 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hp
  change (L : ℝ)⁻¹ * ‖p‖ ≤ ‖F p‖
  rw [← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
  exact hp

end
end ElmanSilvesterWathen.Chapter03
