/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralRectangleTransfer

/-! # A fitted tiling by four-cell quadrilateral macroelements -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter02 Set TopologicalSpace MeasureTheory

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => poissonUniformSquareDomain 3 1
local notation "A" => Fin 2 × Fin 2
local notation "I" => Fin 4 × Fin 4

private theorem one_pos_real : (0 : ℝ) < 1 := zero_lt_one
private theorem two_pos_real : (0 : ℝ) < 2 := by norm_num

private def fineRectangles : PoissonRectanglePartition D I :=
  poissonUniformSquarePartition 3 one_pos_real

private theorem fineMeet : fineRectangles.FaceToFace :=
  (poissonUniformSquareMesh 3 one_pos_real).mesh.meet

private def tileRectangle (a : A) : PoissonRectangle :=
  poissonUniformSquareCell (n := 1) two_pos_real a

private theorem coarse_domain_eq : poissonUniformSquareDomain 1 2 = D := by
  norm_num [poissonUniformSquareDomain]

private def squareHull : PoissonRectangle where
  center := WithLp.toLp 2 ![2, 2]
  width := 4
  height := 4
  width_pos := by norm_num
  height_pos := by norm_num

private theorem square_eq_hull : D = squareHull.cell := by
  apply Opens.ext
  ext x
  rw [poissonUniformSquareDomain, EuclideanSpace.mem_rect, squareHull.mem_cell_iff_coords,
    Fin.forall_fin_two]
  norm_num [squareHull, PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  exact and_assoc.symm

/-- The actual four-by-four fitted quadrilateral mesh of the open square of side four. -/
def stokesQuadrilateralSquareFineMesh : PoissonConvexQuadrilateralMesh D I :=
  PoissonRectanglePartition.toFittedQuadrilateralMesh fineRectangles fineMeet
    (by rw [square_eq_hull, PoissonRectangle.regularOpen_cell])

/-- The four actual open squares of side two partition the physical domain
up to their null interfaces. -/
def stokesQuadrilateralSquareTiling : StokesElementPartition D A where
  cell a := (tileRectangle a).cell
  cell_le a := coarse_domain_eq ▸ (poissonUniformSquarePartition 1 two_pos_real).cell_le a
  cover := coarse_domain_eq ▸ (poissonUniformSquarePartition 1 two_pos_real).ae_union
  disjoint := fun _ _ hij =>
    ((poissonUniformSquarePartition 1 two_pos_real).pairwise_disjoint hij).aedisjoint

private def subcellAxis (a j : Fin 2) : Fin 4 := ⟨2 * a.val + j.val, by omega⟩

private theorem subcellAxis_injective (a : Fin 2) : Function.Injective (subcellAxis a) := by
  intro j k h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 2 * a.val + j.val = 2 * a.val + k.val at he
  omega

private def subcell (a : A) : A ↪ I where
  toFun j := (subcellAxis a.1 j.1, subcellAxis a.2 j.2)
  inj' := fun _ _ h => Prod.ext
    (subcellAxis_injective a.1 (congrArg Prod.fst h))
    (subcellAxis_injective a.2 (congrArg Prod.snd h))

private theorem subcell_closed_coords (a j : A) (x : V) :
    x ∈ closure ((fineRectangles.cells (subcell a j)).cell : Set V) ↔
      (2 * (a.1.val : ℝ) + j.1.val ≤ x 0 ∧ x 0 ≤ 2 * (a.1.val : ℝ) + j.1.val + 1) ∧
      (2 * (a.2.val : ℝ) + j.2.val ≤ x 1 ∧ x 1 ≤ 2 * (a.2.val : ℝ) + j.2.val + 1) := by
  change x ∈ closure ((poissonUniformSquareCell one_pos_real (subcell a j)).cell : Set V) ↔ _
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [poissonUniformSquareCell, subcell, subcellAxis,
    PoissonRectangle.coordLower, PoissonRectangle.coordUpper, Nat.cast_add, Nat.cast_mul]
  constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem tile_closed_coords (a : A) (x : V) :
    x ∈ closure ((tileRectangle a).cell : Set V) ↔
      (2 * (a.1.val : ℝ) ≤ x 0 ∧ x 0 ≤ 2 * (a.1.val : ℝ) + 2) ∧
      (2 * (a.2.val : ℝ) ≤ x 1 ∧ x 1 ≤ 2 * (a.2.val : ℝ) + 2) := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [tileRectangle, poissonUniformSquareCell,
    PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem axisClosed (a : Fin 2) {x : ℝ}
    (hx : 2 * (a.val : ℝ) ≤ x ∧ x ≤ 2 * (a.val : ℝ) + 2) :
    ∃ j : Fin 2, 2 * (a.val : ℝ) + j.val ≤ x ∧ x ≤ 2 * (a.val : ℝ) + j.val + 1 := by
  by_cases h : x ≤ 2 * (a.val : ℝ) + 1
  · refine ⟨0, ?_⟩
    simpa using And.intro hx.1 h
  · refine ⟨1, ?_⟩
    norm_num
    exact ⟨le_of_lt (lt_of_not_ge h), by linarith [hx.2]⟩

private theorem finiteAxis (j : Fin 2) : (j.val : ℝ) ≤ 1 := by
  exact_mod_cast (show j.val ≤ 1 by omega)

private theorem tile_cover (a : A) :
    (⋃ j : A, closure ((fineRectangles.cells (subcell a j)).cell : Set V)) =
      closure ((tileRectangle a).cell : Set V) := by
  ext x
  rw [mem_iUnion, tile_closed_coords]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ := (subcell_closed_coords a j x).mp hj
    exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) j.1.val], by linarith [finiteAxis j.1]⟩,
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.2.val], by linarith [finiteAxis j.2]⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := axisClosed a.1 hx
    obtain ⟨j, hj⟩ := axisClosed a.2 hy
    exact ⟨(i, j), (subcell_closed_coords a (i, j) x).mpr ⟨hi, hj⟩⟩

private def tileRectangles (a : A) :
    PoissonRectanglePartition (stokesQuadrilateralSquareTiling.cell a) A :=
  PoissonRectanglePartition.ofFitted (fun j => fineRectangles.cells (subcell a j))
    (fun _ _ hj => fineRectangles.pairwise_disjoint fun h => hj ((subcell a).injective h))
    (by rw [tile_cover, PoissonRectangle.regularOpen_cell]; rfl)

private theorem tileMeet (a : A) : (tileRectangles a).FaceToFace := by
  intro i j hij x hi hj
  exact fineMeet (subcell a i) (subcell a j) (fun h => hij ((subcell a).injective h)) x hi hj

/-- Each macroelement carries the actual four-cell fitted mesh of its own open tile. -/
def stokesQuadrilateralSquareTileMesh (a : A) :
    PoissonConvexQuadrilateralMesh (stokesQuadrilateralSquareTiling.cell a) A :=
  PoissonRectanglePartition.toFittedQuadrilateralMesh (tileRectangles a) (tileMeet a)
    (PoissonRectangle.regularOpen_cell (tileRectangle a))

/-- The square tiling instantiates the matching-chart hypothesis, including
the explicit injection sending tile cells to their ambient fine cells. -/
def stokesQuadrilateralSquareTileEmbedding (a : A) :
    StokesQuadrilateralPatchEmbedding stokesQuadrilateralSquareFineMesh
      (stokesQuadrilateralSquareTileMesh a) where
  domain_le := stokesQuadrilateralSquareTiling.cell_le a
  fine := subcell a
  vertex_eq _ := rfl


/-- Integer division of the two fine-cell grid coordinates gives its macrotile. -/
def stokesQuadrilateralSquareTileOwner (i : I) : A :=
  (⟨i.1.val / 2, by omega⟩, ⟨i.2.val / 2, by omega⟩)

/-- The physical tile embeddings assign each ambient fine cell to exactly
the macrotile specified by its two grid coordinates. -/
theorem stokesQuadrilateralSquareTileOwner_eq_iff (i : I) (a : A) :
    stokesQuadrilateralSquareTileOwner i = a ↔
      i ∈ Set.range (stokesQuadrilateralSquareTileEmbedding a).fine := by
  constructor
  · intro h
    have hx := congrArg (fun j : A => j.1.val) h
    have hy := congrArg (fun j : A => j.2.val) h
    change i.1.val / 2 = a.1.val at hx
    change i.2.val / 2 = a.2.val at hy
    refine ⟨(⟨i.1.val % 2, by omega⟩, ⟨i.2.val % 2, by omega⟩), Prod.ext ?_ ?_⟩
    · apply Fin.ext
      change 2 * a.1.val + i.1.val % 2 = i.1.val
      omega
    · apply Fin.ext
      change 2 * a.2.val + i.2.val % 2 = i.2.val
      omega
  · rintro ⟨j, rfl⟩
    apply Prod.ext
    · apply Fin.ext
      change (2 * a.1.val + j.1.val) / 2 = a.1.val
      omega
    · apply Fin.ext
      change (2 * a.2.val + j.2.val) / 2 = a.2.val
      omega

/-- On the explicit four-macroelement tiling a physical homogeneous mapped
Q₂ test preserves the smooth velocity’s integrated weak divergence on each
macrotile, with an H¹ bound from the continuous Dirichlet coercivity. -/
theorem stokesQuadrilateralSquareTiling_smoothConservativeTransfer :
    ∃ K > 0, ∀ u : stokesZeroBoundaryVelocity D, u ∈ stokesSmoothZeroBoundaryVelocities D →
      ∃ v : stokesQuadrilateralQ2VelocitySpace stokesQuadrilateralSquareFineMesh,
        ‖v‖ ≤ K * ‖u‖ ∧
        ∀ a, (∫ x in (stokesQuadrilateralSquareTiling.cell a : Set V), stokesDivergence D v x) =
          ∫ x in (stokesQuadrilateralSquareTiling.cell a : Set V), stokesDivergence D u x := by
  have hb : Bornology.IsBounded (D : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  let _ : IsFiniteMeasure (volume.restrict (D : Set V)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨α, hα, hc⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents (d := 1)
    hb (stokesZeroBoundaryVelocity D) fun v k => v.property k
  let R := fineRectangles.diagonalMesh fineMeet
  let S := fineRectangles.diagonalSideRefinement fineMeet
  have ha (i : I) : (R.cells i).aspect ≤ 1 := by
    change (poissonUniformSquareCell one_pos_real i).aspect ≤ 1
    norm_num [PoissonRectangle.aspect, poissonUniformSquareCell]
  refine ⟨496 * 1 / Real.sqrt α, by positivity, fun u hu => ?_⟩
  obtain ⟨v, hn, hv⟩ := stokesFittedQuadrilateral_smoothConservativeTransfer
    R stokesQuadrilateralSquareFineMesh S
    (by rw [square_eq_hull, PoissonRectangle.regularOpen_cell])
    (fun _ => rfl) zero_le_one hα ha (fun v hv => hc ⟨v, hv⟩) u hu
  exact ⟨v, hn, fun a => (stokesQuadrilateralSquareTileEmbedding a).integratedDivergence_eq
    v u (fun j => hv _)⟩

end
end ElmanSilvesterWathen.Chapter03
