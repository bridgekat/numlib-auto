/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FittedHorizontalStreamlineHierarchy

/-! # Four-directional line smoothing for physical variable-wind multigrid -/

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Matrix MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V} {I : Type*}

/-- Vertical lines are the physical horizontal coordinates of the free nodes. -/
def fittedQ1VerticalLine (D : PoissonQ1MeshData Ω I) :=
  Set.range fun i : fittedQ1FreeNode D => i.val.val 0

instance (D : PoissonQ1MeshData Ω I) : LinearOrder (fittedQ1VerticalLine D) :=
  inferInstanceAs (LinearOrder (Set.range _))

instance (priority := 1100) (D : PoissonQ1MeshData Ω I) : DecidableEq (fittedQ1VerticalLine D) :=
  (inferInstance : LinearOrder (fittedQ1VerticalLine D)).toDecidableEq

/-- The vertical line containing the given free physical node. -/
def fittedQ1VerticalLabel (D : PoissonQ1MeshData Ω I) (i : fittedQ1FreeNode D) :
    fittedQ1VerticalLine D := ⟨i.val.val 0, ⟨i, rfl⟩⟩

instance [Fintype I] (D : PoissonQ1MeshData Ω I) : Fintype (fittedQ1VerticalLine D) :=
  Fintype.ofSurjective (fittedQ1VerticalLabel D) (fun ⟨_, i, he⟩ => ⟨i, Subtype.ext he⟩)

variable [Fintype I] (D : PoissonQ1MeshData Ω I)

local notation "N" => fittedQ1FreeNode D
local notation "U" => EuclideanSpace ℝ N

/-- The four inverse line factors have the order up, right, down, left.
The down and left factors use the reverse orders of the same physical lines. -/
def fittedQ1DirectionalLineResponse (F : Matrix N N ℝ) : Fin 4 → Module.End ℝ U :=
  ![flowLineResponse (fittedQ1HorizontalLabel D) F,
    flowLineResponse (fittedQ1VerticalLabel D) F,
    flowLineResponse (OrderDual.toDual ∘ fittedQ1HorizontalLabel D) F,
    flowLineResponse (OrderDual.toDual ∘ fittedQ1VerticalLabel D) F]

/-- The presmoothing response runs the four line solves of (7.37)
in upward, rightward, downward and leftward order. -/
def fittedQ1FourDirectionPre (F : Matrix N N ℝ) : Module.End ℝ U :=
  let R := fittedQ1DirectionalLineResponse D F
  fourDirectionalBlockSweep F.toEuclideanLin (R 0) (R 1) (R 2) (R 3)

/-- The postsmoothing response runs the same line solves in reverse order. -/
def fittedQ1FourDirectionPost (F : Matrix N N ℝ) : Module.End ℝ U :=
  let R := fittedQ1DirectionalLineResponse D F
  fourDirectionalBlockSweep F.toEuclideanLin (R 3) (R 2) (R 1) (R 0)

/-- The fitted positive streamline quadratic supplies nonsingular exact
line blocks for any physical line ordering, including all four directions. -/
theorem fittedQ1Streamline_lineBlock_isUnit {β : Type*} [DecidableEq β] (p : N → β)
    {ε L : ℝ} (hε : 0 < ε)
    {B : BoundaryData Ω} {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (hP : ∀ u ∈ D.free, ‖poissonVolumeValue u‖ ≤ L * gradNorm u)
    (hC : ∀ u ∈ D.free, ε * gradNorm u ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW) u u) :
    IsUnit (blockDiagPart p (fittedQ1StreamlineMatrix D ε (closureWindLp B hW)
      (fittedQ1StreamlineWeight D ε W))) :=
  blockDiagPart_isUnit_of_positive_quadratic _ _
    (fittedQ1StreamlineMatrix_dotProduct_pos D hε (closureWindLp B hW) _
      (fittedQ1StreamlineWeight_nonneg D ε W) hP hC)

variable {Cell : ℕ → Type*} [∀ l, Fintype (Cell l)]

set_option maxHeartbeats 1500000 in
-- The mesh hierarchy retains the physical nodal coefficients at every level.
/-- **Section 7.3.1** of [elman2014finite]. The fitted variable-wind
hierarchy uses true streamline rediscretization with the physical cell
weights, natural prolongation, the exact coarsest inverse, and forward
and reverse four-directional line smoothing on every level. -/
def convectionDiffusionStreamlineMeshHierarchy_variableWind
    (M : ∀ l, PoissonQ1MeshData Ω (Cell l))
    (h : ∀ l, FittedQ1Refines (M (l + 1)) (M l)) (ε : ℝ)
    (B : BoundaryData Ω) {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (M l))) :=
  let F k := fittedQ1StreamlineMatrix (M k) ε (closureWindLp B hW)
    (fittedQ1StreamlineWeight (M k) ε W)
  fittedQ1StreamlineVCycle M h ε B hW
    (fun k => fittedQ1FourDirectionPre (M k) (F k))
    (fun k => fittedQ1FourDirectionPost (M k) (F k)) preSteps postSteps l

set_option maxHeartbeats 1500000 in
-- The coarsest response uses the same independently assembled physical level.
/-- The coarsest response actually solves the rediscretized physical system
under the conforming coercivity and Poincaré hypotheses. -/
theorem fittedQ1FourDirectionVCycle_base_solves
    (M : ∀ l, PoissonQ1MeshData Ω (Cell l))
    (h : ∀ l, FittedQ1Refines (M (l + 1)) (M l)) {ε L : ℝ} (hε : 0 < ε)
    {B : BoundaryData Ω} {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (preSteps postSteps : ℕ → ℕ)
    (hP : ∀ v ∈ (M 0).free, ‖poissonVolumeValue v‖ ≤ L * gradNorm v)
    (hC : ∀ v ∈ (M 0).free,
      ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW) v v)
    (b : EuclideanSpace ℝ (fittedQ1FreeNode (M 0))) :
    let F₀ := fittedQ1StreamlineMatrix (M 0) ε (closureWindLp B hW)
      (fittedQ1StreamlineWeight (M 0) ε W)
    F₀.toEuclideanLin (convectionDiffusionStreamlineMeshHierarchy_variableWind M h ε B hW
      preSteps postSteps 0 b) = b :=
  fittedQ1StreamlineVCycle_base_solves M h hε hW _ _ preSteps postSteps hP hC b

private theorem doubleGlazingWind_eq :
    example_6_1_4.wind = fun x : V =>
      (2 * x 1 * (1 - x 0 ^ 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-2 * x 0 * (1 - x 1 ^ 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  funext x
  rw [example_6_1_4_wind]
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private theorem doubleGlazingWind_contDiff : ContDiff ℝ 1 example_6_1_4.wind := by
  rw [doubleGlazingWind_eq]
  fun_prop

/-- The recirculating benchmark wind is divergence-free at every point. -/
theorem doubleGlazingWind_div (x : V) : EuclideanSpace.div example_6_1_4.wind x = 0 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let a (y : V) := 2 * q y * (1 - p y ^ 2)
  let b (y : V) := -2 * p y * (1 - q y ^ 2)
  have ha := ((q.hasFDerivAt (x := x)).const_mul 2).mul
    (((p.hasFDerivAt (x := x)).pow 2).neg.const_add 1)
  have hb := ((p.hasFDerivAt (x := x)).const_mul (-2)).mul
    (((q.hasFDerivAt (x := x)).pow 2).neg.const_add 1)
  have ha' : DifferentiableAt ℝ a x := ha.differentiableAt
  have hb' : DifferentiableAt ℝ b x := hb.differentiableAt
  rw [doubleGlazingWind_eq]
  change EuclideanSpace.div
    ((fun y : V => a y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (fun y : V => b y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x = 0
  rw [EuclideanSpace.div_add (ha'.smul_const _) (hb'.smul_const _),
    EuclideanSpace.div_const_smul_single ha', EuclideanSpace.div_const_smul_single hb']
  change fderiv ℝ a x (EuclideanSpace.single (0 : Fin 2) 1) +
    fderiv ℝ b x (EuclideanSpace.single (1 : Fin 2) 1) = 0
  have he₁ : fderiv ℝ a x = _ := ha.fderiv
  have he₂ : fderiv ℝ b x = _ := hb.fderiv
  rw [he₁, he₂]
  simp [p, q]
  ring

open scoped ENNReal in
/-- For the physical double-glazing Dirichlet test functions, the
recirculating wind contributes zero to the convection quadratic form. -/
theorem doubleGlazingStreamline_galerkin_energy (ε : ℝ)
    (u : H₁[squareStokesDomain])
    (hu : poissonBoundaryTrace squareStokesTraceFamily
      (frontier (squareStokesDomain : Set V)) u = 0) :
    convectionDiffusionForm squareStokesDomain ε
      (closureWindLp squareStokesBoundaryData doubleGlazingWind_contDiff.continuous.continuousOn)
      u u = ε * gradNorm u ^ 2 := by
  have hd := (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
    ENNReal.ofNat_ne_top
  exact convectionDiffusion_self_eq_of_fullDirichlet squareStokesTraceFamily hd
    doubleGlazingWind_contDiff.continuous.continuousOn
    (doubleGlazingWind_contDiff.contDiffOn.contDiffOnClosure squareStokesDomain.isOpen)
    (.of_forall doubleGlazingWind_div) ε u hu

set_option maxHeartbeats 1500000 in
-- Identify the benchmark wind with the physical variable-wind levels.
/-- The actual recirculating polynomial wind of Example 6.1.4, with the
book's one forward and one reverse four-directional sweep per V-cycle. -/
def doubleGlazingStreamlineMeshHierarchy
    (M : ∀ l, PoissonQ1MeshData squareStokesDomain (Cell l))
    (h : ∀ l, FittedQ1Refines (M (l + 1)) (M l)) (ε : ℝ) (l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (M l))) :=
  convectionDiffusionStreamlineMeshHierarchy_variableWind M h ε squareStokesBoundaryData
    doubleGlazingWind_contDiff.continuous.continuousOn (fun _ => 1) (fun _ => 1) l

end

end ElmanSilvesterWathen.Chapter07
