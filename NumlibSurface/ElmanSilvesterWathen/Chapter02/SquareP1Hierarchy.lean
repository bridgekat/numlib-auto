/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareLevelPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1Transport
import Numlib.FiniteElement.TriangleRefinement
import Mathlib.Topology.TietzeExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter11.RectangularTraceValues

/-! # The nested physical P₁ hierarchy on the square -/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

namespace ElmanSilvesterWathen.Chapter02

open Approximation Chapter01 Chapter06 Chapter07 Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" G "]" => SobolevEuclidean 2 1 2 G
local notation "T[" n "," hh "]" => poissonUniformSquareTriangulation n hh

/-- Halving the physical cell width refines the closed triangles. The two
lower-left and upper-right child squares each lie in one coarse triangle.
On the other two child squares the fine and coarse antidiagonals coincide. -/
theorem poissonUniformSquareTriangulation_dyadic_subset {n : ℕ} {h : ℝ} (hh : 0 < h)
    (t : (T[2 * n + 1,half_pos hh]).elems) :
    ∃ s : (T[n,hh]).elems, (T[2 * n + 1,half_pos hh]).closedK t ⊆ (T[n,hh]).closedK s := by
  obtain ⟨⟨e, upper⟩, rfl⟩ := (poissonUniformSquareTriangulationIndex (2 * n + 1)
    (half_pos hh)).surjective t
  let p := poissonDyadicSquareCellParent n e
  let i : ℕ := (e.1 : ℕ) % 2
  let j : ℕ := (e.2 : ℕ) % 2
  let b : Bool := if i = 0 then if j = 0 then false else upper
    else if j = 0 then upper else true
  refine ⟨poissonUniformSquareTriangulationIndex n hh (p, b), fun x hx => ?_⟩
  let X := x 0 / (h / 2) - ((e.1 : ℕ) : ℝ)
  let Y := x 1 / (h / 2) - ((e.2 : ℕ) : ℝ)
  have hm := (poissonUniformSquareTriangulation_mem_closedK (half_pos hh) e upper x).mp hx
  change (0 ≤ X ∧ X ≤ 1) ∧ (0 ≤ Y ∧ Y ≤ 1) ∧
    (if upper then 1 ≤ X + Y else X + Y ≤ 1) at hm
  have hi : ((e.1 : ℕ) : ℝ) = 2 * ((p.1 : ℕ) : ℝ) + (i : ℝ) := by
    change ((e.1 : ℕ) : ℝ) = 2 * (((e.1 : ℕ) / 2 : ℕ) : ℝ) + (i : ℝ)
    exact_mod_cast (show (e.1 : ℕ) = 2 * ((e.1 : ℕ) / 2) + i by dsimp [i]; omega)
  have hj : ((e.2 : ℕ) : ℝ) = 2 * ((p.2 : ℕ) : ℝ) + (j : ℝ) := by
    change ((e.2 : ℕ) : ℝ) = 2 * (((e.2 : ℕ) / 2 : ℕ) : ℝ) + (j : ℝ)
    exact_mod_cast (show (e.2 : ℕ) = 2 * ((e.2 : ℕ) / 2) + j by dsimp [j]; omega)
  have hdiv (z : ℝ) : z / (h / 2) = 2 * (z / h) := by
    field_simp [hh.ne']
  have hX : x 0 / h - ((p.1 : ℕ) : ℝ) = (X + (i : ℝ)) / 2 := by
    dsimp only [X]
    rw [hdiv]
    linarith only [hi]
  have hY : x 1 / h - ((p.2 : ℕ) : ℝ) = (Y + (j : ℝ)) / 2 := by
    dsimp only [Y]
    rw [hdiv]
    linarith only [hj]
  apply (poissonUniformSquareTriangulation_mem_closedK hh p b x).mpr
  dsimp only
  rw [hX, hY]
  obtain ⟨⟨hX₀, hX₁⟩, ⟨hY₀, hY₁⟩, hXY⟩ := hm
  have hi' : i = 0 ∨ i = 1 := by dsimp [i]; omega
  have hj' : j = 0 ∨ j = 1 := by dsimp [j]; omega
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;> cases upper <;>
    simp only [b, hi', hj', Nat.cast_zero, Nat.cast_one, Bool.false_eq_true, ite_false, ite_true,
      Nat.one_ne_zero, add_zero] at hXY ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

local notation "G" => Chapter11.rectangularCavity 1 1
local notation "Γ" => Chapter11.rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "L[" m "," l "]" => poissonSquareLevel m l

private theorem squareP1Level_domain (m l : ℕ) :
    poissonUniformSquareDomain (poissonSquareLevelSize m l)
      (poissonSquareLevelWidth m l 1) = G := by
  have h : ((poissonSquareLevelSize m l : ℝ) + 1) ≠ 0 := by positivity
  unfold poissonUniformSquareDomain poissonSquareLevelWidth Chapter11.rectangularCavity
  rw [mul_div_cancel₀ _ h]
  ext x
  rw [EuclideanSpace.mem_rect]
  change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔
    ((0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1))
  tauto

private def squareP1GridMesh {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) : Triangulation D :=
  e ▸ T[n,hh]

private def squareP1GridNodal {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) : (Fin n × Fin n → ℝ) →ₗ[ℝ] H[D] :=
  e ▸ squareP1NodalMap hh

private theorem squareP1GridNodal_injective {n : ℕ} {h : ℝ} {D : Opens V}
    (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) : Function.Injective (squareP1GridNodal hh e) := by
  subst D
  exact squareP1NodalMap_injective hh

private theorem squareP1GridNodal_mem_polySpace {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) (a : Fin n × Fin n → ℝ) :
    squareP1GridNodal hh e a ∈ (squareP1GridMesh hh e).polySpace 2 1 := by
  subst D
  change squareP1NodalMap hh a ∈ (T[n,hh]).polySpace 2 1
  rw [squareP1NodalMap_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Subtype.property _)

private theorem squareP1GridNodal_mem_zero {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) (a : Fin n × Fin n → ℝ) :
    squareP1GridNodal hh e a ∈ SobolevEuclideanZero 2 1 2 D := by
  subst D
  exact squareP1NodalMap_mem_zero hh a

private theorem squareP1GridNodal_interpolant {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) (f : V → ℝ)
    (hf : EqOn f 0 (frontier (D : Set V))) :
    squareP1GridNodal hh e (fun i => f (squareP1InteriorEmbedding (n := n) hh i).val) =
      (poissonP1Interpolant (squareP1GridMesh hh e) f).val := by
  subst D
  exact squareP1DirichletNodalMap_interpolate hh f hf

/-- The conforming right-triangle mesh at a physical unit-square level. -/
def poissonSquareP1LevelMesh (m l : ℕ) : Triangulation G :=
  squareP1GridMesh (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l)

/-- The actual weak $H^1$ reconstruction of homogeneous interior nodal data. -/
def poissonSquareP1LevelNodal (m l : ℕ) : (L[m,l] → ℝ) →ₗ[ℝ] H[G] :=
  squareP1GridNodal (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l)

/-- The physical homogeneous Dirichlet space on a triangular level. -/
def poissonSquareP1LevelSpace (m l : ℕ) : Submodule ℝ H[G] :=
  LinearMap.range (poissonSquareP1LevelNodal m l)

/-- The basis at the interior vertices of the physical triangular level. -/
def poissonSquareP1LevelBasis (m l : ℕ) :
    Module.Basis (L[m,l]) ℝ (poissonSquareP1LevelSpace m l) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofInjective (poissonSquareP1LevelNodal m l)
    (squareP1GridNodal_injective (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l))).symm

/-- Expansion in the physical triangular basis is the nodal reconstruction. -/
theorem poissonSquareP1LevelBasis_sum (m l : ℕ) (a : L[m,l] → ℝ) :
    (∑ i, a i • (poissonSquareP1LevelBasis m l i).val) = poissonSquareP1LevelNodal m l a := by
  change _ = (LinearEquiv.ofInjective (poissonSquareP1LevelNodal m l)
    (squareP1GridNodal_injective (poissonSquareLevelWidth_pos m l)
      (squareP1Level_domain m l)) a : H[G])
  change _ = ((poissonSquareP1LevelBasis m l).equivFun.symm a : H[G])
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- Each physical triangular level imposes the full homogeneous Dirichlet condition. -/
theorem poissonSquareP1LevelSpace_le_zero (m l : ℕ) :
    poissonSquareP1LevelSpace m l ≤ SobolevEuclideanZero 2 1 2 G := by
  rintro _ ⟨a, rfl⟩
  exact squareP1GridNodal_mem_zero (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l) a

/-- Interpolation of zero boundary values is the reconstruction of the
samples at the free vertices. -/
theorem poissonSquareP1LevelNodal_interpolant (m l : ℕ) (f : V → ℝ)
    (hf : EqOn f 0 (frontier (G : Set V))) :
    poissonSquareP1LevelNodal m l (fun i =>
      f (squareP1InteriorEmbedding (poissonSquareLevelWidth_pos m l) i).val) =
      (poissonP1Interpolant (poissonSquareP1LevelMesh m l) f).val :=
  squareP1GridNodal_interpolant (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l) f hf

private theorem closedTriangleRefinement_transport {Dc Df D : Opens V}
    (F : Triangulation Df) (C : Triangulation Dc) (ef : Df = D) (ec : Dc = D)
    (hc : ∀ t : F.elems, ∃ j : C.elems, F.closedK t ⊆ C.closedK j) :
    ∀ t : (ef ▸ F : Triangulation D).elems, ∃ j : (ec ▸ C : Triangulation D).elems,
      (ef ▸ F : Triangulation D).closedK t ⊆ (ec ▸ C : Triangulation D).closedK j := by
  cases ef
  cases ec
  exact hc

private theorem squareP1Level_mesh_refines (m l : ℕ) :
    ∀ t : (poissonSquareP1LevelMesh m (l + 1)).elems,
      ∃ j : (poissonSquareP1LevelMesh m l).elems,
        (poissonSquareP1LevelMesh m (l + 1)).closedK t ⊆
          (poissonSquareP1LevelMesh m l).closedK j := by
  apply closedTriangleRefinement_transport _ _ (squareP1Level_domain m (l + 1))
    (squareP1Level_domain m l)
  have aux {n : ℕ} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (he : s = h / 2) :
      ∀ t : (T[2 * n + 1,hs]).elems, ∃ j : (T[n,hh]).elems,
        (T[2 * n + 1,hs]).closedK t ⊆ (T[n,hh]).closedK j := by
    subst s
    exact poissonUniformSquareTriangulation_dyadic_subset hh
  exact aux (poissonSquareLevelWidth_pos m l) (poissonSquareLevelWidth_pos m (l + 1))
    (poissonSquareLevelSize_meshWidth m l 1)

private def squareP1LevelPoly (m l : ℕ) (a : L[m,l] → ℝ) :
    (poissonSquareP1LevelMesh m l).polySpace 2 1 :=
  ⟨poissonSquareP1LevelNodal m l a, squareP1GridNodal_mem_polySpace
    (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l) a⟩

/-- The continuous representative of a physical triangular level expansion. -/
def poissonSquareP1LevelRep (m l : ℕ) (a : L[m,l] → ℝ) : V → ℝ :=
  (poissonSquareP1LevelMesh m l).polySpaceRep 2 (squareP1LevelPoly m l a)

private theorem unitSquare_eqOn_frontier_of_mem_zero (w : H[G])
    (hz : w ∈ SobolevEuclideanZero 2 1 2 G) {v : V → ℝ}
    (hvc : ContinuousOn v (closure (G : Set V)))
    (hv : fn w =ᵐ[volume.restrict (G : Set V)] v) :
    EqOn v 0 (frontier (G : Set V)) := by
  let f : C(closure (G : Set V), ℝ) :=
    ⟨fun x => v x, continuousOn_iff_continuous_domRestrict.mp hvc⟩
  obtain ⟨g, hg⟩ := f.exists_extension' isClosed_closure.isClosedEmbedding_subtypeVal
  have he : EqOn (g : V → ℝ) v (closure (G : Set V)) := fun x hx => congrFun hg ⟨x, hx⟩
  have hw : fn w =ᵐ[volume.restrict (G : Set V)] (g : V → ℝ) :=
    hv.trans ((ae_restrict_mem (G).isOpen.measurableSet).mono
      fun _ hx => (he (subset_closure hx)).symm)
  have ht := (Γ).traceL_ae_eq 2 ENNReal.ofNat_ne_top w g hw g.continuous.continuousOn
  rw [(Γ).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hz] at ht
  exact (he.symm.mono frontier_subset_closure).trans
    (Chapter11.rectangularCavity_eqOn_frontier_of_ae_eq_zero zero_lt_one zero_lt_one
      g.continuous (ht.symm.trans (Lp.coeFn_zero ℝ 2 _)))

private theorem squareP1LevelNodal_from_rep (m l : ℕ)
    (w : (poissonSquareP1LevelMesh m l).polySpace 2 1)
    (hz : (w : H[G]) ∈ SobolevEuclideanZero 2 1 2 G) {v : V → ℝ}
    (hvc : ContinuousOn v (closure (G : Set V)))
    (hv : fn (w : H[G]) =ᵐ[volume.restrict (G : Set V)] v) :
    poissonSquareP1LevelNodal m l (fun i =>
      v (squareP1InteriorEmbedding (poissonSquareLevelWidth_pos m l) i).val) = w.val := by
  let T := poissonSquareP1LevelMesh m l
  have hbd := unitSquare_eqOn_frontier_of_mem_zero (w : H[G]) hz hvc hv
  rw [poissonSquareP1LevelNodal_interpolant _ _ _ hbd]
  change (poissonP1Interpolant T v).val = w.val
  congr 1
  apply (globalSimplicialNodalSpaces (conformingTriangleP1 T)).injective
  funext i
  rw [globalSimplicialNodalSpaces_apply, globalSimplicialNodalSpaces_apply]
  refine (poissonP1Interpolant_apply_node T v i).trans ?_
  symm
  apply T.polySpaceRep_eqOn 2 w hvc hv
  obtain ⟨⟨t, j⟩, hj⟩ := i.property
  exact hj ▸ T.closedK_subset_closure t
    (T.node_mem_closedK _ (conformingTriangleP1 T).node_mem t j)

/-- The nodal reconstruction spans the full conforming triangular $P_1$
space with homogeneous Dirichlet data. -/
theorem poissonSquareP1LevelSpace_eq (m l : ℕ) :
    poissonSquareP1LevelSpace m l =
      (poissonSquareP1LevelMesh m l).polySpace 2 1 ⊓ SobolevEuclideanZero 2 1 2 G := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact ⟨squareP1GridNodal_mem_polySpace (poissonSquareLevelWidth_pos m l)
      (squareP1Level_domain m l) a, poissonSquareP1LevelSpace_le_zero m l ⟨a, rfl⟩⟩
  · rintro w ⟨hp, hz⟩
    let T := poissonSquareP1LevelMesh m l
    let u : T.polySpace 2 1 := ⟨w, hp⟩
    exact ⟨_, squareP1LevelNodal_from_rep m l u hz
      (T.continuousOn_polySpaceRep 2 u) (T.fn_ae_eq_polySpaceRep 2 u)⟩

private theorem squareP1LevelNodal_sample_succ (m l : ℕ) (a : L[m,l] → ℝ) :
    poissonSquareP1LevelNodal m (l + 1) (fun i =>
      poissonSquareP1LevelRep m l a (squareP1InteriorEmbedding (poissonSquareLevelWidth_pos m
        (l + 1)) i).val) = poissonSquareP1LevelNodal m l a := by
  let C := poissonSquareP1LevelMesh m l
  let F := poissonSquareP1LevelMesh m (l + 1)
  let c := squareP1LevelPoly m l a
  let v := poissonSquareP1LevelRep m l a
  have hvc := C.continuousOn_polySpaceRep 2 c
  have hvr := C.fn_ae_eq_polySpaceRep 2 c
  have hp := (C.isPiecewisePoly_polySpaceRep 2 c).of_refinement (squareP1Level_mesh_refines m l)
  let w : F.polySpace 2 1 := ⟨c.val, (F.mem_polySpace_iff 2).2 ⟨v, hvc, hp, hvr⟩⟩
  exact squareP1LevelNodal_from_rep m (l + 1) w
    (poissonSquareP1LevelSpace_le_zero m l ⟨a, rfl⟩) hvc hvr

/-- Consecutive homogeneous physical right-triangle spaces are nested. -/
theorem poissonSquareP1LevelSpace_le_succ (m l : ℕ) :
    poissonSquareP1LevelSpace m l ≤ poissonSquareP1LevelSpace m (l + 1) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, squareP1LevelNodal_sample_succ m l a⟩

/-- Nodal prolongation is the matrix of physical inclusion in the interior bases. -/
def poissonSquareP1LevelProlong (m l : ℕ) : Matrix (L[m,l + 1]) (L[m,l]) ℝ :=
  poissonBasisProlongation (poissonSquareP1LevelBasis m l) (poissonSquareP1LevelBasis m (l + 1))
    (Submodule.inclusion (poissonSquareP1LevelSpace_le_succ m l))

/-- Applying the prolongation samples the coarse piecewise-affine function
at the fine free vertices. -/
theorem poissonSquareP1LevelProlong_mulVec (m l : ℕ) (a : L[m,l] → ℝ) :
    poissonSquareP1LevelProlong m l *ᵥ a = fun i =>
      poissonSquareP1LevelRep m l a
        (squareP1InteriorEmbedding (poissonSquareLevelWidth_pos m (l + 1)) i).val := by
  have h := poissonBasisProlongation_expand (poissonSquareP1LevelBasis m (l + 1))
    (poissonSquareP1LevelBasis m l) (poissonSquareP1LevelSpace_le_succ m l) a
  have hN (k : ℕ) : poissonBasisExpansion (poissonSquareP1LevelBasis m k) =
      poissonSquareP1LevelNodal m k := by
    apply LinearMap.ext
    intro b
    change ((poissonSquareP1LevelBasis m k).equivFun.symm b : H[G]) = _
    rw [Module.Basis.equivFun_symm_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using poissonSquareP1LevelBasis_sum m k b
  rw [hN, hN] at h
  exact squareP1GridNodal_injective (poissonSquareLevelWidth_pos m (l + 1))
    (squareP1Level_domain m (l + 1)) (h.trans (squareP1LevelNodal_sample_succ m l a).symm)

/-- The Galerkin coarse matrix is the stiffness assembled on the physical coarse triangulation. -/
theorem poissonSquareP1Level_galerkin (m l : ℕ) :
    poissonCoarseMatrix (poissonStiffness (poissonSquareP1LevelBasis m (l + 1)))
      (poissonSquareP1LevelProlong m l) = poissonStiffness (poissonSquareP1LevelBasis m l) :=
  poissonCoarseMatrix_assembly (poissonSquareP1LevelBasis m (l + 1))
    (poissonSquareP1LevelBasis m l) (poissonSquareP1LevelSpace_le_succ m l)

private theorem squareP1Grid_stiffness_bilinear {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) (a b : Fin n × Fin n → ℝ) :
    b ⬝ᵥ (squareP1StiffnessStencil n *ᵥ a) =
      Elliptic.dirichletForm D (squareP1GridNodal hh e a) (squareP1GridNodal hh e b) := by
  subst D
  change _ = Elliptic.dirichletForm (poissonUniformSquareDomain n h)
    (squareP1NodalMap hh a) (squareP1NodalMap hh b)
  rw [← squareP1TransportMatrix_stiffness hh, squareP1TransportMatrix_bilinear,
    convectionDiffusionForm_apply, one_mul, add_eq_left, convectionForm_apply]
  apply integral_eq_zero_of_ae
  have hw := MemLp.coeFn_toLp
    (memLp_top_const (0 : V) (μ := volume.restrict (poissonUniformSquareDomain n h : Set V)))
  filter_upwards [hw] with p hp
  change (constantTransportWind (poissonUniformSquareDomain n h) (0 : V) : V → V) p = 0 at hp
  simp only [hp, inner_zero_left, zero_mul, Pi.zero_apply]

/-- The physical triangular Dirichlet stiffness on each level is exactly
the five-point square Poisson stencil in its interior vertex basis. -/
theorem poissonSquareP1LevelBasis_stiffness (m l : ℕ) :
    poissonStiffness (poissonSquareP1LevelBasis m l) =
      squareP1StiffnessStencil (poissonSquareLevelSize m l) := by
  ext i j
  have hb := poissonStiffness_bilinear (poissonSquareP1LevelBasis m l)
    (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  rw [poissonSquareP1LevelBasis_sum, poissonSquareP1LevelBasis_sum] at hb
  have hc := squareP1Grid_stiffness_bilinear (poissonSquareLevelWidth_pos m l)
    (squareP1Level_domain m l) (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  simpa only [mulVec_single_one, single_dotProduct, one_mul, Matrix.col, Matrix.transpose_apply]
    using hb.trans hc.symm

private theorem squareP1Grid_mass_lower {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
    (e : poissonUniformSquareDomain n h = D) (a : Fin n × Fin n → ℝ) :
    (1 / 4 : ℝ) * h ^ 2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n × Fin n))‖ ^ 2 ≤
      ‖poissonVolumeValue (squareP1GridNodal hh e a)‖ ^ 2 := by
  subst D
  have hmass := squareP1Mass_lower hh a
  have ha : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n × Fin n))‖ ^ 2 = a ⬝ᵥ a := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, pow_two]
  rw [ha]
  change (1 / 4 : ℝ) * h ^ 2 * (a ⬝ᵥ a) ≤ ‖poissonVolumeValue (squareP1NodalMap hh a)‖ ^ 2
  linarith only [hmass]

/-- The consistent physical mass controls the Euclidean coefficient norm
uniformly with scale $h^2$ and constant $1/4$. -/
theorem poissonSquareP1LevelBasis_mass_lower (m l : ℕ) (a : L[m,l] → ℝ) :
    (1 / 4 : ℝ) * (poissonSquareLevelWidth m l 1) ^ 2 *
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (L[m,l]))‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix (poissonSquareP1LevelBasis m l) *ᵥ a) := by
  rw [poissonMassMatrix_quadratic, poissonSquareP1LevelBasis_sum]
  exact squareP1Grid_mass_lower (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l) a

/-- The planar angle bound and mesh-size comparison on every triangular level. -/
theorem poissonSquareP1LevelMesh_geometry (m l : ℕ) :
    (poissonSquareP1LevelMesh m l).meshSize ≤ 2 * poissonSquareLevelWidth m l 1 ∧
      ∀ t : (poissonSquareP1LevelMesh m l).elems,
        (1 / 4 : ℝ) ≤ poissonTriangleMinAngle
          (poissonTriangleSimplex (poissonSquareP1LevelMesh m l) t) := by
  have aux {n : ℕ} {h : ℝ} {D : Opens V} (hh : 0 < h)
      (e : poissonUniformSquareDomain n h = D) :
      (squareP1GridMesh hh e).meshSize ≤ 2 * h ∧
        ∀ t : (squareP1GridMesh hh e).elems, (1 / 4 : ℝ) ≤
          poissonTriangleMinAngle (poissonTriangleSimplex (squareP1GridMesh hh e) t) := by
    subst D
    exact ⟨poissonUniformSquareTriangulation_meshSize_le hh,
      poissonUniformSquareTriangulation_minAngle hh⟩
  exact aux (poissonSquareLevelWidth_pos m l) (squareP1Level_domain m l)

end

end ElmanSilvesterWathen.Chapter02
