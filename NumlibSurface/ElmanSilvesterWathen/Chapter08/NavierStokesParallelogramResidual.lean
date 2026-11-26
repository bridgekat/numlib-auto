/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramEstimatorCellData
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-! # Physical Navier–Stokes residuals on fitted affine parallelograms -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)

variable (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

/-- The physical Sobolev embedding of a parallelogram follows by affine
transport of the open reference square extension. -/
def navierStokesParallelogramEmbedding (i : I) : NavierStokesL4Embedding K[i] := by
  have hext : IsSobolevExtensionDomainAll 2 K[i] := by
    apply poissonUnitReferenceRectangle.isSobolevExtensionDomainAll.of_image_affine
      (parallelogramLinearPart (M.strictConvex i)) (quadrilateralElementMap (M.vertex i) 0)
    rw [poissonUnitReferenceRectangle_cell]
    exact parallelogram_image_referenceSquare (M.strictConvex i) (hpar i)
  exact NavierStokesL4Embedding.ofExtensionTwo (hext.isSobolevExtensionDomain 2)

/-- The physical momentum and divergence residuals of the affine cell.
In particular the mapped bilinear velocity retains its physical Laplacian. -/
def navierStokesParallelogramCellResiduals (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]) (i : I) :
    (Fin 2 → StokesPressure K[i]) × StokesPressure K[i] :=
  navierStokesCellResiduals (navierStokesParallelogramEmbedding M hpar i) ν
    (fun k => stokesParallelogramRestrictPressure M i (f k)) (w i) (r i)


section CellGreen

variable {G : Opens V}

/-- The physical cell advection is the negative momentum residual at zero
force, viscosity, and pressure. It retains the same weak advective products. -/
def navierStokesCellAdvectiveDensity (A : NavierStokesL4Embedding G)
    (w : Fin 2 → H[2,G]) (k : Fin 2) : StokesPressure G :=
  -((navierStokesCellResiduals A 0 (fun _ => 0) w 0).1 k)

set_option maxHeartbeats 2000000 in
-- Reduce the auxiliary zero-force residual to the physical weak advection.
/-- The square-integrable advective density represents the physical
velocity times weak directional derivatives on the cell. -/
theorem navierStokesCellAdvectiveDensity_ae (A : NavierStokesL4Embedding G)
    (w : Fin 2 → H[2,G]) (k : Fin 2) :
    (navierStokesCellAdvectiveDensity A w k : V → ℝ) =ᵐ[μ[G]] fun x =>
      ∑ j, fn (stokesVelocityOfH2 G w j) x *
        weakDeriv (stokesVelocityOfH2 G w k) (MultiIndexLE.single j) x := by
  let r := (navierStokesCellResiduals A 0 (fun _ => 0) w 0).1 k
  have hr := navierStokesCellResiduals_momentum_ae A 0 (fun _ => 0) w 0 k
  have hder : weakDeriv (0 : H[1,G]) (MultiIndexLE.single k) = 0 := rfl
  rw [hder] at hr
  change ((-r : StokesPressure G) : V → ℝ) =ᵐ[μ[G]] _
  filter_upwards [Lp.coeFn_neg r, hr, Lp.coeFn_zero ℝ 2 μ[G]] with x hx hy hz
  rw [hx]
  change -(r x) = _
  rw [show r x = _ from hy]
  change ((0 : StokesPressure G) : V → ℝ) x = 0 at hz
  rw [hz, zero_mul, add_zero, sub_zero, zero_sub, neg_neg]
  rfl

set_option maxHeartbeats 2000000 in
-- The pressure derivative, viscous and advective terms all have the cell L² carrier.
/-- The scalar momentum row uses Green's identity on the physical cell and
keeps advection in the volume pairing. -/
theorem navierStokesPhysicalCellMomentumPairing (A : NavierStokesL4Embedding G)
    {B : BoundaryData G} (T : B.TraceFamily) (ν : ℝ) (f : Fin 2 → StokesPressure G)
    (w : Fin 2 → H[2,G]) (p v : H[1,G]) (k : Fin 2) :
    Elliptic.load G (f k) v - ν * Elliptic.dirichletForm G (stokesVelocityOfH2 G w k) v -
        Elliptic.load G (navierStokesCellAdvectiveDensity A w k) v +
        ⟪weakDeriv p 0, weakDeriv v (MultiIndexLE.single k)⟫_ℝ =
      Elliptic.load G ((navierStokesCellResiduals A ν f w p).1 k) v -
        ⟪navierStokesOutwardTraction T ν w p k, T.traceL 2 p₂ v⟫_ℝ := by
  have hder : weakDeriv (0 : H[1,G]) (MultiIndexLE.single k) = 0 := rfl
  have hs : (navierStokesCellResiduals A ν f w p).1 k =
      f k + (ν • sobolevLaplacianL G (w k) - weakDeriv p (MultiIndexLE.single k)) -
        navierStokesCellAdvectiveDensity A w k := by
    simp only [navierStokesCellAdvectiveDensity, navierStokesCellResiduals, hder, zero_smul,
      add_zero, sub_zero, zero_sub, neg_neg]
    abel
  have hG := stokesCell_viscous_pressure_green T ν w p v k
  rw [hs]
  simp only [navierStokesOutwardTraction, Elliptic.load_add, Elliptic.load_sub] at hG ⊢
  linarith only [hG]

end CellGreen

variable [Fintype I]

private theorem integral_eq_sum_cells (F : V → ℝ) (hF : Integrable F μ[Ω]) :
    (∫ x in (Ω : Set V), F x) = ∑ i, ∫ x in (K[i] : Set V), F x := by
  let T := stokesQuadrilateralPartition M
  have hμ := (Measure.restrict_congr_set T.cover).symm.trans
    (Measure.restrict_iUnion_ae T.disjoint fun i =>
      (T.cell i).isOpen.measurableSet.nullMeasurableSet)
  rw [Measure.sum_fintype] at hμ
  refine (congrArg (fun m => ∫ x, F x ∂m) hμ).trans ?_
  exact integral_finsetSum_measure fun i _ =>
    hF.mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl)

private theorem inner_eq_sum_cells (f q : P) :
    ⟪f, q⟫_ℝ = ∑ i, ⟪stokesParallelogramRestrictPressure M i f,
      stokesParallelogramRestrictPressure M i q⟫_ℝ := by
  rw [L2.inner_eq_integral_mul, (stokesQuadrilateralPartition M).integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl) f).symm.mul
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q).symm)

private theorem load_eq_sum_cells (f : P) (v : H[1,Ω]) :
    Elliptic.load Ω f v =
      ∑ i, Elliptic.load K[i] (stokesParallelogramRestrictPressure M i f)
        (stokesParallelogramRestrictH1 M i v) := by
  simp only [Elliptic.load_apply_inner]
  exact inner_eq_sum_cells M _ _

private theorem momentum_single_smul {G : Opens V} (ν : ℝ)
    (w : StokesVelocity G) (r : StokesPressure G) (k : Fin 2) (b : H[1,G]) :
    stokesParallelogramMomentumErrorTest (ν • w) r k b =
      ν * Elliptic.dirichletForm G (w k) b - ⟪r, weakDeriv b (MultiIndexLE.single k)⟫_ℝ := by
  unfold stokesParallelogramMomentumErrorTest
  have hp : stokesPressureForm G r (PiLp.single 2 k b) =
      ⟪r, weakDeriv b (MultiIndexLE.single k)⟫_ℝ := by
    change ⟪r, stokesDivergence G (PiLp.single 2 k b)⟫_ℝ = _
    rw [stokesDivergence_single]
  rw [hp, stokesVelocityForm_apply, Finset.sum_eq_single k]
  · rw [PiLp.single_eq_same, PiLp.smul_apply, map_smul, smul_apply, smul_eq_mul]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, map_zero]
  · simp

omit [Fintype I] in
private theorem restrictVelocity_smul (i : I) (ν : ℝ) (w : U) :
    stokesParallelogramRestrictVelocity M i (ν • w) =
      ν • stokesParallelogramRestrictVelocity M i w := by
  apply PiLp.ext
  intro k
  exact (stokesParallelogramRestrictH1 M i).map_smul _ _

set_option maxHeartbeats 2200000 in
-- The scalar Stokes assembly uses its vector single-component pressure pairing.
private theorem viscous_pressure_eq_sum_cells (ν : ℝ)
    (uh v : U) (ph : P) (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (p i) 0) :
    ν * stokesVelocityForm Ω uh v - stokesPressureForm Ω ph v =
      ∑ i, ∑ k : Fin 2,
        (ν * Elliptic.dirichletForm K[i] (stokesVelocityOfH2 K[i] (w i) k)
          (stokesParallelogramRestrictH1 M i (v k)) -
          ⟪weakDeriv (p i) 0,
            weakDeriv (stokesParallelogramRestrictH1 M i (v k)) (MultiIndexLE.single k)⟫_ℝ) := by
  have h (k : Fin 2) := stokesParallelogramMomentumErrorTest_eq_sum M (ν • uh) ph k (v k)
  simp only [restrictVelocity_smul M, momentum_single_smul, hw, hp] at h
  have hb : stokesPressureForm Ω ph v =
      ∑ k : Fin 2, ⟪ph, weakDeriv (v k) (MultiIndexLE.single k)⟫_ℝ := by
    change ⟪ph, stokesDivergence Ω v⟫_ℝ = _
    rw [stokesDivergence_apply, inner_sum]
  rw [stokesVelocityForm_apply, hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [Finset.sum_comm]

private theorem divergence_eq_sum_cells (q : P) (uh : U)
    (w : ∀ i, Fin 2 → H[2,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) :
    stokesPressureForm Ω q uh =
      ∑ i, ⟪stokesDivergence K[i] (stokesVelocityOfH2 K[i] (w i)),
        stokesParallelogramRestrictPressure M i q⟫_ℝ := by
  change ⟪q, stokesDivergence Ω uh⟫_ℝ = _
  rw [inner_eq_sum_cells M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stokesParallelogramRestrictPressure_divergence, hw, real_inner_comm]

local instance parallelogramHolderFour : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : NNReal => (x : ENNReal))
    (show (4 : NNReal)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0), ENNReal.coe_ofNat] using h⟩

set_option maxHeartbeats 3500000 in
-- The physical products are pulled back only to identify cell restrictions.
private theorem convection_eq_sum_cells (A : NavierStokesL4Embedding Ω)
    (uh v : U) (w : ∀ i, Fin 2 → H[2,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) :
    navierStokesConvection Ω A uh uh v =
      ∑ i, ∑ k : Fin 2,
        Elliptic.load K[i] (navierStokesCellAdvectiveDensity
          (navierStokesParallelogramEmbedding M hpar i) (w i) k)
          (stokesParallelogramRestrictH1 M i (v k)) := by
  rw [navierStokesConvection_apply, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun k _ => ?_
  let F (j : Fin 2) (x : V) :=
    fn (uh j) x * weakDeriv (uh k) (MultiIndexLE.single j) x * fn (v k) x
  have hl (b : H[1,Ω]) : MemLp (fn b) 4 μ[Ω] := (Lp.memLp (A.toL4 b)).ae_eq (A.ae_eq b)
  have hg (j : Fin 2) : Integrable (F j) μ[Ω] := by
    have h := ((hl (uh j)).mul (r := 2) (hl (v k))).integrable_mul
      (Lp.memLp (weakDeriv (uh k) (MultiIndexLE.single j)))
    exact h.congr (Eventually.of_forall fun x => mul_right_comm _ _ _)
  change (∑ j, ∫ x in (Ω : Set V), F j x) = _
  simp_rw [integral_eq_sum_cells M _ (hg _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.load_apply, ← integral_finsetSum Finset.univ]
  · apply integral_congr_ae
    have hw' (l : Fin 2) :
        stokesVelocityOfH2 K[i] (w i) l = stokesParallelogramRestrictH1 M i (uh l) :=
      congrArg (fun a : StokesVelocity K[i] => a l) (hw i).symm
    have ha := navierStokesCellAdvectiveDensity_ae
      (navierStokesParallelogramEmbedding M hpar i) (w i) k
    simp only [hw'] at ha
    filter_upwards [ae_all_iff.2 (fun j => fn_restrictL (M.cell_le i) (uh j)),
      fn_restrictL (M.cell_le i) (v k), ha,
      ae_all_iff.2 (fun j => weakDeriv_restrictL (M.cell_le i) (uh k) (MultiIndexLE.single j))]
      with x hz hv hax hd
    have hv' : fn (stokesParallelogramRestrictH1 M i (v k)) x = _ := hv
    rw [hax, hv', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz' : fn (stokesParallelogramRestrictH1 M i (uh j)) x = _ := hz j
    have hd' : weakDeriv (stokesParallelogramRestrictH1 M i (uh k))
        (MultiIndexLE.single j) x = _ := hd j
    rw [hz', hd']
  · intro j _
    exact (hg j).mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl)

/-- The direct physical assembly of momentum and continuity with outward
cell tractions and a prescribed global natural load. -/
def navierStokesParallelogramLocalizedResidual (ν : ℝ) (f : Fin 2 → P) (ℓN : U →L[ℝ] ℝ)
    {BT : ∀ i, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (v : U) (q : P) : ℝ :=
  (∑ i, (
    let r := navierStokesParallelogramCellResiduals M hpar ν f w p i
    (∑ k : Fin 2, (Elliptic.load K[i] (r.1 k) (stokesParallelogramRestrictH1 M i (v k)) -
        ⟪navierStokesOutwardTraction (t i) ν (w i) (p i) k,
          (t i).traceL 2 p₂ (stokesParallelogramRestrictH1 M i (v k))⟫_ℝ)) +
      ⟪r.2, stokesParallelogramRestrictPressure M i q⟫_ℝ)) + ℓN v

set_option maxHeartbeats 5000000 in
-- Assemble both Galerkin rows, their cell restrictions, and the Green traction term.
/-- The cell momentum and continuity rows with physical outward tractions
are exactly the ambient weak Navier–Stokes residual. -/
theorem navierStokesParallelogramLocalizedResidual_eq_weak (A : NavierStokesL4Embedding Ω)
    (ν : ℝ) (f : Fin 2 → P) (ℓN : U →L[ℝ] ℝ)
    {BT : ∀ i, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (uh v : U) (ph q : P) (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (p i) 0) :
    (navierStokesLoad Ω f + ℓN) v - ν * stokesVelocityForm Ω uh v -
        navierStokesConvection Ω A uh uh v + stokesPressureForm Ω ph v +
        stokesPressureForm Ω q uh =
      navierStokesParallelogramLocalizedResidual M hpar ν f ℓN t w p v q := by
  have hf : navierStokesLoad Ω f v =
      ∑ i, ∑ k : Fin 2,
        Elliptic.load K[i] (stokesParallelogramRestrictPressure M i (f k))
          (stokesParallelogramRestrictH1 M i (v k)) := by
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => load_eq_sum_cells M (f k) (v k)
  have hc := convection_eq_sum_cells M hpar A uh v w hw
  have hpv := viscous_pressure_eq_sum_cells M ν uh v ph w p hw hp
  have hq := divergence_eq_sum_cells M q uh w hw
  have hm := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl
    (fun i _ => Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 2))) rfl
      fun k _ => navierStokesPhysicalCellMomentumPairing
        (navierStokesParallelogramEmbedding M hpar i)
        (t i) ν (fun j => stokesParallelogramRestrictPressure M i (f j)) (w i) (p i)
        (stokesParallelogramRestrictH1 M i (v k)) k)
  simp only [navierStokesParallelogramLocalizedResidual, navierStokesParallelogramCellResiduals,
    add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hm hpv
  simp only [navierStokesCellResiduals] at hm ⊢
  linarith only [hf, hc, hpv, hq, hm]

set_option maxHeartbeats 4000000 in
-- The global weak momentum equation and the lifted essential trace use dependent boundary spaces.
/-- Equation (8.63) on actual fitted affine parallelogram Q₁–P₀ fields.
The test lies in the physical essential trace kernel. The exact nonlinear
convection difference is retained and natural data acts through its trace. -/
theorem navierStokesResidualLocalizationOtherMeshes
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 2 → P)
    {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
    (gN : StokesBoundaryValues (B.σ.restrict (frontier (Ω : Set V) \ D.carrier)))
    {gD : StokesBoundaryValues (B.σ.restrict D.carrier)}
    {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad Ω A (stokesBoundaryTrace Ω tg D.carrier) gD ν
      (navierStokesLoad Ω f +
        stokesWeakLoad Ω (stokesBoundaryTrace Ω tg (frontier (Ω : Set V) \ D.carrier)) gN) u p)
    {BT : ∀ i, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (uh : U) (ph : P) (c : I → ℝ)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q1Assembly.sobolevInterpolate (by decide) 2))
    (hp : ∀ i, (ph : V → ℝ) =ᵐ[μ[K[i]]] fun _ => c i) :
    ∃ (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) ∧
      (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (r i) 0) ∧
      (∀ i, fn (r i) =ᵐ[μ[K[i]]] fun _ => c i) ∧
      ∀ (v : U) (q : P), stokesBoundaryTrace Ω tg D.carrier v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesParallelogramLocalizedResidual M hpar ν f
            (stokesWeakLoad Ω (stokesBoundaryTrace Ω tg (frontier (Ω : Set V) \ D.carrier)) gN)
            t w r v q := by
  obtain ⟨w, r, hwr, hpr, hc⟩ := exists_stokesParallelogramQ1PZeroCellData M hpar uh ph c hw hp
  refine ⟨w, r, hwr, hpr, hc, ?_⟩
  intro v q hv
  rw [← navierStokesParallelogramLocalizedResidual_eq_weak M hpar A ν f _ t uh v ph q w r hwr hpr]
  have hvel := hu.2.1 ⟨v, hv⟩
  have hpres := hu.2.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

end

end ElmanSilvesterWathen.Chapter08
