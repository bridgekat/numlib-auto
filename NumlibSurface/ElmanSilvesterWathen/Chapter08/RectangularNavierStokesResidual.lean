/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.PolygonFluxIntegrability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ResidualLocalization
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension

/-! # Navier–Stokes traction on a rectangular refinement -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "e₂" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)

local notation "K°[" K "]" => M.triangulation.Kopens K
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
private abbrev ownerTriangleEdgeMeasure (K : M.triangulation.elems) (e : Fin 3) : Measure V :=
  edgeMeasure (K.val e) (K.val (e + 1))

local notation "λ[" K "," e "]" => ownerTriangleEdgeMeasure M K e

/-- Restriction of an owner rectangle field to an open triangle of its refinement. -/
def navierStokesOwnerTriangleRestrict {k : ℕ} (K : M.triangulation.elems)
    (u : H[k,C°[M.owner K]]) : H[k,K°[K]] :=
  restrictL ℝ e₂ k 2 volume (poissonRectangleTriangle_le_owner M K) u

private theorem ownerTriangleRestrict_partialDeriv (K : M.triangulation.elems)
    (u : H[2,C°[M.owner K]]) (j : Fin 2) :
    partialDerivL ℝ e₂ 2 K°[K] volume j (navierStokesOwnerTriangleRestrict M K u) =
      navierStokesOwnerTriangleRestrict M K
        (partialDerivL ℝ e₂ 2 C°[M.owner K] volume j u) := by
  apply ext_of_fn_ae_eq
  simp only [partialDerivL_apply, fn_partialDeriv, navierStokesOwnerTriangleRestrict]
  have h := fn_restrictL (poissonRectangleTriangle_le_owner M K)
    (partialDeriv ℝ e₂ 2 C°[M.owner K] volume j u)
  rw [fn_partialDeriv] at h
  exact (weakDeriv_restrictL (poissonRectangleTriangle_le_owner M K) u _).trans h.symm

/-- The restrictions of an owner-rectangle $H^1$ field have the same trace
on both incidences of an artificial interior edge of its refinement. -/
theorem navierStokesOwnerTrace_partner_ae_eq (hI : M.triangulation.InteriorEdgesSubset)
    (u : ∀ i, H[1,C°[i]]) {K L : M.triangulation.elems} {a b : Fin 3}
    (h : M.triangulation.IsPartner K a L b)
    (howner : M.owner K = M.owner L) :
    ((M.triangulation.elemTraceFamily K).traceL 2 p₂
      (navierStokesOwnerTriangleRestrict M K (u (M.owner K))) : V → ℝ) =ᵐ[λ[K,a]]
      (M.triangulation.elemTraceFamily L).traceL 2 p₂
        (navierStokesOwnerTriangleRestrict M L (u (M.owner L))) := by
  obtain ⟨E, hE⟩ := (M.cells (M.owner K)).isSobolevExtensionDomainAll 2
  let U : H[1,⊤] := E ⟨u (M.owner K), Submodule.mem_top⟩
  let v : H[1,D] := restrictL ℝ e₂ 1 2 volume le_top U
  have hu : fn U =ᵐ[μ[C°[M.owner K]]] fn (u (M.owner K)) := hE _
  have he (J : M.triangulation.elems) (hJ : M.owner J = M.owner K) :
      restrictL ℝ e₂ 1 2 volume (M.triangulation.Kopens_le J) v =
        navierStokesOwnerTriangleRestrict M J (u (M.owner J)) := by
    apply ext_of_fn_ae_eq
    have hj := poissonRectangleTriangle_le_owner M J
    have hU : fn U =ᵐ[μ[C°[M.owner J]]] fn (u (M.owner J)) := hJ.symm ▸ hu
    have hv : fn v =ᵐ[μ[K°[J]]] fn U :=
      ae_mono (Measure.restrict_mono (M.triangulation.Kopens_le J) le_rfl) (fn_restrictL le_top U)
    have hw : fn U =ᵐ[μ[K°[J]]] fn (u (M.owner J)) :=
      ae_mono (Measure.restrict_mono hj le_rfl) hU
    exact (fn_restrictL (M.triangulation.Kopens_le J) v).trans
      (hv.trans (hw.trans (fn_restrictL hj _).symm))
  have htrace := M.triangulation.traceL_partner_ae_eq hI p₂ h v
  rw [Triangulation.elemTraceL_apply, Triangulation.elemTraceL_apply, he K rfl, he L howner.symm]
    at htrace
  exact htrace

private abbrev ownerTriangleTraction (ν : ℝ) (w : ∀ i, Fin 2 → H[2,C°[i]])
    (p : ∀ i, H[1,C°[i]]) (j : Fin 2) (K : M.triangulation.elems) :
    Lp ℝ 2 (M.triangulation.elemBoundaryData K).σ :=
  navierStokesOutwardTraction (M.triangulation.elemTraceFamily K) ν
    (fun i => navierStokesOwnerTriangleRestrict M K (w (M.owner K) i))
    (navierStokesOwnerTriangleRestrict M K (p (M.owner K))) j

/-- Opposite physical normals give opposite viscous and pressure tractions
on an artificial edge inside a single rectangle. -/
theorem navierStokesOwnerTraction_neg_of_same_owner (hI : M.triangulation.InteriorEdgesSubset)
    (ν : ℝ) (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2)
    {K L : M.triangulation.elems} {a b : Fin 3} (h : M.triangulation.IsPartner K a L b)
    (howner : M.owner K = M.owner L) :
    (ownerTriangleTraction M ν w p j L : V → ℝ) =ᵐ[λ[K,a]]
      fun x => -ownerTriangleTraction M ν w p j K x := by
  have hf (J : M.triangulation.elems) :=
    navierStokesOutwardTraction_ae_eq (M.triangulation.elemTraceFamily J) ν
      (fun i => navierStokesOwnerTriangleRestrict M J (w (M.owner J) i))
      (navierStokesOwnerTriangleRestrict M J (p (M.owner J))) j
  have hK := ae_mono (edgeMeasure_le_triangleBoundaryMeasure K.val a) (hf K)
  have hL := ae_mono (edgeMeasure_le_triangleBoundaryMeasure L.val b) (hf L)
  rw [h.edgeMeasure_eq] at hL
  have hnK := ae_mem_openSegment (M.triangulation.vertex_ne_vertex_add_one K a)
  have hnL := ae_mem_openSegment (M.triangulation.vertex_ne_vertex_add_one L b)
  rw [h.edgeMeasure_eq] at hnL
  have hp := navierStokesOwnerTrace_partner_ae_eq M hI p h howner
  have hw (i : Fin 2) := navierStokesOwnerTrace_partner_ae_eq M hI
    (fun J => partialDerivL ℝ e₂ 2 C°[J] volume i (w J j)) h howner
  filter_upwards [hK, hL, hnK, hnL, hp, ae_all_iff.2 hw] with x hK hL hsK hsL hp hw
  have hnormalK := triangleNormal_eq_of_mem_openSegment_rot (M.triangulation.li K) a hsK
  have hnormalL := triangleNormal_eq_of_mem_openSegment_rot (M.triangulation.li L) b hsL
  change (M.triangulation.elemBoundaryData K).ν x = _ at hnormalK
  change (M.triangulation.elemBoundaryData L).ν x = _ at hnormalL
  rw [h.edgeNormal_eq, ← hnormalK] at hnormalL
  change ownerTriangleTraction M ν w p j L x = -ownerTriangleTraction M ν w p j K x
  rw [hK, hL]
  simp only [BoundaryData.TraceFamily.normalTrace, ownerTriangleRestrict_partialDeriv,
    hnormalL, PiLp.neg_apply, ← hp, ← hw, neg_mul, Finset.sum_neg_distrib]
  ring

local notation "ΓN[" ΓD "]" => frontier (D : Set V) \ ΓD
local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D

/-- Traction residual paired against the velocity test on a rectangular skeleton subedge. -/
def navierStokesRectangleSubedgePairing (ν : ℝ) (ΓD : Set V)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U)
    (e : M.triangulation.elems × Fin 3) : ℝ :=
  ∑ j, ∫ x, M.triangulation.boundaryFluxResidual (ownerTriangleTraction M ν w p j)
    ΓD (gN j) e.1 e.2 x * M.triangulation.elemTraceL 2 p₂ e.1 (v j) x ∂λ[e.1,e.2]

/-- Artificial subedges inside one rectangle contribute zero viscous and pressure jump. -/
theorem navierStokesRectangleSubedgePairing_eq_zero (hI : M.triangulation.InteriorEdgesSubset)
    (ν : ℝ) (ΓD : Set V)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U)
    (e : M.triangulation.elems × Fin 3) (he : ¬ M.IsPhysicalIncidence e) :
    navierStokesRectangleSubedgePairing M ν ΓD gN w p v e = 0 := by
  obtain ⟨K, a⟩ := e
  have hB : ¬ M.triangulation.IsBoundaryEdge K a := fun h => he (Or.inl h)
  let L := M.triangulation.partner K a hB
  have h := M.triangulation.isPartner_partner K a hB
  have ho : M.owner K = M.owner L.1 := not_not.mp fun hn => he (Or.inr ⟨L.1, L.2, h, hn⟩)
  unfold navierStokesRectangleSubedgePairing
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = ∫ _ : V, (0 : ℝ) ∂λ[K,a] := by
      apply integral_congr_ae
      filter_upwards [navierStokesOwnerTraction_neg_of_same_owner M hI ν w p j h ho] with x hx
      change ownerTriangleTraction M ν w p j L.1 x = -ownerTriangleTraction M ν w p j K x at hx
      rw [M.triangulation.boundaryFluxResidual_interior _ (gN j) h x, hx, add_neg_cancel,
        zero_div, zero_mul]
    _ = 0 := integral_zero V ℝ

private abbrev rectangleEmbedding (i : I) : NavierStokesL4Embedding C°[i] :=
  NavierStokesL4Embedding.ofExtensionTwo ((M.cells i).isSobolevExtensionDomainAll 2)

private abbrev triangleEmbedding (K : M.triangulation.elems) : NavierStokesL4Embedding K°[K] :=
  NavierStokesL4Embedding.ofExtensionTwo
    (isSobolevExtensionDomainAll_openTriangleOpens (K.val 0) (K.val 1) (K.val 2)
      (M.triangulation.li K) 2)

private theorem laplacian_ownerTriangleRestrict_ae (K : M.triangulation.elems)
    (u : H[2,C°[M.owner K]]) :
    (sobolevLaplacianL K°[K] (navierStokesOwnerTriangleRestrict M K u) : V → ℝ)
      =ᵐ[μ[K°[K]]] (sobolevLaplacianL C°[M.owner K] u : V → ℝ) := by
  simp only [sobolevLaplacianL_apply]
  have h := poissonRectangleTriangle_le_owner M K
  have hr (j : Fin 2) := weakDeriv_restrictL h u (MultiIndexLE.addSingle j (MultiIndexLE.single j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j => weakDeriv (navierStokesOwnerTriangleRestrict M K u)
        (MultiIndexLE.addSingle j (MultiIndexLE.single j))),
    ae_mono (Measure.restrict_mono h le_rfl) (Lp.coeFn_finsetSum Finset.univ
      (fun j => weakDeriv u (MultiIndexLE.addSingle j (MultiIndexLE.single j)))),
    ae_all_iff.2 hr] with x h₁ h₂ h₃
  rw [h₁, h₂, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h₃ j

private theorem loweredFirstDeriv_ownerTriangleRestrict_ae (K : M.triangulation.elems)
    (w : Fin 2 → H[2,C°[M.owner K]]) (i j : Fin 2) :
    (weakDeriv (stokesVelocityOfH2 K°[K] (fun l => navierStokesOwnerTriangleRestrict M K (w l)) i)
      (MultiIndexLE.single j) : V → ℝ) =ᵐ[μ[K°[K]]]
    (weakDeriv (stokesVelocityOfH2 C°[M.owner K] w i) (MultiIndexLE.single j) : V → ℝ) := by
  exact weakDeriv_restrictL (poissonRectangleTriangle_le_owner M K) (w i)
    ⟨(MultiIndexLE.single j : MultiIndexLE (Fin 2) 1).val, by simp⟩

private theorem divergence_ownerTriangleRestrict_ae (K : M.triangulation.elems)
    (w : Fin 2 → H[2,C°[M.owner K]]) :
    (stokesDivergence K°[K]
      (stokesVelocityOfH2 K°[K]
        (fun l => navierStokesOwnerTriangleRestrict M K (w l))) : V → ℝ)
      =ᵐ[μ[K°[K]]] stokesDivergence C°[M.owner K] (stokesVelocityOfH2 C°[M.owner K] w) := by
  simp only [stokesDivergence_apply]
  have h := poissonRectangleTriangle_le_owner M K
  have hr (j : Fin 2) := loweredFirstDeriv_ownerTriangleRestrict_ae M K w j j
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j => weakDeriv
        (stokesVelocityOfH2 K°[K] (fun l => navierStokesOwnerTriangleRestrict M K (w l)) j)
        (MultiIndexLE.single j)),
    ae_mono (Measure.restrict_mono h le_rfl) (Lp.coeFn_finsetSum Finset.univ
      (fun j => weakDeriv (stokesVelocityOfH2 C°[M.owner K] w j) (MultiIndexLE.single j))),
    ae_all_iff.2 hr] with x h₁ h₂ h₃
  rw [h₁, h₂, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h₃ j

private theorem momentum_ownerTriangleRestrict_ae (ν : ℝ) (f : Fin 2 → P)
    (K : M.triangulation.elems) (w : Fin 2 → H[2,C°[M.owner K]]) (p : H[1,C°[M.owner K]])
    (i : Fin 2) :
    ((navierStokesCellResiduals (triangleEmbedding M K) ν
      (fun j => navierStokesCellL2 M.triangulation K (f j))
      (fun j => navierStokesOwnerTriangleRestrict M K (w j))
      (navierStokesOwnerTriangleRestrict M K p)).1 i : V → ℝ) =ᵐ[μ[K°[K]]]
    (navierStokesCellResiduals (rectangleEmbedding M (M.owner K)) ν
      (fun j => poissonRectangleCellResidual M (f j) (M.owner K)) w p).1 i := by
  have h := poissonRectangleTriangle_le_owner M K
  have hT := navierStokesCellResiduals_momentum_ae (triangleEmbedding M K) ν
    (fun j => navierStokesCellL2 M.triangulation K (f j))
    (fun j => navierStokesOwnerTriangleRestrict M K (w j))
    (navierStokesOwnerTriangleRestrict M K p) i
  have hR := navierStokesCellResiduals_momentum_ae (rectangleEmbedding M (M.owner K)) ν
    (fun j => poissonRectangleCellResidual M (f j) (M.owner K)) w p i
  have hF : (navierStokesCellL2 M.triangulation K (f i) : V → ℝ) =ᵐ[μ[K°[K]]]
      poissonRectangleCellResidual M (f i) (M.owner K) := by
    have hf : (poissonRectangleCellResidual M (f i) (M.owner K) : V → ℝ)
        =ᵐ[μ[C°[M.owner K]]] f i := Lp.coeFn_monoMeasureL _ _
    have hf' : (poissonRectangleCellResidual M (f i) (M.owner K) : V → ℝ)
        =ᵐ[μ[K°[K]]] f i := ae_mono (Measure.restrict_mono h le_rfl) hf
    exact (Lp.coeFn_monoMeasureL _ _).trans hf'.symm
  have hW (j : Fin 2) : fn (navierStokesOwnerTriangleRestrict M K (w j)) =ᵐ[μ[K°[K]]]
      fn (w j) := fn_restrictL h (w j)
  have hP : (weakDeriv (navierStokesOwnerTriangleRestrict M K p)
      (MultiIndexLE.single i) : V → ℝ)
      =ᵐ[μ[K°[K]]] weakDeriv p (MultiIndexLE.single i) := weakDeriv_restrictL h p _
  filter_upwards [hT, ae_mono (Measure.restrict_mono h le_rfl) hR, hF,
    laplacian_ownerTriangleRestrict_ae M K (w i), ae_all_iff.2 hW,
    ae_all_iff.2 (loweredFirstDeriv_ownerTriangleRestrict_ae M K w i), hP]
    with x hT hR hF hL hW hD hP
  rw [hT, hR, hF, hL]
  simp only [hW, hD, hP]

private theorem sum_ownerL2Pairings [Fintype I]
    (r s : ∀ i, StokesPressure C°[i])
    (rK sK : ∀ K : M.triangulation.elems, StokesPressure K°[K])
    (hr : ∀ K, (rK K : V → ℝ) =ᵐ[μ[K°[K]]] r (M.owner K))
    (hs : ∀ K, (sK K : V → ℝ) =ᵐ[μ[K°[K]]] s (M.owner K)) :
    (∑ i, ⟪r i, s i⟫_ℝ) = ∑ K, ⟪rK K, sK K⟫_ℝ := by
  classical
  have hpair (i : I) :
      ⟪r i, s i⟫_ℝ = ∑ K : {K : M.triangulation.elems // M.owner K = i},
        ⟪rK K.val, sK K.val⟫_ℝ := by
    rw [L2.inner_eq_integral_mul,
      poissonRectangle_integral_eq_sum_owner M i (fun x => r i x * s i x)
        ((Lp.memLp (r i)).integrable_mul (Lp.memLp (s i)))]
    refine Finset.sum_congr rfl fun ⟨K, hK⟩ _ => ?_
    rw [L2.inner_eq_integral_mul]
    subst i
    exact integral_congr_ae ((hr K).mul (hs K)).symm
  simp only [hpair]
  exact poissonRectangle_sum_over_owners M (fun K => ⟪rK K, sK K⟫_ℝ)

private theorem rectangleTest_ownerTriangle_ae (v : H[1,D]) (K : M.triangulation.elems) :
    (weakDeriv (navierStokesCellTest M.triangulation K v) 0 : V → ℝ) =ᵐ[μ[K°[K]]]
      weakDeriv (poissonRectangleRestrictH1 M (M.owner K) v) 0 := by
  have h := poissonRectangleTriangle_le_owner M K
  have hR : fn (poissonRectangleRestrictH1 M (M.owner K) v) =ᵐ[μ[C°[M.owner K]]] fn v :=
    fn_restrictL (M.cell_le _) v
  have hR' : fn (poissonRectangleRestrictH1 M (M.owner K) v) =ᵐ[μ[K°[K]]] fn v :=
    ae_mono (Measure.restrict_mono h le_rfl) hR
  exact (fn_restrictL (M.triangulation.Kopens_le K) v).trans hR'.symm

private theorem rectangleL2_ownerTriangle_ae (q : P) (K : M.triangulation.elems) :
    (navierStokesCellL2 M.triangulation K q : V → ℝ) =ᵐ[μ[K°[K]]]
      poissonRectangleCellResidual M q (M.owner K) := by
  have h := poissonRectangleTriangle_le_owner M K
  have hR : (poissonRectangleCellResidual M q (M.owner K) : V → ℝ)
      =ᵐ[μ[C°[M.owner K]]] q := Lp.coeFn_monoMeasureL _ _
  have hR' : (poissonRectangleCellResidual M q (M.owner K) : V → ℝ)
      =ᵐ[μ[K°[K]]] q := ae_mono (Measure.restrict_mono h le_rfl) hR
  exact (Lp.coeFn_monoMeasureL _ _).trans hR'.symm

/-- Momentum and divergence residuals in the physical cell volume space. -/
def navierStokesRectangleCellResiduals (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (i : I) :
    (Fin 2 → StokesPressure C°[i]) × StokesPressure C°[i] :=
  navierStokesCellResiduals (rectangleEmbedding M i) ν
    (fun j => poissonRectangleCellResidual M (f j) i) (w i) (p i)

/-- The rectangular divergence is the restriction of the global weak divergence
whenever the broken higher-order field represents a conforming velocity. -/
theorem navierStokesRectangleCellResiduals_continuity (ν : ℝ) (f : Fin 2 → P)
    (uh : U) (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (i : I) :
    (navierStokesRectangleCellResiduals M ν f w r i).2 =
      poissonRectangleCellResidual M (stokesDivergence D uh) i := by
  change stokesDivergence C°[i] (stokesVelocityOfH2 C°[i] (w i)) =
    poissonRectangleCellResidual M (stokesDivergence D uh) i
  simp only [stokesDivergence_apply, hw, poissonRectangleCellResidual, map_sum]
  rfl

private abbrev refiningResiduals (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (K : M.triangulation.elems) :
    (Fin 2 → StokesPressure K°[K]) × StokesPressure K°[K] :=
  navierStokesCellResiduals (triangleEmbedding M K) ν
    (fun j => navierStokesCellL2 M.triangulation K (f j))
    (fun j => navierStokesOwnerTriangleRestrict M K (w (M.owner K) j))
    (navierStokesOwnerTriangleRestrict M K (p (M.owner K)))

private theorem rectangleMomentum_eq_sum_refining [Fintype I] (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) :
    (∑ i, ∑ j, Elliptic.load C°[i] ((navierStokesRectangleCellResiduals M ν f w p i).1 j)
      (poissonRectangleRestrictH1 M i (v j))) =
    ∑ K, ∑ j, Elliptic.load K°[K] ((refiningResiduals M ν f w p K).1 j)
      (navierStokesCellTest M.triangulation K (v j)) := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)),
    Finset.sum_comm (s := (Finset.univ : Finset M.triangulation.elems))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Elliptic.load_apply_inner]
  exact sum_ownerL2Pairings M _ _ _ _
    (fun K => momentum_ownerTriangleRestrict_ae M ν f K (w (M.owner K)) (p (M.owner K)) j)
    (rectangleTest_ownerTriangle_ae M (v j))

private theorem rectangleContinuity_eq_sum_refining [Fintype I] (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (q : P) :
    (∑ i, ⟪(navierStokesRectangleCellResiduals M ν f w p i).2,
      poissonRectangleCellResidual M q i⟫_ℝ) =
    ∑ K,
      ⟪(refiningResiduals M ν f w p K).2, navierStokesCellL2 M.triangulation K q⟫_ℝ := by
  exact sum_ownerL2Pairings M _ _ _ _
    (fun K => divergence_ownerTriangleRestrict_ae M K (w (M.owner K)))
    (rectangleL2_ownerTriangle_ae M q)

/-- The mixed residual on physical rectangular cell volumes and skeleton subedges. -/
def navierStokesRectangularLocalizedResidual [Fintype I] (ν : ℝ) (f : Fin 2 → P)
    (ΓD : Set V) (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) (q : P) : ℝ := by
  classical
  exact (∑ i, ∑ j, Elliptic.load C°[i] ((navierStokesRectangleCellResiduals M ν f w p i).1 j)
      (poissonRectangleRestrictH1 M i (v j))) +
    (∑ i, ⟪(navierStokesRectangleCellResiduals M ν f w p i).2,
      poissonRectangleCellResidual M q i⟫_ℝ) -
    ∑ e ∈ Finset.univ.filter M.IsPhysicalIncidence,
      navierStokesRectangleSubedgePairing M ν ΓD gN w p v e

open scoped Classical in
private theorem rectangleSubedges_eq_sum_refining (hI : M.triangulation.InteriorEdgesSubset)
    (ν : ℝ) (ΓD : Set V)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) :
    (∑ K, ∑ j, ∑ a : Fin 3, ∫ x, M.triangulation.boundaryFluxResidual
      (ownerTriangleTraction M ν w p j) ΓD (gN j) K a x *
      M.triangulation.elemTraceL 2 p₂ K (v j) x ∂λ[K,a]) =
      ∑ e ∈ Finset.univ.filter M.IsPhysicalIncidence,
        navierStokesRectangleSubedgePairing M ν ΓD gN w p v e := by
  classical
  calc
    _ = ∑ e : M.triangulation.elems × Fin 3,
        navierStokesRectangleSubedgePairing M ν ΓD gN w p v e := by
      refine Eq.trans ?_
        (Fintype.sum_prod_type' (fun K a =>
          navierStokesRectangleSubedgePairing M ν ΓD gN w p v (K, a))).symm
      refine Finset.sum_congr rfl fun K _ => ?_
      exact Finset.sum_comm
    _ = _ := poissonRectangle_sum_over_physical_incidences M _
      (navierStokesRectangleSubedgePairing_eq_zero M hI ν ΓD gN w p v)

/-- The physical rectangular residual exactly regroups its refining triangle residuals. -/
theorem navierStokesRectangularLocalizedResidual_eq [Fintype I]
    (hI : M.triangulation.InteriorEdgesSubset) (ν : ℝ) (f : Fin 2 → P)
    (ΓD : Set V) (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) (q : P) :
    navierStokesRectangularLocalizedResidual M ν f ΓD gN w p v q =
    navierStokesMixedLocalizedResidual M.triangulation ν f ΓD gN
      (fun K j => navierStokesOwnerTriangleRestrict M K (w (M.owner K) j))
      (fun K => navierStokesOwnerTriangleRestrict M K (p (M.owner K))) v q := by
  classical
  have hM := rectangleMomentum_eq_sum_refining M ν f w p v
  have hC := rectangleContinuity_eq_sum_refining M ν f w p q
  have hE := rectangleSubedges_eq_sum_refining M hI ν ΓD gN w p v
  simp only [navierStokesRectangularLocalizedResidual, navierStokesMixedLocalizedResidual,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hM, hC, ← hE]
  let mom := ∑ K, ∑ j, Elliptic.load K°[K] ((refiningResiduals M ν f w p K).1 j)
    (navierStokesCellTest M.triangulation K (v j))
  let div := ∑ K,
    ⟪(refiningResiduals M ν f w p K).2, navierStokesCellL2 M.triangulation K q⟫_ℝ
  let edge := ∑ K, ∑ j, ∑ a : Fin 3, ∫ x, M.triangulation.boundaryFluxResidual
    (ownerTriangleTraction M ν w p j) ΓD (gN j) K a x *
    M.triangulation.elemTraceL 2 p₂ K (v j) x ∂λ[K,a]
  change mom + div - edge = mom - edge + div
  abel

private theorem rectangleVelocity_refining_eq (uh : U)
    (w : ∀ i, Fin 2 → H[2,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (K : M.triangulation.elems) (j : Fin 2) :
    stokesVelocityOfH2 K°[K]
      (fun j => navierStokesOwnerTriangleRestrict M K (w (M.owner K) j)) j =
      navierStokesCellTest M.triangulation K (uh j) := by
  apply ext_of_fn_ae_eq
  have htest := (rectangleTest_ownerTriangle_ae M (uh j) K).symm
  change fn (poissonRectangleRestrictH1 M (M.owner K) (uh j)) =ᵐ[μ[K°[K]]]
    fn (navierStokesCellTest M.triangulation K (uh j)) at htest
  rw [← hw (M.owner K) j, stokesVelocityOfH2_fn] at htest
  rw [stokesVelocityOfH2_fn]
  exact (fn_restrictL (poissonRectangleTriangle_le_owner M K) (w (M.owner K) j)).trans htest

private theorem rectanglePressure_refining_eq (ph : P) (r : ∀ i, H[1,C°[i]])
    (hr : ∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i)
    (K : M.triangulation.elems) :
    weakDeriv (navierStokesOwnerTriangleRestrict M K (r (M.owner K))) 0 =
      navierStokesCellL2 M.triangulation K ph := by
  apply Lp.ext
  have htest := (rectangleL2_ownerTriangle_ae M ph K).symm
  rw [← hr (M.owner K)] at htest
  exact (fn_restrictL (poissonRectangleTriangle_le_owner M K) (r (M.owner K))).trans htest

/-- The mixed weak momentum and continuity residuals equal their assembly
on rectangular volumes and physical refinement subedges. -/
theorem navierStokesRectangularLocalizedResidual_eq_weak [Fintype I]
    (A : NavierStokesL4Embedding D) (hI : M.triangulation.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    (uh v : U) (ph q : P) (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (hr : ∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i)
    (hv : stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓD v = 0) :
    (navierStokesLoad D f +
      stokesWeakLoad D (stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓN[ΓD]) gN) v -
        ν * stokesVelocityForm D uh v - navierStokesConvection D A uh uh v +
        stokesPressureForm D ph v + stokesPressureForm D q uh =
      navierStokesRectangularLocalizedResidual M ν f ΓD gN w r v q := by
  exact (navierStokesMixedLocalizedResidual_eq M.triangulation A hI ν f hΓD gN uh v ph q _ _
    (rectangleVelocity_refining_eq M uh w hw) (rectanglePressure_refining_eq M ph r hr) hv).trans
    (navierStokesRectangularLocalizedResidual_eq M hI ν f ΓD gN w r v q).symm

/-- **Equation (8.63)** on fitted physical rectangles, with mixed Dirichlet
and natural data. The volume terms use the original rectangles. Shared
physical sides may be subdivided by the conforming triangulation. -/
theorem equation_8_63_rectangular [Fintype I]
    (A : NavierStokesL4Embedding D) (hI : M.triangulation.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) {ν : ℝ} (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN[ΓD]))
    {gD : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓD)}
    {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad D A
      (stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓD) gD ν
      (navierStokesLoad D f + stokesWeakLoad D
        (stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓN[ΓD]) gN) u p)
    (uh : U) (ph : P) (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (hr : ∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i)
    (v : U) (q : P) (hv : stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓD v = 0) :
    navierStokesStokesForm D ν (u - uh) (p - ph) v q +
      convectionDifference D A uh (u - uh) v =
        navierStokesRectangularLocalizedResidual M ν f ΓD gN w r v q := by
  rw [navierStokesRectangularLocalizedResidual_eq M hI]
  exact equation_8_63_mixed M.triangulation A hI hΓD f gN hu uh ph _ _
    (rectangleVelocity_refining_eq M uh w hw) (rectanglePressure_refining_eq M ph r hr) v q hv

local notation "S" => I × Fin 4
local notation "σs[" e "]" => poissonRectangleSideMeasure M e

variable (R : PoissonRectangleSideRefinement M)

private noncomputable def sideFlux (ν : ℝ) (ΓD : Set V)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2) (e : S) : V → ℝ :=
  let t := (R.side e).val
  M.triangulation.boundaryFluxResidual (ownerTriangleTraction M ν w p j) ΓD (gN j) t.1 t.2

private theorem memLp_sideFlux (ν : ℝ) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2) (e : S) :
    MemLp (sideFlux M R ν ΓD gN w p j e) 2 σs[e] := by
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
  exact M.triangulation.memLp_boundaryFluxResidual (ownerTriangleTraction M ν w p j) hΓD
    (gN j) (R.side e).val.1 (R.side e).val.2

/-- The momentum flux residual in the physical arclength space on a whole rectangular side. -/
def navierStokesRectangleSideResidual (ν : ℝ) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2) (e : S) :
    Lp ℝ 2 σs[e] :=
  (memLp_sideFlux M R ν hΓD gN w p j e).toLp (sideFlux M R ν ΓD gN w p j e)

private theorem rectangleSidePairing_eq_subedge (ν : ℝ) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) (e : S) :
    (∑ j, ⟪navierStokesRectangleSideResidual M R ν hΓD gN w p j e,
        poissonRectangleSideTraceL M R e (v j)⟫_ℝ) =
      navierStokesRectangleSubedgePairing M ν ΓD gN w p v (R.side e).val := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_eq_integral_mul]
  have hr := (memLp_sideFlux M R ν hΓD gN w p j e).coeFn_toLp
  have ht := poissonRectangleSideTraceL_ae_eq M R e (v j)
  refine (integral_congr_ae (hr.mul ht)).trans ?_
  exact congrArg (fun μ : Measure V =>
    ∫ x, sideFlux M R ν ΓD gN w p j e x * poissonRectangleSideTrace M R e (v j) x ∂μ)
    (poissonRectangleSideMeasure_eq_triangleEdge M R e).symm

/-- The mixed rectangular action expressed with residual values and test traces
in the Hilbert spaces on the physical volumes and whole sides. -/
theorem navierStokesRectangularLocalizedResidual_eq_sum_sides [Fintype I]
    (ν : ℝ) (f : Fin 2 → P) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (v : U) (q : P) :
    navierStokesRectangularLocalizedResidual M ν f ΓD gN w p v q =
      (∑ j, ∑ i, (⟪(navierStokesRectangleCellResiduals M ν f w p i).1 j,
        weakDeriv (poissonRectangleRestrictH1 M i (v j)) 0⟫_ℝ -
        ∑ a, ⟪navierStokesRectangleSideResidual M R ν hΓD gN w p j (i, a),
          poissonRectangleSideTraceL M R (i, a) (v j)⟫_ℝ)) +
      ∑ i, ⟪(navierStokesRectangleCellResiduals M ν f w p i).2,
        poissonRectangleCellResidual M q i⟫_ℝ := by
  classical
  let g := navierStokesRectangleSubedgePairing M ν ΓD gN w p v
  have hside : (∑ e ∈ Finset.univ.filter M.IsPhysicalIncidence, g e) =
      ∑ e : S, g (R.side e).val := by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact (Fintype.sum_equiv R.side (fun e => g (R.side e).val) (fun e => g e.val)
      (fun _ => rfl)).symm
  have hE :
      (∑ e ∈ Finset.univ.filter M.IsPhysicalIncidence, g e) =
        ∑ j, ∑ i, ∑ a, ⟪navierStokesRectangleSideResidual M R ν hΓD gN w p j (i, a),
          poissonRectangleSideTraceL M R (i, a) (v j)⟫_ℝ := by
    rw [hside]
    simp_rw [g, ← rectangleSidePairing_eq_subedge M R ν hΓD gN w p v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Fintype.sum_prod_type' (fun i a => ⟪navierStokesRectangleSideResidual M R ν hΓD gN
      w p j (i, a), poissonRectangleSideTraceL M R (i, a) (v j)⟫_ℝ)
  simp only [navierStokesRectangularLocalizedResidual, Elliptic.load_apply_inner,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  change _ + _ - (∑ e ∈ Finset.univ.filter M.IsPhysicalIncidence, g e) = _
  rw [hE]
  abel

open scoped Classical in
/-- The mixed traction residual vanishes on each selected essential exterior side. -/
theorem navierStokesRectangleSideResidual_eq_zero_of_essential
    (B : Finset (I × Fin 4))
    (hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M R e)
    (ν : ℝ)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[M.essentialSides B]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2)
    (e : I × Fin 4) (he : e ∈ B) :
    navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B) gN w p j e = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hr := (memLp_sideFlux M R ν (M.measurableSet_essentialSides B) gN w p j e).coeFn_toLp
  have hs := ae_mem_segment ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))
  have hb : M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2 := hB e he
  refine hr.trans ?_
  filter_upwards [hs] with x hx
  have hD : x ∈ M.essentialSides B := mem_iUnion₂.mpr ⟨e, he, hx⟩
  simp only [sideFlux, M.triangulation.boundaryFluxResidual_boundary _ (gN j) hb]
  have hxN : x ∉ ΓN[M.essentialSides B] := fun h => h.2 hD
  exact indicator_of_notMem hxN _

/-- A vanishing broken velocity, pressure, and natural datum have zero
physical traction residual on every fitted rectangle side. -/
theorem navierStokesRectangleSideResidual_zero_fields (ν : ℝ)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (j : Fin 2) (e : S) :
    navierStokesRectangleSideResidual M R ν hΓD 0 0 0 j e = 0 := by
  have hq (K : M.triangulation.elems) : ownerTriangleTraction M ν 0 0 j K = 0 := by
    let tr := M.triangulation.elemTraceFamily K
    have hz : tr.normalTrace (0 : H[2,K°[K]]) =ᵐ[(M.triangulation.elemBoundaryData K).σ] 0 := by
      simpa only [zero_smul] using tr.normalTrace_smul (0 : ℝ) (0 : H[2,K°[K]])
    have ht : (tr.traceL 2 p₂ (0 : H[1,K°[K]]) : V → ℝ)
        =ᵐ[(M.triangulation.elemBoundaryData K).σ] 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    apply Lp.eq_zero_iff_ae_eq_zero.2
    simp only [ownerTriangleTraction, Pi.zero_apply, navierStokesOwnerTriangleRestrict, map_zero]
    refine (navierStokesOutwardTraction_ae_eq tr ν 0 0 j).trans ?_
    filter_upwards [hz, ht] with x hx hy
    simp only [Pi.zero_apply] at hx hy
    change ν * tr.normalTrace 0 x - (tr.traceL 2 p₂ 0 : V → ℝ) x * _ = 0
    rw [hx, hy, mul_zero, zero_mul, sub_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (memLp_sideFlux M R ν hΓD 0 0 0 j e).coeFn_toLp.trans ?_
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
  let K := (R.side e).val.1
  let a := (R.side e).val.2
  let q := ownerTriangleTraction M ν 0 0 j
  let g : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]) := 0
  change M.triangulation.boundaryFluxResidual q ΓD g K a =ᵐ[λ[K,a]] (0 : V → ℝ)
  have hqa : (q K : V → ℝ) =ᵐ[λ[K,a]] 0 := by
    change ((ownerTriangleTraction M ν 0 0 j K : Lp ℝ 2 _) : V → ℝ) =ᵐ[λ[K,a]] 0
    rw [hq K]
    exact ae_mono (edgeMeasure_le_triangleBoundaryMeasure K.val a) (Lp.coeFn_zero ℝ 2 _)
  by_cases hb : M.triangulation.IsBoundaryEdge K a
  · rw [M.triangulation.boundaryFluxResidual_boundary q g hb]
    have hgRestr : (g : V → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict ΓN[ΓD]] 0 :=
      Lp.coeFn_zero ℝ 2 _
    have hg : ΓN[ΓD].indicator (g : V → ℝ) =ᵐ[λ[K,a]] 0 := by
      have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
      have hg' := (ae_eq_restrict_iff_indicator_ae_eq hΓN).mp hgRestr
      rw [Set.indicator_zero'] at hg'
      exact ae_mono (M.triangulation.edgeMeasure_le_boundaryMeasure hb) hg'
    filter_upwards [hqa, hg] with x hqx hgx
    change q K x = 0 at hqx
    by_cases hx : x ∈ ΓN[ΓD]
    · simp only [Set.indicator_of_mem hx, Pi.zero_apply] at hgx
      rw [Set.indicator_of_mem hx]
      change q K x - g x = 0
      rw [hqx, hgx, sub_zero]
    · simp [hx]
  · let L := M.triangulation.partner K a hb
    have hp : M.triangulation.IsPartner K a L.1 L.2 :=
      M.triangulation.isPartner_partner K a hb
    have hqL : (q L.1 : V → ℝ) =ᵐ[λ[K,a]] 0 := by
      have hmeas : λ[L.1,L.2] = λ[K,a] := hp.edgeMeasure_eq
      rw [← hmeas]
      change ((ownerTriangleTraction M ν 0 0 j L.1 : Lp ℝ 2 _) : V → ℝ) =ᵐ[λ[L.1,L.2]] 0
      rw [hq L.1]
      exact ae_mono (edgeMeasure_le_triangleBoundaryMeasure L.1.val L.2) (Lp.coeFn_zero ℝ 2 _)
    filter_upwards [hqa, hqL] with x hqx hqLx
    change M.triangulation.boundaryFluxResidual q ΓD g K a x = 0
    rw [M.triangulation.boundaryFluxResidual_interior q g hp,
      show q K x = 0 from hqx, show q L.1 x = 0 from hqLx, add_zero, zero_div]


end
end ElmanSilvesterWathen.Chapter08
