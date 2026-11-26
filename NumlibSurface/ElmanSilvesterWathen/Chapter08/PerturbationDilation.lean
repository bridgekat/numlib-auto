/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.FlowDilation
import Numlib.Analysis.Sobolev.Boundary.LipschitzDilation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzTrace

/-! # Rescaling the physical weak perturbation equations -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {L : ℝ}

local notation "V" => FlowSpace d
local notation "dilate[" hL "," Ω "]" =>
  affinePreimage (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω

private theorem velocityDilation_mem_zeroBoundary (hL : L ≠ 0) {v : StokesVelocity Ω}
    (hv : v ∈ stokesZeroBoundaryVelocity Ω) :
    navierStokesVelocityDilation hL v ∈ stokesZeroBoundaryVelocity (dilate[hL,Ω]) :=
  fun i => SobolevEuclidean.dilationL_mem_zero hL (hv i)

private theorem exists_zeroBoundary_velocityDilation (hL : L ≠ 0)
    {v : StokesVelocity (dilate[hL,Ω])}
    (hv : v ∈ stokesZeroBoundaryVelocity (dilate[hL,Ω])) :
    ∃ w : stokesZeroBoundaryVelocity Ω, navierStokesVelocityDilation hL w = v := by
  choose g hg he using fun i => SobolevEuclidean.exists_zero_mem_dilationL_eq hL (hv i)
  let w : StokesVelocity Ω := WithLp.toLp 2 g
  exact ⟨⟨w, hg⟩, PiLp.ext he⟩

private theorem navierStokesLoad_smul_force (c : ℝ) (f : Fin d → StokesPressure Ω)
    (v : StokesVelocity Ω) :
    navierStokesLoad Ω (fun i => c • f i) v = c * navierStokesLoad Ω f v := by
  simp [navierStokesLoad, Elliptic.load_apply_inner, real_inner_smul_left, Finset.mul_sum]

set_option maxHeartbeats 2500000 in
-- Apply the trilinear scaling separately to the three terms of the perturbation.
private theorem convectionDifference_dilation_smul (hL : L ≠ 0) (s : ℝ)
    (E : NavierStokesL4Embedding Ω) (E' : NavierStokesL4Embedding (dilate[hL,Ω]))
    (u e v : StokesVelocity Ω) :
    convectionDifference (dilate[hL,Ω]) E'
        (s • navierStokesVelocityDilation hL u) (s • navierStokesVelocityDilation hL e)
        (navierStokesVelocityDilation hL v) =
      ((|L| ^ d)⁻¹ * L * s ^ 2) * convectionDifference Ω E u e v := by
  rw [equation_8_21, equation_8_21]
  simp only [map_smul, smul_apply, smul_eq_mul, navierStokesConvection_dilation hL E E']
  ring

set_option maxHeartbeats 3500000 in
-- Compose the bounded physical L² pullback with the affine time change.
private theorem velocityL2Component_hasDerivAt_dilation (hL : L ≠ 0) (s α τ : ℝ)
    {e : ℝ → StokesVelocity Ω} {a : Fin d → StokesPressure Ω}
    (h : ∀ i, HasDerivAt (fun t => velocityL2Component Ω i (e t)) (a i) (α * τ)) (i : Fin d) :
    HasDerivAt
      (fun t => velocityL2Component (dilate[hL,Ω]) i
        (s • navierStokesVelocityDilation hL (e (α * t))))
      ((s * α) • Lp.dilationL2 hL (a i)) τ := by
  have hα : HasDerivAt (α * ·) α τ := by simpa using (hasDerivAt_id τ).const_mul α
  have htime := (h i).scomp τ hα
  let Q : StokesPressure Ω →L[ℝ] StokesPressure (dilate[hL,Ω]) := s • Lp.dilationL2 hL
  have hresult := Q.hasFDerivAt.comp_hasDerivAt τ htime
  change HasDerivAt (fun t => Q (velocityL2Component Ω i (e (α * t)))) (Q (α • a i)) τ at hresult
  simpa only [map_smul, velocityL2Component_dilation, Q, smul_apply, smul_smul, mul_comm α s]
    using hresult

set_option maxHeartbeats 8500000 in
-- The transformed mixed rows share the same scalar factor in physical volume.
/-- **Section 8.2.1, preceding (8.26).** Full homogeneous weak perturbation
equations and their physical time derivative transport to the nondimensional
variables. The two physical trace kernels are the homogeneous Sobolev spaces. -/
theorem weakNavierStokes_perturbation_rescale
    (hL : 0 < L) {U ν : ℝ} (hU : 0 < U) (hν : 0 < ν)
    {B : BoundaryData Ω} {B' : BoundaryData (dilate[hL.ne',Ω])}
    (T : B.TraceFamily) (T' : B'.TraceFamily)
    (hT : (stokesBoundaryTrace Ω T univ).ker = stokesZeroBoundaryVelocity Ω)
    (hT' : (stokesBoundaryTrace (dilate[hL.ne',Ω]) T' univ).ker =
      stokesZeroBoundaryVelocity (dilate[hL.ne',Ω]))
    (E : NavierStokesL4Embedding Ω) (E' : NavierStokesL4Embedding (dilate[hL.ne',Ω]))
    (u : StokesVelocity Ω) (e : ℝ → StokesVelocity Ω)
    (a : Fin d → StokesPressure Ω) (p : StokesPressure Ω) (τ : ℝ)
    (h : IsNavierStokesPerturbation Ω E (stokesBoundaryTrace Ω T univ) ν
      u (e ((L ^ 2 / ν) * τ)) a p)
    (hd : ∀ i, HasDerivAt (fun t => velocityL2Component Ω i (e t)) (a i) ((L ^ 2 / ν) * τ)) :
    let Ω' := dilate[hL.ne',Ω]
    let X := navierStokesVelocityDilation (Ω := Ω) hL.ne'
    let Q := Lp.dilationL2 (Ω := Ω) hL.ne'
    let α := L ^ 2 / ν
    let u' := U⁻¹ • X u
    let e' (t : ℝ) := U⁻¹ • X (e (α * t))
    let a' (i : Fin d) := (L ^ 2 / (ν * U)) • Q (a i)
    let p' := (L / (ν * U)) • Q p
    IsNavierStokesPerturbationForLoad Ω' E' (stokesBoundaryTrace Ω' T' univ)
      1 (reynoldsNumber U L ν) u' (e' τ) a' p' 0 ∧
    ∀ i, HasDerivAt (fun t => velocityL2Component Ω' i (e' t)) (a' i) τ := by
  intro Ω' X Q α u' e' a' p'
  let w := e (α * τ)
  let J := (|L| ^ d)⁻¹
  have hw : w ∈ (stokesBoundaryTrace Ω T univ).ker := h.1
  have hw₀ : w ∈ stokesZeroBoundaryVelocity Ω := hT ▸ hw
  have hdiv : stokesDivergence Ω w = 0 := by
    have hf := h.2.2 (stokesDivergence Ω w)
    change ⟪stokesDivergence Ω w, stokesDivergence Ω w⟫_ℝ = 0 at hf
    exact inner_self_eq_zero.mp hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change e' τ ∈ (stokesBoundaryTrace Ω' T' univ).ker
    rw [hT']
    exact (stokesZeroBoundaryVelocity Ω').smul_mem _ (velocityDilation_mem_zeroBoundary hL.ne' hw₀)
  · intro v
    have hv : (v : StokesVelocity Ω') ∈ stokesZeroBoundaryVelocity Ω' := hT' ▸ v.property
    obtain ⟨z, hz⟩ := exists_zeroBoundary_velocityDilation hL.ne' hv
    let z₀ : (stokesBoundaryTrace Ω T univ).ker := ⟨z, hT.symm ▸ z.property⟩
    have ho := h.2.1 z₀
    change navierStokesLoad Ω a z + 1 * convectionDifference Ω E u w z +
      ν * stokesVelocityForm Ω w z - stokesPressureForm Ω p z = 0 at ho
    change navierStokesLoad Ω' (fun i => (L ^ 2 / (ν * U)) • Q (a i)) (v : StokesVelocity Ω') +
        reynoldsNumber U L ν * convectionDifference Ω' E' (U⁻¹ • X u) (U⁻¹ • X w) v +
        1 * stokesVelocityForm Ω' (U⁻¹ • X w) v -
        stokesPressureForm Ω' ((L / (ν * U)) • Q p) v = 0
    rw [← hz, navierStokesLoad_smul_force, navierStokesLoad_dilation,
      convectionDifference_dilation_smul hL.ne' U⁻¹ E E' u w z, map_smul, smul_apply, smul_eq_mul,
      stokesVelocityForm_dilation, map_smul, smul_apply, smul_eq_mul, stokesPressureForm_dilation]
    unfold reynoldsNumber
    calc
      _ = (J * L ^ 2 / (ν * U)) *
          (navierStokesLoad Ω a z + 1 * convectionDifference Ω E u w z +
            ν * stokesVelocityForm Ω w z - stokesPressureForm Ω p z) := by
        dsimp only [J]
        field_simp [hν.ne', hU.ne']
      _ = 0 := by rw [ho, mul_zero]
  · intro q
    change ⟪q, stokesDivergence Ω' (U⁻¹ • X w)⟫_ℝ = 0
    rw [map_smul, stokesDivergence_dilation, hdiv, map_zero, smul_zero, smul_zero, inner_zero_right]
  · intro i
    have hrate : U⁻¹ * α = L ^ 2 / (ν * U) := by
      dsimp only [α]
      field_simp [hν.ne', hU.ne']
    simpa only [hrate] using velocityL2Component_hasDerivAt_dilation hL.ne' U⁻¹ α τ hd i


set_option maxHeartbeats 5500000 in
-- Specialize the trace kernels to the geometric traces of the two Lipschitz domains.
/-- The physical enclosed Lipschitz perturbation equations rescale to the
weak equations behind (8.26), using the inherited geometry on the dilated domain. -/
theorem weakNavierStokes_perturbation_rescale_lipschitz
    {n : ℕ} {G : Opens (FlowSpace (n + 1))}
    (hG : IsLipschitzDomain (G : Set (FlowSpace (n + 1))))
    (hb : Bornology.IsBounded (G : Set (FlowSpace (n + 1))))
    {l U ν : ℝ} (hl : 0 < l) (hU : 0 < U) (hν : 0 < ν)
    (E : NavierStokesL4Embedding G)
    (E' : NavierStokesL4Embedding
      (affinePreimage (EuclideanSpace.dilationEquiv (d := n + 1) hl.ne') 0 G))
    (u : StokesVelocity G) (e : ℝ → StokesVelocity G)
    (a : Fin (n + 1) → StokesPressure G) (p : StokesPressure G) (τ : ℝ)
    (h : IsNavierStokesPerturbation G E (stokesBoundaryTrace G (hG.traceFamily hb) univ) ν
      u (e ((l ^ 2 / ν) * τ)) a p)
    (hd : ∀ i, HasDerivAt (fun t => velocityL2Component G i (e t)) (a i) ((l ^ 2 / ν) * τ)) :
    let G' := affinePreimage (EuclideanSpace.dilationEquiv (d := n + 1) hl.ne') 0 G
    let hG' := hG.preimage_pos_dilation hl
    let hb' := EuclideanSpace.isBounded_affinePreimage_dilation hl hb
    let X := navierStokesVelocityDilation (Ω := G) hl.ne'
    let Q := Lp.dilationL2 (Ω := G) hl.ne'
    let α := l ^ 2 / ν
    let u' := U⁻¹ • X u
    let e' (t : ℝ) := U⁻¹ • X (e (α * t))
    let a' (i : Fin (n + 1)) := (l ^ 2 / (ν * U)) • Q (a i)
    let p' := (l / (ν * U)) • Q p
    IsNavierStokesPerturbationForLoad G' E' (stokesBoundaryTrace G' (hG'.traceFamily hb') univ)
      1 (reynoldsNumber U l ν) u' (e' τ) a' p' 0 ∧
    ∀ i, HasDerivAt (fun t => velocityL2Component G' i (e' t)) (a' i) τ := by
  let hG' := hG.preimage_pos_dilation hl
  let hb' := EuclideanSpace.isBounded_affinePreimage_dilation hl hb
  exact weakNavierStokes_perturbation_rescale hl hU hν (hG.traceFamily hb) (hG'.traceFamily hb')
    (stokesLipschitzFullTrace_ker_eq_zeroBoundary hG hb)
    (stokesLipschitzFullTrace_ker_eq_zeroBoundary hG' hb') E E' u e a p τ h hd

end
end ElmanSilvesterWathen.Chapter08
