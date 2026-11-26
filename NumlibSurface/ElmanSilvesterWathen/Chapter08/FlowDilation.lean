/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.DilationL2
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-! # Physical dilation of weak flow forms -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {L : ℝ}

local notation "V" => FlowSpace d
local notation "H[" Ω "]" => SobolevEuclidean d 1 2 Ω
local notation "μ[" Ω "]" => Measure.restrict volume (Ω : Set V)
local notation "dilate[" hL "," Ω "]" =>
  affinePreimage (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω

/-- Pull a physical velocity back by applying the dilation to each component. -/
def navierStokesVelocityDilation (hL : L ≠ 0) (u : StokesVelocity Ω) :
    StokesVelocity (dilate[hL,Ω]) :=
  WithLp.toLp 2 (fun i => SobolevEuclidean.dilationL hL (u i))

/-- Each velocity component is pulled back on the same physical domain. -/
@[simp] theorem navierStokesVelocityDilation_apply (hL : L ≠ 0) (u : StokesVelocity Ω)
    (i : Fin d) : navierStokesVelocityDilation hL u i = SobolevEuclidean.dilationL hL (u i) :=
  rfl

set_option maxHeartbeats 2500000 in
-- Pull back both weak derivatives in the physical volume integral.
private theorem dirichletForm_dilation (hL : L ≠ 0) (u v : H[Ω]) :
    Elliptic.dirichletForm (dilate[hL,Ω])
      (SobolevEuclidean.dilationL hL u) (SobolevEuclidean.dilationL hL v) =
        ((|L| ^ d)⁻¹ * L ^ 2) * Elliptic.dirichletForm Ω u v := by
  rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
  let g (x : V) := ∑ i : Fin d, weakDeriv u (MultiIndexLE.single i) x *
    weakDeriv v (MultiIndexLE.single i) x
  have hpoint : (fun x => ∑ i : Fin d,
      weakDeriv (SobolevEuclidean.dilationL hL u) (MultiIndexLE.single i) x *
        weakDeriv (SobolevEuclidean.dilationL hL v) (MultiIndexLE.single i) x)
      =ᵐ[μ[dilate[hL,Ω]]] fun x => L ^ 2 * g (L • x) := by
    filter_upwards [ae_all_iff.2 (SobolevEuclidean.weakDeriv_dilationL hL u),
      ae_all_iff.2 (SobolevEuclidean.weakDeriv_dilationL hL v)] with x hu hv
    change (∑ i, _) = L ^ 2 * ∑ i : Fin d, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i, hv i]
    ring
  rw [integral_congr_ae hpoint, integral_const_mul, EuclideanSpace.setIntegral_comp_dilation hL g]
  change L ^ 2 * ((|L| ^ d)⁻¹ * ∫ x in (Ω : Set V), g x) = _
  ring

/-- The weak velocity diffusion form scales by two spatial derivatives
and the reciprocal volume Jacobian. -/
theorem stokesVelocityForm_dilation (hL : L ≠ 0) (u v : StokesVelocity Ω) :
    stokesVelocityForm (dilate[hL,Ω]) (navierStokesVelocityDilation hL u)
        (navierStokesVelocityDilation hL v) =
      ((|L| ^ d)⁻¹ * L ^ 2) * stokesVelocityForm Ω u v := by
  simp only [stokesVelocityForm_apply, navierStokesVelocityDilation_apply,
    dirichletForm_dilation, Finset.mul_sum]

set_option maxHeartbeats 3000000 in
-- The physical convection integrals use the weak derivative of the transported field.
/-- The weak convection form scales by one spatial derivative and the
reciprocal volume Jacobian. Both embeddings represent the physical fields. -/
theorem navierStokesConvection_dilation (hL : L ≠ 0) (E : NavierStokesL4Embedding Ω)
    (E' : NavierStokesL4Embedding (dilate[hL,Ω])) (z u v : StokesVelocity Ω) :
    navierStokesConvection (dilate[hL,Ω]) E'
        (navierStokesVelocityDilation hL z) (navierStokesVelocityDilation hL u)
        (navierStokesVelocityDilation hL v) =
      ((|L| ^ d)⁻¹ * L) * navierStokesConvection Ω E z u v := by
  simp only [navierStokesConvection_apply, navierStokesVelocityDilation_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let g (x : V) := fn (z j) x * weakDeriv (u i) (MultiIndexLE.single j) x * fn (v i) x
  have hg : (fun x => fn (SobolevEuclidean.dilationL hL (z j)) x *
      weakDeriv (SobolevEuclidean.dilationL hL (u i)) (MultiIndexLE.single j) x *
        fn (SobolevEuclidean.dilationL hL (v i)) x)
      =ᵐ[μ[dilate[hL,Ω]]] fun x => L * g (L • x) := by
    filter_upwards [SobolevEuclidean.fn_dilationL hL (z j),
      SobolevEuclidean.weakDeriv_dilationL hL (u i) j,
      SobolevEuclidean.fn_dilationL hL (v i)] with x hz hu hv
    rw [hz, hu, hv]
    dsimp only [g]
    ring
  rw [integral_congr_ae hg, integral_const_mul, EuclideanSpace.setIntegral_comp_dilation hL g]
  change L * ((|L| ^ d)⁻¹ * ∫ x in (Ω : Set V), g x) = _
  ring


/-- Pulling back both factors of a physical $L^2$ inner product multiplies
it by the reciprocal volume Jacobian. -/
theorem inner_dilationL2 (hL : L ≠ 0) (p q : StokesPressure Ω) :
    ⟪Lp.dilationL2 hL p, Lp.dilationL2 hL q⟫_ℝ = (|L| ^ d)⁻¹ * ⟪p, q⟫_ℝ := by
  rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  refine (integral_congr_ae ((Lp.coeFn_dilationL2 hL p).mul
    (Lp.coeFn_dilationL2 hL q))).trans ?_
  exact EuclideanSpace.setIntegral_comp_dilation hL (fun x => p x * q x)

/-- The $L^2$ coordinate derivatives commute with pullback with one factor of the scale. -/
theorem weakDeriv_dilationL_eq_smul_dilationL2 (hL : L ≠ 0) (u : H[Ω]) (i : Fin d) :
    weakDeriv (SobolevEuclidean.dilationL hL u) (MultiIndexLE.single i) =
      L • Lp.dilationL2 hL (weakDeriv u (MultiIndexLE.single i)) := by
  apply Lp.ext
  refine (SobolevEuclidean.weakDeriv_dilationL hL u i).trans ?_
  have hc := Lp.coeFn_dilationL2 hL (weakDeriv u (MultiIndexLE.single i))
  have hs := Lp.coeFn_smul L (Lp.dilationL2 hL (weakDeriv u (MultiIndexLE.single i)))
  filter_upwards [hc, hs] with x hx hsmul
  change _ = (L • Lp.dilationL2 hL (weakDeriv u (MultiIndexLE.single i))) x
  rw [hsmul, Pi.smul_apply, hx, smul_eq_mul]

/-- The weak divergence of the pulled-back velocity is the pulled-back
divergence times the spatial scale. -/
theorem stokesDivergence_dilation (hL : L ≠ 0) (v : StokesVelocity Ω) :
    stokesDivergence (dilate[hL,Ω]) (navierStokesVelocityDilation hL v) =
      L • Lp.dilationL2 hL (stokesDivergence Ω v) := by
  simp only [stokesDivergence_apply, navierStokesVelocityDilation_apply,
    weakDeriv_dilationL_eq_smul_dilationL2, map_sum, Finset.smul_sum]

/-- The pressure pairing scales by one derivative and the volume Jacobian. -/
theorem stokesPressureForm_dilation (hL : L ≠ 0) (p : StokesPressure Ω) (v : StokesVelocity Ω) :
    stokesPressureForm (dilate[hL,Ω]) (Lp.dilationL2 hL p) (navierStokesVelocityDilation hL v) =
      ((|L| ^ d)⁻¹ * L) * stokesPressureForm Ω p v := by
  change ⟪Lp.dilationL2 hL p, stokesDivergence (dilate[hL,Ω])
    (navierStokesVelocityDilation hL v)⟫_ℝ = _ * ⟪p, stokesDivergence Ω v⟫_ℝ
  rw [stokesDivergence_dilation, real_inner_smul_right, inner_dilationL2]
  ring

/-- Taking a spatial $L^2$ velocity component commutes with the dilation. -/
theorem velocityL2Component_dilation (hL : L ≠ 0) (v : StokesVelocity Ω) (i : Fin d) :
    velocityL2Component (dilate[hL,Ω]) i (navierStokesVelocityDilation hL v) =
      Lp.dilationL2 hL (velocityL2Component Ω i v) := by
  apply Lp.ext
  exact (SobolevEuclidean.fn_dilationL hL (v i)).trans
    (Lp.coeFn_dilationL2 hL (velocityL2Component Ω i v)).symm

/-- The weak acceleration or force pairing scales by the reciprocal volume Jacobian. -/
theorem navierStokesLoad_dilation (hL : L ≠ 0) (f : Fin d → StokesPressure Ω)
    (v : StokesVelocity Ω) :
    navierStokesLoad (dilate[hL,Ω]) (fun i => Lp.dilationL2 hL (f i))
        (navierStokesVelocityDilation hL v) =
      (|L| ^ d)⁻¹ * navierStokesLoad Ω f v := by
  simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
    Elliptic.load_apply_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Lp.dilationL2 hL (f i),
    velocityL2Component (dilate[hL,Ω]) i (navierStokesVelocityDilation hL v)⟫_ℝ =
      (|L| ^ d)⁻¹ * ⟪f i, velocityL2Component Ω i v⟫_ℝ
  rw [velocityL2Component_dilation, inner_dilationL2]

end
end ElmanSilvesterWathen.Chapter08
