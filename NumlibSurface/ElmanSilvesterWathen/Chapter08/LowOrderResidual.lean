/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-!
# Navier–Stokes residuals on low-order polynomial cells

The local momentum residual in §8.4.2 of [elman2014finite] reduces to
force minus advection for rectangular (Q_1) or triangular (P_1)
velocities with cellwise constant pressure. The divergence is affine
on rectangular cells. The piecewise constant case in the text applies
to the triangular affine velocities.
-/

open EuclideanSpace MeasureTheory TopologicalSpace SobolevMultiIndex
open scoped Gradient

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter06

variable {T : Opens (FlowSpace 2)}
local notation "H₁" => SobolevEuclidean 2 1 2 T
local notation "H₂" => SobolevEuclidean 2 2 2 T
local notation "μ" => volume.restrict (T : Set (FlowSpace 2))

private theorem rectangularQ1_contDiff (a b c d : ℝ) : ContDiff ℝ 2 (rectangularQ1 a b c d) := by
  unfold rectangularQ1
  fun_prop

private theorem rectangularQ1_cellLaplacian {w : H₂} {a b c d : ℝ}
    (hw : fn w =ᵐ[μ] rectangularQ1 a b c d) : sobolevLaplacianL T w = 0 := by
  apply Lp.ext
  exact (Chapter01.poissonLaplacian_ae_eq (rectangularQ1_contDiff a b c d).contDiffOn hw).trans
    ((show Laplacian.laplacian (rectangularQ1 a b c d) =ᵐ[μ] 0 from
      Filter.Eventually.of_forall (laplacian_rectangularQ1 a b c d)).trans
      (Lp.coeFn_zero ℝ 2 μ).symm)

private theorem constant_cellPressureDerivative {p : H₁} {k : ℝ}
    (hp : fn p =ᵐ[μ] fun _ => k) (i : Fin 2) : weakDeriv p (MultiIndexLE.single i) = 0 := by
  apply Lp.ext
  filter_upwards [Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T contDiffOn_const hp i,
    Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hx, hz]
  simp

private theorem rectangularQ1_weakPartial_ae {u : H₁} {a b c d : ℝ}
    (hu : fn u =ᵐ[μ] rectangularQ1 a b c d) (i : Fin 2) :
    (weakDeriv u (MultiIndexLE.single i) : FlowSpace 2 → ℝ) =ᵐ[μ]
      fun x => (gradient (rectangularQ1 a b c d) x) i := by
  have hs := (rectangularQ1_contDiff a b c d).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  refine (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hs.contDiffOn hu i).mono ?_
  exact fun x hx => hx.trans (EuclideanSpace.gradient_apply _ _ _).symm

/-- The divergence of a physical axis-aligned bilinear velocity is affine.
With vanishing bilinear coefficients, including triangular affine velocities,
the divergence is constant. -/
theorem navierStokesRectangularQ1_divergence_ae (w : Fin 2 → H₂) (a b c d : Fin 2 → ℝ)
    (hw : ∀ i, fn (w i) =ᵐ[μ] rectangularQ1 (a i) (b i) (c i) (d i)) :
    (stokesDivergence T (stokesVelocityOfH2 T w) : FlowSpace 2 → ℝ) =ᵐ[μ]
      fun x => (b 0 + c 1) + d 1 * x 0 + d 0 * x 1 := by
  let u := stokesVelocityOfH2 T w
  have hr (i : Fin 2) : fn (u i) =ᵐ[μ] rectangularQ1 (a i) (b i) (c i) (d i) := hw i
  have hd (i : Fin 2) := rectangularQ1_weakPartial_ae (hr i) i
  change (stokesDivergence T u : _) =ᵐ[μ] _
  rw [stokesDivergence_apply, Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_add (weakDeriv (u 0) (MultiIndexLE.single 0))
    (weakDeriv (u 1) (MultiIndexLE.single 1)), hd 0, hd 1] with x h h₀ h₁
  rw [h, Pi.add_apply, h₀, h₁, gradient_rectangularQ1, gradient_rectangularQ1]
  change (b 0 + d 0 * x 1) + (c 1 + d 1 * x 0) = _
  ring

/-- On rectangular $Q_1$–$P_0$ and triangular $P_1$–$P_0$ cells the
momentum residual has only the forcing and advective terms. The continuity
residual is the actual affine divergence of the velocity. -/
theorem navierStokesResidualOnPolynomialCells (E : NavierStokesL4Embedding T) (ν : ℝ)
    (f : Fin 2 → StokesPressure T) (w : Fin 2 → H₂) (p : H₁) (a b c d : Fin 2 → ℝ) (k : ℝ)
    (hw : ∀ i, fn (w i) =ᵐ[μ] rectangularQ1 (a i) (b i) (c i) (d i))
    (hp : fn p =ᵐ[μ] fun _ => k) :
    navierStokesCellResiduals E ν f w p = navierStokesCellResiduals E 0 f w 0 ∧
      (((navierStokesCellResiduals E ν f w p).2 : StokesPressure T) : FlowSpace 2 → ℝ) =ᵐ[μ]
        fun x => (b 0 + c 1) + d 1 * x 0 + d 0 * x 1 := by
  refine ⟨?_, navierStokesRectangularQ1_divergence_ae w a b c d hw⟩
  apply Prod.ext
  · funext i
    have h0 : weakDeriv (0 : H₁) (MultiIndexLE.single i) = 0 := rfl
    simp only [navierStokesCellResiduals, rectangularQ1_cellLaplacian (hw i),
      constant_cellPressureDerivative hp i, h0, smul_zero, add_zero, sub_zero]
  · rfl

/-- In physical coordinates the simplified momentum residual is exactly
force minus advection of the polynomial velocity. -/
theorem navierStokesResidualOnPolynomialCells_momentum_ae
    (E : NavierStokesL4Embedding T) (ν : ℝ)
    (f : Fin 2 → StokesPressure T) (w : Fin 2 → H₂) (p : H₁) (a b c d : Fin 2 → ℝ) (k : ℝ)
    (hw : ∀ i, fn (w i) =ᵐ[μ] rectangularQ1 (a i) (b i) (c i) (d i))
    (hp : fn p =ᵐ[μ] fun _ => k) (i : Fin 2) :
    ((navierStokesCellResiduals E ν f w p).1 i : FlowSpace 2 → ℝ) =ᵐ[μ]
      fun x => f i x - ∑ j, rectangularQ1 (a j) (b j) (c j) (d j) x *
        (gradient (rectangularQ1 (a i) (b i) (c i) (d i)) x) j := by
  have hL : (sobolevLaplacianL T (w i) : FlowSpace 2 → ℝ) =ᵐ[μ] 0 := by
    rw [rectangularQ1_cellLaplacian (hw i)]
    exact Lp.coeFn_zero ℝ 2 μ
  have hP : (weakDeriv p (MultiIndexLE.single i) : FlowSpace 2 → ℝ) =ᵐ[μ] 0 := by
    rw [constant_cellPressureDerivative hp i]
    exact Lp.coeFn_zero ℝ 2 μ
  have hwi : fn (stokesVelocityOfH2 T w i) =ᵐ[μ] rectangularQ1 (a i) (b i) (c i) (d i) := hw i
  filter_upwards [navierStokesCellResiduals_momentum_ae E ν f w p i, hL, hP,
    ae_all_iff.2 hw, ae_all_iff.2 (rectangularQ1_weakPartial_ae hwi)] with x hr hl hg hv hd
  rw [hr, hl, hg]
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hv j, hd j]

end ElmanSilvesterWathen.Chapter08
