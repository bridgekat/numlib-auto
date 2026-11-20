/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PoissonEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LowOrderResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesRectangleStressResidual

/-! # Local Stokes bubble and affine pressure corrections -/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

/-- The physical total-degree one pressure polynomials on a planar cell. -/
def stokesCellAffinePressureSpace (T : Opens V) : Submodule ℝ (StokesPressure T) where
  carrier := {p | ∃ a b c : ℝ, (p : V → ℝ) =ᵐ[μ[T]] fun x => a + b * x 0 + c * x 1}
  zero_mem' := ⟨0, 0, 0, (Lp.coeFn_zero ℝ 2 μ[T]).trans (Filter.Eventually.of_forall fun x => by simp)⟩
  add_mem' := by
    rintro u v ⟨a,b,c,hu⟩ ⟨d,e,f,hv⟩
    refine ⟨a+d, b+e, c+f, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx hy hz
    rw [hx, Pi.add_apply, hy, hz]
    ring
  smul_mem' := by
    rintro r u ⟨a,b,c,h⟩
    refine ⟨r*a, r*b, r*c, ?_⟩
    filter_upwards [Lp.coeFn_smul r u, h] with x hx hy
    rw [hx, Pi.smul_apply, smul_eq_mul, hy]
    ring

/-- The divergence residual lies in physical (P_1(T)) for bilinear
velocities. The pressure correction in (3.145) is therefore exact. -/
theorem stokesCellDivergence_mem_affinePressureSpace {T : Opens V}
    (u : Fin 2 → H₂[T]) (a b c d : Fin 2 → ℝ)
    (hu : ∀ i, fn (u i) =ᵐ[μ[T]] Chapter06.rectangularQ1 (a i) (b i) (c i) (d i)) :
    stokesDivergence T (stokesVelocityOfH2 T u) ∈ stokesCellAffinePressureSpace T :=
  ⟨b 0 + c 1, d 1, d 0, Chapter08.navierStokesRectangularQ1_divergence_ae u a b c d hu⟩

/-- The local pressure row has the divergence residual as its unique
solution when that residual belongs to the local pressure space. -/
theorem stokesLocalPressureCorrection_eq {T : Opens V} {Q : Submodule ℝ (StokesPressure T)}
    {r : StokesPressure T} (hr : r ∈ Q) (p : Q) :
    (∀ q : Q, ⟪(p : StokesPressure T), (q : StokesPressure T)⟫_ℝ = ⟪r, (q : StokesPressure T)⟫_ℝ) ↔
      (p : StokesPressure T) = r := by
  constructor
  · intro h
    let q : Q := ⟨(p : StokesPressure T) - r, Q.sub_mem p.property hr⟩
    have he : ⟪(p : StokesPressure T) - r, (p : StokesPressure T) - r⟫_ℝ = 0 := by
      rw [inner_sub_left]
      exact sub_eq_zero.mpr (h q)
    rw [real_inner_self_eq_norm_sq] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  · intro h q
    rw [h]

variable (T : PoissonRectangle) (active : Finset (Fin 4))
  {B : BoundaryData T.cell} (tr : B.TraceFamily)

local notation "Q" => poissonRectangleBubbleSpace T active
private abbrev LocalStressSpace := ∀ a : Fin 4, Fin 2 → Lp ℝ 2 (B.σ.restrict (T.edge a))

/-- The velocity correction for (3.144) is the pair of scalar Poisson
corrections on the physical midpoint and center bubble space. Its input
is the outward traction residual with the sign used under subtraction. -/
def stokesLocalVelocityCorrection (jump : LocalStressSpace T (B := B)) : Fin 2 → Q :=
  (Chapter08.existsUnique_localNavierStokesPoissonCorrection T active tr T.edge 0 jump
    (show 0 < (1 : ℝ) by norm_num)).exists.choose

/-- Each local velocity correction solves exactly the stress-loaded
bubble problem (3.144) with physical Sobolev traces. -/
theorem stokesLocalVelocityCorrection_apply (jump : LocalStressSpace T (B := B)) (i : Fin 2) (v : Q) :
    Elliptic.dirichletForm T.cell
      (stokesLocalVelocityCorrection T active tr jump i : H₁[T.cell]) (v : H₁[T.cell]) =
      -(∑ a : Fin 4, ∫ x, jump a i x * poissonBoundaryTrace tr (T.edge a) (v : H₁[T.cell]) x
        ∂B.σ.restrict (T.edge a)) := by
  have h := (Chapter08.existsUnique_localNavierStokesPoissonCorrection T active tr T.edge 0 jump
    (show 0 < (1 : ℝ) by norm_num)).exists.choose_spec i v
  change 1 * Elliptic.dirichletForm T.cell (stokesLocalVelocityCorrection T active tr jump i : H₁[T.cell]) v =
    Chapter08.navierStokesLocalPoissonLoad tr T.edge 0 jump i v at h
  rw [one_mul, Chapter08.navierStokesLocalPoissonLoad_apply] at h
  have hzero : (∫ x, (0 : StokesPressure T.cell) x * fn (v : H₁[T.cell]) x ∂μ[T.cell]) = 0 := by
    refine (integral_congr_ae ((Lp.coeFn_zero ℝ 2 μ[T.cell]).mono fun x hx => ?_)).trans (integral_zero _ _)
    rw [hx, Pi.zero_apply, zero_mul]
  change _ = (∫ x, (0 : StokesPressure T.cell) x * fn (v : H₁[T.cell]) x ∂μ[T.cell]) - _ at h
  rwa [hzero, zero_sub] at h

/-- Formula (3.146) combines the bubble correction gradient energy and
the energy of the exact local divergence correction. -/
def stokesLocalEstimator (jump : LocalStressSpace T (B := B)) (u : Fin 2 → H₂[T.cell]) : ℝ :=
  Chapter08.navierStokesPoissonIndicator T.cell
    (fun i => stokesLocalVelocityCorrection T active tr jump i)
    (stokesDivergence T.cell (stokesVelocityOfH2 T.cell u))

/-- The squared indicator is the sum of the two velocity gradient
energies and the cell divergence energy. -/
theorem stokesLocalEstimator_sq (jump : LocalStressSpace T (B := B)) (u : Fin 2 → H₂[T.cell]) :
    stokesLocalEstimator T active tr jump u ^ 2 =
      (∑ i, gradNorm (stokesLocalVelocityCorrection T active tr jump i : H₁[T.cell]) ^ 2) +
        ‖stokesDivergence T.cell (stokesVelocityOfH2 T.cell u)‖ ^ 2 := by
  unfold stokesLocalEstimator Chapter08.navierStokesPoissonIndicator
  exact Real.sq_sqrt (by positivity)

end
end ElmanSilvesterWathen.Chapter03
