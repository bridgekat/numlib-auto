/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedRectangularOutletJumpSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevOutflowLinearization

/-! # Jump-stabilized Oseen and Newton matrices with outward wind -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

set_option maxHeartbeats 2900000 in
-- The full pressure space uses the same outlet trace and four-cell jump as the Stokes bound.
/-- **Equation (8.50)** and **Proposition 8.1** of [elman2014finite] for
the fitted $Q_1$–$P_0$ four-cell jump method on a rectangle with a fixed
outlet subinterval. The entire pressure space is controlled, including
constants. A solenoidal wind with outward trace may have arbitrary
size. The differentiated velocity in the Newton term satisfies the
viscosity-relative bound. The pressure Schur bounds are uniform on
aspect-bounded meshes resolving the outlet endpoints. -/
theorem stokesRectangularOutletSubintervalQ1P0_linearization_of_outflow
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) (E : NavierStokesL4Embedding R.cell) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ α > 0, ∃ γ > 0, ∀ {I J : Type*}
      [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh R.cell I} {S : PoissonRectangleSideRefinement M}
      (D : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry D), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) D j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T[R] Γ))
        (ψ : Basis p ℝ Q[M])
        (z w : StokesVelocity R.cell), stokesDivergence R.cell z = 0 →
        (∀ᵐ x ∂(B[R]).σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T[R] z x) →
        ∀ {ν δ κ : ℝ}, 0 ≤ δ → δ < ν → 0 ≤ κ →
        ‖navierStokesConvection R.cell E‖ * ‖w‖ ≤ α * δ →
        ‖navierStokesConvection R.cell E‖ * (‖z‖ + ‖w‖) ≤ α * κ →
        let K := stokesMatrixForms R.cell φ ψ (stokesRectangleQ1P0JumpMatrix D ψ)
        let Cz := vectorConvectionMatrix R.cell E φ z
        let Dw := newtonDerivativeMatrix R.cell E φ w
        let F := ν • K.velocity + (Cz + Dw)
        let L := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
        IsUnit (stabilizedNewtonMatrix ν K.velocity Cz Dw K.divergence K.stabilization) ∧
          ∀ q,
            (((ν - δ) / (ν + κ) ^ 2) * γ) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (L *ᵥ q) ∧
            q ⬝ᵥ (L *ᵥ q) ≤ ((2 + ρ ^ 8) / (ν - δ)) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  obtain ⟨ε, hε, β, hβ, hStokes⟩ :=
    stokesRectangularOutletSubintervalQ1P0_uniform_schurForm R k upper ha hab hb hρ
  let γ := β ^ 2 / 2
  have hγ : 0 < γ := div_pos (sq_pos_of_pos hβ) (by norm_num)
  refine ⟨ε, hε, α, hα, γ, hγ, ?_⟩
  intro I J _ _ _ _ M S D G hc refs hshape hfit hfine v p _ _ _ _ φ ψ z w hz hnormal
    ν δ κ hδ hδν hκ hnewton hwind
  have hphys (u : stokesRectangleQ1MixedTestSpace M T[R] Γ) :
      α * ‖(u : StokesVelocity R.cell)‖ ^ 2 ≤ stokesVelocityForm R.cell u u :=
    hcoer ⟨_, u.property.2⟩
  obtain ⟨hA, hQ, hC, _, hform, _⟩ := hStokes D G hc refs hshape hfit hfine φ ψ
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 R.cell :=
    (R.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
      ENNReal.ofNat_ne_top
  exact stabilizedLinearization_bounds_of_outflow T[R] E hd
    (measurableSet_stokesRectangleOutletSubinterval R k upper a b).compl
    φ ψ (fun _ hu => hu.2) (stokesRectangleQ1P0JumpMatrix D ψ) z w hz hnormal
    hα hγ hδ hδν hκ hphys hnewton hwind hA hQ hC (Cmax := 2 + ρ ^ 8) hform

end

end ElmanSilvesterWathen.Chapter08
