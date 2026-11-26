/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedRectangularOutletProjectionSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevOutflowLinearization

/-! # Pressure-projected Oseen and Newton matrices with outward wind -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

set_option maxHeartbeats 4000000 in
-- The full pressure space uses the same outlet trace and cellwise projection as the Stokes bound.
/-- **Equation (8.50)** and **Proposition 8.1** of [elman2014finite] for
the fitted $Q_1$–$Q_1$ projection method on a rectangle with a fixed
outlet subinterval. The entire pressure space is controlled, including
constants. A solenoidal wind with outward trace may have arbitrary
size. The differentiated velocity in the Newton term satisfies the
viscosity-relative bound. The pressure Schur bounds are uniform on
aspect-bounded meshes resolving the outlet endpoints. -/
theorem stokesRectangularOutletSubintervalQ1Q1_linearization_of_outflow
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) (E : NavierStokesL4Embedding R.cell) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ α > 0, ∃ γ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T[R] Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M))
        (z w : StokesVelocity R.cell), stokesDivergence R.cell z = 0 →
        (∀ᵐ x ∂(B[R]).σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T[R] z x) →
        ∀ {ν δ κ : ℝ}, 0 ≤ δ → δ < ν → 0 ≤ κ →
        ‖navierStokesConvection R.cell E‖ * ‖w‖ ≤ α * δ →
        ‖navierStokesConvection R.cell E‖ * (‖z‖ + ‖w‖) ≤ α * κ →
        let K := stokesFittedQ1Q1Matrices M φ ψ
        let Cz := vectorConvectionMatrix R.cell E φ z
        let Dw := newtonDerivativeMatrix R.cell E φ w
        let F := ν • K.velocity + (Cz + Dw)
        let L := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
        IsUnit (stabilizedNewtonMatrix ν K.velocity Cz Dw K.divergence K.stabilization) ∧
          ∀ q,
            (((ν - δ) / (ν + κ) ^ 2) * γ) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (L *ᵥ q) ∧
            q ⬝ᵥ (L *ᵥ q) ≤ (3 / (ν - δ)) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  obtain ⟨ε, hε, β, hβ, hStokes⟩ :=
    stokesRectangularOutletSubintervalQ1Q1_uniform_schurForm R k upper ha hab hb hρ
  let γ := β ^ 2 / 2
  have hγ : 0 < γ := div_pos (sq_pos_of_pos hβ) (by norm_num)
  refine ⟨ε, hε, α, hα, γ, hγ, ?_⟩
  intro I _ _ M S hshape hfit hfine v p _ _ _ _ φ ψ z w hz hnormal ν δ κ hδ hδν hκ hnewton hwind
  have hphys (u : stokesRectangleQ1MixedTestSpace M T[R] Γ) :
      α * ‖(u : StokesVelocity R.cell)‖ ^ 2 ≤ stokesVelocityForm R.cell u u :=
    hcoer ⟨_, u.property.2⟩
  obtain ⟨hA, hQ, hC, _, hform⟩ := hStokes M S hshape hfit hfine φ ψ
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 R.cell :=
    (R.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
      ENNReal.ofNat_ne_top
  exact stabilizedLinearization_bounds_of_outflow T[R] E hd
    (measurableSet_stokesRectangleOutletSubinterval R k upper a b).compl
    φ ψ (fun _ hu => hu.2) (stokesFittedQ1Q1ProjectionMatrix M ψ) z w hz hnormal
    hα hγ hδ hδν hκ hphys hnewton hwind hA hQ hC (Cmax := 3) hform

end

end ElmanSilvesterWathen.Chapter08
