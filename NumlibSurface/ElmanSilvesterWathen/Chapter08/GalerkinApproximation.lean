/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MixedStability

/-!
# Elman, Silvester and Wathen, Chapter 8: Navier–Stokes Galerkin approximation at fixed viscosity

Discrete pressure inf–sup and conforming density give a bounded continuous Stokes inverse and stable
discrete Stokes restrictions. The compact convective derivative then gives local uniqueness,
eventual discrete nonsingularity, and quasi-optimal approximation. This material accompanies Chapter
8 of [elman2014finite].
-/

open Filter TopologicalSpace MeasureTheory Module
open scoped Topology ContDiff NNReal ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d))
local notation "U" => (StokesVelocity Ω)
local notation "P" => (StokesPressure Ω)
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => (T →L[ℝ] ℝ)

section FixedReynolds

variable (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
variable [CompleteSpace X] [CompleteSpace Q]

private theorem isInvertible_of_injective_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {A : F →L[ℝ] Dual[F]}
    (h : Function.Injective A) : A.IsInvertible := by
  let e : Module.Dual ℝ F ≃ₗ[ℝ] Dual[F] := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ Dual[F] := e.finiteDimensional
  have hd : Module.finrank ℝ F = Module.finrank ℝ Dual[F] :=
    Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hd).mp h
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 4000000 in
-- Transport the discrete Jacobian through the isometry onto the conforming range.
omit [CompleteSpace X] [CompleteSpace Q] in
/-- Injectivity of the Newton form restricted to the conforming mixed range
implies invertibility of the discrete Newton operator. -/
theorem conformingJacobian_isInvertible
    {Xh : Submodule ℝ (StokesVelocity Ω)} {Qh : Submodule ℝ (StokesPressure Ω)}
    [FiniteDimensional ℝ Xh] [FiniteDimensional ℝ Qh]
    (hu : Xh ≤ X) (hp : Qh ≤ Q) (ν : ℝ) (u : U)
    (h :
      let V := LinearMap.range (stokesConformingPair Ω hu hp).toLinearMap
      ∀ δ : V, (∀ w : V, scaledNavierStokesMixedJacobian Ω E X Q ν u δ w = 0) → δ = 0) :
    (scaledNavierStokesMixedJacobian Ω E Xh Qh ν u).IsInvertible := by
  let : FiniteDimensional ℝ (Pair Xh Qh) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ Xh Qh).symm.toLinearEquiv.finiteDimensional
  let e := (stokesConformingPair Ω hu hp).equivRange
  apply isInvertible_of_injective_dual
  apply (injective_iff_map_eq_zero _).mpr
  intro δ hδ
  have hz : e δ = 0 := h (e δ) fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    exact DFunLike.congr_fun hδ v
  exact e.injective (hz.trans e.map_zero.symm)

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 12500000 in
-- Elaborate the continuous, discrete, and subspace Sobolev duals in the Galerkin argument.
/-- The fixed-Reynolds-number part of Theorem 8.2 of [elman2014finite], in
the mixed sum norm with pressure divided by viscosity. Under conforming
density and uniformly stable Stokes tests, the discrete Navier–Stokes
solutions are locally unique and nonsingular at sufficiently fine levels. -/
theorem navierStokesGalerkin_fixedReynolds
    {σ : Measure (FlowSpace d)} {traceD : U →L[ℝ] StokesBoundaryValues σ}
    {g : StokesBoundaryValues σ} (hX : X ≤ homogeneousVelocitySpace Ω traceD)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν) (lift : U) (x₀ : Pair X Q)
    (hexact : IsWeakNavierStokesForLoad Ω E traceD g ν ℓ
      (lift + (x₀.fst : U)) (ν • (x₀.snd : P)))
    (hE : IsCompactOperator E.toL4)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (lift + x₀.fst)).IsInvertible)
    (Xh : ℕ → Submodule ℝ U) (Qh : ℕ → Submodule ℝ P)
    [∀ n, FiniteDimensional ℝ (Xh n)] [∀ n, FiniteDimensional ℝ (Qh n)]
    (hu : ∀ n, Xh n ≤ X) (hp : ∀ n, Qh n ≤ Q)
    (hdu : ∀ x : X, Tendsto (fun n => Metric.infDist x (Set.range (Submodule.inclusion (hu n))))
      atTop (𝓝 0))
    (hdp : ∀ p : Q, Tendsto (fun n => Metric.infDist p (Set.range (Submodule.inclusion (hp n))))
      atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hinf : ∀ n, ∀ p : Qh n, β * ‖p‖ ≤ ‖(stokesPressureForm Ω p).comp (Xh n).subtypeL‖) :
    ∃ C > 0, ∃ ρ > 0, ∀ᶠ n in atTop, ∃ z : Pair (Xh n) (Qh n),
      let i := stokesConformingPair Ω (hu n) (hp n)
      IsDiscreteNavierStokes Ω E ℓ ν lift z.fst (ν • z.snd) ∧
      ‖i z - x₀‖ ≤ C * (Metric.infDist x₀.fst (Set.range (Submodule.inclusion (hu n))) +
        Metric.infDist x₀.snd (Set.range (Submodule.inclusion (hp n)))) ∧
      ‖i z - x₀‖ ≤ ρ ∧
      (∀ y : Pair (Xh n) (Qh n), ‖i y - x₀‖ ≤ ρ →
        IsDiscreteNavierStokes Ω E ℓ ν lift y.fst (ν • y.snd) → y = z) ∧
      (scaledNavierStokesMixedJacobian Ω E (Xh n) (Qh n) ν (lift + z.fst)).IsInvertible := by
  let A := stokesDiscreteMixedForm Ω X Q
  let D := scaledMixedLiftForm Ω E X Q ν lift
  let N := scaledMixedConvection Ω E X Q ν
  let f := scaledMixedLoad Ω E X Q ν lift ℓ
  let i (n : ℕ) := stokesConformingPair Ω (hu n) (hp n)
  let V (n : ℕ) := LinearMap.range (i n).toLinearMap
  let e (n : ℕ) := (i n).equivRange
  let : ∀ n, FiniteDimensional ℝ (Pair (Xh n) (Qh n)) := fun n =>
    (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).symm.toLinearEquiv.finiteDimensional
  let : ∀ n, FiniteDimensional ℝ (V n) := fun n => (e n).toLinearEquiv.finiteDimensional
  have hV (x : Pair X Q) :
      Tendsto (fun n => Metric.infDist x (V n : Set (Pair X Q))) atTop (𝓝 0) := by
    simpa only [V, i, stokesConformingPair_infDist, add_zero] using (hdu x.fst).add (hdp x.snd)
  let M := ‖stokesVelocityForm Ω‖
  let γ := stokesBStabilityConstant α β M
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  have hB (n : ℕ) : stokesBStability Ω (Xh n) (Qh n) γ :=
    lemma_3_2 Ω (Xh n) (Qh n) hα hβ (norm_nonneg _)
      (stokesVelocityForm Ω).le_opNorm₂
      (fun v => hcoer (Submodule.inclusion (hu n) v)) (hinf n)
  have hVstab (n : ℕ) (z : V n) : γ * ‖z‖ ≤
      ‖(A.bilinearComp (V n).subtypeL (V n).subtypeL) z‖ :=
    stokesConformingPair_stokesBStability Ω (hu n) (hp n) (hB n) z
  have hStokes : A.IsInvertible :=
    stokesMixedForm_isInvertible_of_BStability Ω X Q hγ
      (NonlinearGalerkin.le_norm_of_bStable_dense_approximation A V hV hVstab)
  obtain ⟨S, hS⟩ := hStokes
  have hSA (x y : Pair X Q) : S x y = A x y :=
    DFunLike.congr_fun (DFunLike.congr_fun hS x) y
  have hroot : S x₀ + (D x₀ + N x₀ x₀) = f := by
    ext w
    change S x₀ w + (D x₀ w + N x₀ x₀ w) = f w
    rw [hSA]
    apply (scaledNavierStokesMixed_iff Ω E X Q ν hν.ne' lift ℓ x₀).mpr _ w
    apply IsDiscreteNavierStokes.of_weak Ω E hX
    simpa only [Submodule.coe_smul] using hexact
  have hD : scaledMixedLiftForm Ω E X Q ν (lift + x₀.fst) = D + (N x₀ + N.flip x₀) :=
    scaledMixedLiftForm_add Ω E X Q ν lift x₀
  have hK : IsCompactOperator (D + (N x₀ + N.flip x₀)) := by
    rw [← hD]
    exact scaledMixedLiftForm_compact Ω E X Q ν _ hE
  have hJ : ((S : Pair X Q →L[ℝ] Dual[Pair X Q]) + (D + (N x₀ + N.flip x₀))).IsInvertible := by
    have heq : ((S : Pair X Q →L[ℝ] Dual[Pair X Q]) + (D + (N x₀ + N.flip x₀))) =
        scaledNavierStokesMixedJacobian Ω E X Q ν (lift + x₀.fst) :=
      congrArg₂ (· + ·) hS hD.symm
    exact heq.symm ▸ hNewton
  have hSstab (n : ℕ) (z : V n) : γ * ‖z‖ ≤
      ‖((S : Pair X Q →L[ℝ] Dual[Pair X Q]).bilinearComp (V n).subtypeL (V n).subtypeL) z‖ := by
    exact hS.symm ▸ hVstab n z
  obtain ⟨C, hC, ρ, hρ, hsolve⟩ :=
    NonlinearGalerkin.existsUnique_bStable_quadraticGalerkin_withLinearPart
      S N D hroot hK hJ V hV hγ hSstab
  refine ⟨C, hC, ρ, hρ, ?_⟩
  filter_upwards [hsolve] with n hn
  obtain ⟨x, hx, herr, hball, hunique, hkernel⟩ := hn
  obtain ⟨z, rfl⟩ := (e n).surjective x
  have hiff (y : Pair (Xh n) (Qh n)) :
      (∀ w : V n, S (e n y) w +
        (D (e n y) w + N (e n y) (e n y) w) = f w) ↔
      IsDiscreteNavierStokes Ω E ℓ ν lift y.fst (ν • y.snd) := by
    have htest (w : Pair (Xh n) (Qh n)) :
        S (e n y) (e n w) + (D (e n y) (e n w) + N (e n y) (e n y) (e n w)) =
          stokesDiscreteMixedForm Ω (Xh n) (Qh n) y w +
            (scaledMixedLiftForm Ω E (Xh n) (Qh n) ν lift y w +
              scaledMixedConvection Ω E (Xh n) (Qh n) ν y y w) :=
      congrArg (· + (D (e n y) (e n w) + N (e n y) (e n y) (e n w))) (hSA (e n y) (e n w))
    have heq := scaledNavierStokesMixed_iff Ω E (Xh n) (Qh n) ν hν.ne' lift ℓ y
    constructor
    · intro h
      exact heq.mp fun w => (htest w).symm.trans (h (e n w))
    · intro h w
      obtain ⟨w, rfl⟩ := (e n).surjective w
      exact (htest w).trans (heq.mpr h w)
  refine ⟨z, (hiff z).mp hx, ?_, hball, ?_, ?_⟩
  · have he : ((e n z : V n) : Pair X Q) = i n z := rfl
    have h : ‖i n z - x₀‖ ≤ C * Metric.infDist x₀ (V n : Set (Pair X Q)) := he ▸ herr
    simpa only [V, i, stokesConformingPair_infDist] using h
  · intro y hy hye
    exact (e n).injective (hunique (e n y) hy ((hiff y).mpr hye))
  · let u := lift + (z.fst : U)
    let y : Pair X Q := e n z
    have hD' : scaledMixedLiftForm Ω E X Q ν u = D + (N y + N.flip y) :=
      scaledMixedLiftForm_add Ω E X Q ν lift y
    have hJz : ((S : Pair X Q →L[ℝ] Dual[Pair X Q]) + (D + (N y + N.flip y))) =
        scaledNavierStokesMixedJacobian Ω E X Q ν u :=
      congrArg₂ (· + ·) hS hD'.symm
    exact conformingJacobian_isInvertible Ω E (hu n) (hp n) ν u
      (fun δ hδ => hkernel δ fun w =>
        (DFunLike.congr_fun (DFunLike.congr_fun hJz (δ : Pair X Q)) (w : Pair X Q)).trans (hδ w))

end FixedReynolds

end ElmanSilvesterWathen.Chapter08
