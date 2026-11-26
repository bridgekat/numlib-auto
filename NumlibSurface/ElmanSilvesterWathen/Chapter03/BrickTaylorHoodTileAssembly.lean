/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTilePressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateFluctuation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementStability

/-! # Disjoint physical assembly of local brick Taylor–Hood tests -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I A : Type*} [Finite I] {M : PoissonBrickMesh Ω I}
local notation "K" e => (M.partition.cell e : Set V)
local notation "H" => SobolevEuclidean 3 1 2 Ω

/-- One scaled component of an actual homogeneous Q₂ plate hat. -/
def StokesBrickTaylorHoodPlatePatch.scaledTest (P : StokesBrickTaylorHoodPlatePatch M)
    (a i j : Fin 3) (s : ℝ) : StokesVelocity Ω :=
  s • PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val

/-- Every weak partial of a scaled plate test vanishes on all other fine cells. -/
theorem StokesBrickTaylorHoodPlatePatch.scaledTest_weakDeriv_off
    (P : StokesBrickTaylorHoodPlatePatch M) (a i j : Fin 3) (s : ℝ)
    (e : I) (he : e ∉ range P.cell) (k l : Fin 3) :
    (weakDeriv (P.scaledTest a i j s k) (MultiIndexLE.single l) : V → ℝ) =ᵐ[
      volume.restrict (K e)] 0 := by
  let D : H →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set V)) :=
    weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)
  let w := (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
  change (D (s • (PiLp.single 2 a w : StokesVelocity Ω) k) : V → ℝ) =ᵐ[_] 0
  rw [map_smul]
  by_cases h : k = a
  · subst k
    rw [PiLp.single_eq_same]
    have hμ := Measure.restrict_mono (M.partition.cell_le e) (μ := (volume : Measure V)) le_rfl
    filter_upwards [(Lp.coeFn_smul s (D w)).filter_mono (ae_mono hμ),
      stokesBrickTaylorHoodPlateHat_weakDeriv_off P i j l e he] with x hx hzero
    change D w x = _ at hzero
    rw [hx, Pi.smul_apply, hzero, Pi.zero_apply, smul_zero]
  · rw [PiLp.single_eq_of_ne 2 h, map_zero, smul_zero]
    exact ae_mono (Measure.restrict_mono (M.partition.cell_le e) le_rfl) (Lp.coeFn_zero _ _ _)

private def finePartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

variable (T : StokesBrickTaylorHoodTilePartition (A := A) M)

set_option maxHeartbeats 1600000 in
-- A fine cell can carry nonzero gradients of at most one member of the family.
private theorem crossEnergy_eq_zero (v : A → StokesVelocity Ω)
    (hv : ∀ b e, e ∉ range (T.plate b).cell → ∀ k l : Fin 3,
      (weakDeriv (v b k) (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict (K e)] 0)
    {a b : A} (hab : a ≠ b) : stokesVelocityForm Ω (v a) (v b) = 0 := by
  let _ := Fintype.ofFinite I
  rw [stokesVelocityForm_apply]
  simp_rw [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul,
    (finePartition (M := M)).integral_mul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun e _ => ?_
  obtain ⟨⟨c, j⟩, rfl⟩ := T.cell_bijective.surjective e
  by_cases hc : c = a
  · subst c
    have h := hv b _ (T.cell_notMem_range_of_ne hab j) k l
    exact integral_eq_zero_of_ae (h.mono fun x hx => by simp only [hx, Pi.zero_apply, mul_zero])
  · have h := hv a _ (T.cell_notMem_range_of_ne hc j) k l
    exact integral_eq_zero_of_ae (h.mono fun x hx => by simp only [hx, Pi.zero_apply, zero_mul])

variable [Fintype A]

/-- The squared gradient norm of a sum of tile-supported velocities is
exactly the sum of their squared gradient norms. -/
theorem StokesBrickTaylorHoodTilePartition.gradientNorm_sum_sq (v : A → StokesVelocity Ω)
    (hv : ∀ b e, e ∉ range (T.plate b).cell → ∀ k l : Fin 3,
      (weakDeriv (v b k) (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict (K e)] 0) :
    stokesVelocityGradientNorm (∑ a, v a) ^ 2 =
      ∑ a, stokesVelocityGradientNorm (v a) ^ 2 := by
  classical
  simp_rw [← stokesVelocityForm_self_eq_gradientNorm_sq]
  rw [map_sum]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · intro b _ hba
    exact crossEnergy_eq_zero T v hv hba
  · simp

omit [Fintype A] in
/-- Every physical scaled plate test has zero total divergence on
every tile, including its own tile. -/
theorem StokesBrickTaylorHoodTilePartition.integral_divergence_scaledTest
    (b : A) (k i j : Fin 3) (s : ℝ) (a : A) :
    (∫ x in (T.tile a : Set V), stokesDivergence Ω ((T.plate b).scaledTest k i j s) x) = 0 := by
  by_cases h : a = b
  · subst a
    exact stokesBrickTaylorHoodPlateHat_integral_divergence_eq_zero (T.plate b) k i j s
  · let v := (T.plate b).scaledTest k i j s
    let f : V → ℝ := stokesDivergence Ω v
    change ∫ x in (T.tile a : Set V), f x = 0
    apply integral_eq_zero_of_ae
    change ∀ᵐ x ∂volume.restrict (T.tile a : Set V), f x = 0
    change ∀ᵐ x ∂volume.restrict ((T.plate a).domain : Set V), f x = 0
    rw [(T.plate a).volume_restrict_eq_sum, ← Measure.sum_fintype]
    refine Measure.ae_sum_iff.2 (fun c => ?_)
    have hz (l : Fin 3) :
        ∀ᵐ x ∂volume.restrict (K ((T.plate a).cell c)),
          weakDeriv (v l) (MultiIndexLE.single l) x = 0 :=
      ((T.plate b).scaledTest_weakDeriv_off k i j s _ (T.cell_notMem_range_of_ne h c) l l).mono
        (fun _ hx => hx)
    let L (l : Fin 3) := weakDeriv (v l) (MultiIndexLE.single l)
    have hdiv : stokesDivergence Ω v = ∑ l, L l := stokesDivergence_apply Ω v
    have hμ := Measure.restrict_mono (M.partition.cell_le ((T.plate a).cell c))
      (μ := (volume : Measure V)) le_rfl
    filter_upwards [ae_all_iff.2 hz,
      (Lp.coeFn_finsetSum Finset.univ L).filter_mono (ae_mono hμ)] with x hx hsum
    change stokesDivergence Ω v x = 0
    rw [hdiv, hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun l _ => hx l

set_option maxHeartbeats 2900000 in
-- The local physical norm, global pressure projection, and gradient energy are assembled separately.
/-- **Equations (3.123)–(3.125)** of [elman2014finite]. The sum of the
actual local tests controls the orthogonal pressure fluctuation on a
disjoint fitted brick tiling. Each tile may have its own length scale. -/
theorem stokesBrickTaylorHood_uniformTileFluctuation {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ > 0, ∀ {D : Opens V} {J B : Type*} [Finite J] [Fintype B]
      {N : PoissonBrickMesh D J} (S : StokesBrickTaylorHoodTilePartition (A := B) N)
      (h : B → ℝ), (∀ b, 0 < h b) →
      (∀ b c k, h b ≤ (S.plate b).cellWidths c k ∧ (S.plate b).cellWidths c k ≤ ρ * h b) →
      ∀ q : (N.nodalAssembly poissonQ1BrickFamily).nodes → ℝ,
        ∃ v : stokesBrickTaylorHoodVelocity N,
          let p := stokesBrickTaylorHoodPressure N q
          let r := p - S.coarseSpace.starProjection p
          stokesVelocityGradientNorm v.val ≤ ‖r‖ ∧
          γ * ‖r‖ ^ 2 ≤ stokesPressureForm D p v.val ∧
          ∀ c : B → ℝ, stokesPressureForm D (S.coarseExpansion c) v.val = 0 := by
  obtain ⟨γ, hγ, hloc⟩ := stokesBrickTaylorHood_uniformPlateFluctuation hρ
  refine ⟨γ, hγ, ?_⟩
  intro D J B _ _ N S h hh hshape q
  let p := stokesBrickTaylorHoodPressure N q
  let r := p - S.coarseSpace.starProjection p
  have hw (b : B) := hloc (S.plate b) (hh b) (hshape b) q
  choose k i j t hv hg hp hc using hw
  let w (b : B) := (S.plate b).scaledTest (k b) (i b) (j b) (t b)
  let z : stokesBrickTaylorHoodVelocity N := ⟨∑ b, w b, Submodule.sum_mem _ fun b _ => hv b⟩
  have he : ‖r‖ ^ 2 = ∑ b, ‖(S.plate b).fluctuation q‖ ^ 2 := S.fluctuation_norm_sq q
  refine ⟨z, ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    change stokesVelocityGradientNorm (∑ b, w b) ^ 2 ≤ ‖r‖ ^ 2
    rw [S.gradientNorm_sum_sq w (fun b e he a l =>
      (S.plate b).scaledTest_weakDeriv_off _ _ _ _ e he a l), he]
    exact Finset.sum_le_sum fun b _ =>
      (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hg b)
  · change γ * ‖r‖ ^ 2 ≤ stokesPressureForm D p (∑ b, w b)
    rw [he, Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum fun b _ => (hp b).trans_eq ?_
    exact (stokesBrickTaylorHoodPlateHat_smul_pressureForm_eq_fluctuation
      (S.plate b) q (k b) (i b) (j b) (t b)).symm
  · intro c
    change stokesPressureForm D (S.coarseExpansion c) (∑ b, w b) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [S.pressureForm_coarseExpansion]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [S.integral_divergence_scaledTest b (k b) (i b) (j b) (t b) a, mul_zero]

end
end ElmanSilvesterWathen.Chapter03
