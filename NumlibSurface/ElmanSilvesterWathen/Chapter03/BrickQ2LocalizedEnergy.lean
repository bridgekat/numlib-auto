/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFace

/-! # Localized energy estimates for assembled physical brick velocities -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I E : Type*} [Finite I] (M : PoissonBrickMesh Ω I)
local notation "K" i => (M.partition.cell i : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily
local notation "w[" z "]" => (Subtype.val (stokesBrickTaylorHoodScalarHat M z))

private def elements : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

/-- The assembled free Q₂ hat has the physical partial of its polynomial on an incident brick. -/
theorem stokesBrickScalarHat_partial_on (z : (E₂).freeNodes) {i : I}
    (C : StokesBrickCartesianCell M i) (b : Fin 3 → Fin 3)
    (hb : (E₂).node i b = (z : V)) (k : Fin 3) :
    (weakDeriv w[z] (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape b ∘
        stokesBrickUnitCoordinates C.lower C.width) x (single k 1) := by
  apply (elements M).weakDeriv_eq_fderiv i w[z]
    (stokesBrickScaledQ2Shape_contDiff _ _ _).contDiffOn _ k
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M z i).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  exact C.hat_eqOn_closure_of_node z b hb (subset_closure hx)

private theorem scalarPartial_integral_sq_le (z : (E₂).freeNodes) {i : I}
    (C : StokesBrickCartesianCell M i) (b : Fin 3 → Fin 3) (hb : (E₂).node i b = (z : V))
    {h : ℝ} (hh : 0 < h) (hw : ∀ k, h ≤ C.width k) (k : Fin 3) :
    (∫ x in K i, (weakDeriv w[z] (MultiIndexLE.single k)) x ^ 2) ≤
      volume.real (K i) * (4 / h) ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (K i)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.partition.cell_le i)).measure_lt_top.ne)
  let D := weakDeriv w[z] (MultiIndexLE.single k)
  have hg : Integrable (fun x => D x ^ 2) (volume.restrict (K i)) :=
    (Lp.memLp D).integrable_sq.mono_measure (Measure.restrict_mono (M.partition.cell_le i) le_rfl)
  have hbound : ∀ᵐ x ∂volume.restrict (K i), D x ^ 2 ≤ (4 / h) ^ 2 := by
    filter_upwards [stokesBrickScalarHat_partial_on M z C b hb k,
      ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx he
    change D x = _ at hx
    rw [hx, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
      (stokesBrickScaledQ2Shape_partial_abs_le _ _ hh hw b x (C.unitCoord_mem he) k)
  calc
    _ ≤ ∫ _ : V in K i, (4 / h) ^ 2 := integral_mono_ae hg (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

set_option maxHeartbeats 1700000 in
-- Sum the physical partial estimates only over incident bricks.
/-- The squared gradient energy of an actual free scalar Q₂ hat is bounded
by the incident volume times forty-eight divided by the squared minimal width. -/
theorem stokesBrickScalarHat_grad_sq_le (z : (E₂).freeNodes) (S : Finset I)
    (C : ∀ i, StokesBrickCartesianCell M i) {h : ℝ} (hh : 0 < h)
    (hw : ∀ i ∈ S, ∀ k, h ≤ (C i).width k)
    (hon : ∀ i ∈ S, ∃ b, (E₂).node i b = (z : V))
    (hoff : ∀ i ∉ S, ∀ k,
      (weakDeriv w[z] (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K i)] 0) :
    gradNorm w[z] ^ 2 ≤ 48 * (∑ i ∈ S, volume.real (K i)) / h ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  have hpartial (k : Fin 3) : ‖weakDeriv w[z] (MultiIndexLE.single k)‖ ^ 2 ≤
      (∑ i ∈ S, volume.real (K i)) * (4 / h) ^ 2 := by
    let D := weakDeriv w[z] (MultiIndexLE.single k)
    let f (x : V) := D x ^ 2
    have hsum : (∫ x, f x ∂mΩ) = ∑ i : I, ∫ x in K i, f x := by
      rw [M.partition.volume_restrict_eq_sum]
      exact integral_finsetSum_measure fun i _ => (Lp.memLp D).integrable_sq.mono_measure
        (Measure.restrict_mono (M.partition.cell_le i) le_rfl)
    rw [L2.norm_sq_eq_integral_sq]
    change (∫ x, f x ∂mΩ) ≤ _
    rw [hsum, ← Finset.sum_subset (Finset.subset_univ S), Finset.sum_mul]
    · exact Finset.sum_le_sum fun i hi => by
        obtain ⟨b, hb⟩ := hon i hi
        exact scalarPartial_integral_sq_le M z (C i) b hb hh (hw i hi) k
    · intro i _ hi
      apply integral_eq_zero_of_ae
      filter_upwards [hoff i hi k] with x hx
      change D x ^ 2 = 0
      rw [hx, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [gradNorm, PiLp.norm_sq_eq_of_L2]
  simp only [grad_apply]
  have hs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hpartial k
  norm_num [Finset.sum_const] at hs
  exact hs.trans_eq (by ring)

/-- A selected component weak partial as a continuous linear map. -/
def stokesBrickVelocityPartial (k l : Fin 3) : StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)).comp
    (PiLp.proj 2 (fun _ : Fin 3 => SobolevEuclidean 3 1 2 Ω) k)

/-- The physical weak derivative carried by the component map. -/
theorem stokesBrickVelocityPartial_apply (u : StokesVelocity Ω) (k l : Fin 3) :
    stokesBrickVelocityPartial k l u = weakDeriv (u k) (MultiIndexLE.single l) := rfl

/-- Velocity gradient energy is the square sum of the component weak partials. -/
theorem stokesBrickVelocityGradient_sq_eq_sum (u : StokesVelocity Ω) :
    stokesVelocityGradientNorm u ^ 2 =
      ∑ k : Fin 3, ∑ l : Fin 3, ‖stokesBrickVelocityPartial k l u‖ ^ 2 := by
  unfold stokesVelocityGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [gradNorm, PiLp.norm_sq_eq_of_L2, grad_apply, stokesBrickVelocityPartial_apply]

/-- The energy of a scalar hat in a single velocity component with an arbitrary coefficient. -/
theorem stokesBrickScalarComponent_gradient_sq (u : SobolevEuclidean 3 1 2 Ω) (s : ℝ) (a : Fin 3) :
    stokesVelocityGradientNorm (s • PiLp.single 2 a u) ^ 2 = s ^ 2 * gradNorm u ^ 2 := by
  unfold stokesVelocityGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_eq_single a]
  · change gradNorm (s • (PiLp.single 2 a u : StokesVelocity Ω) a) ^ 2 = _
    rw [PiLp.single_eq_same, gradNorm_smul, mul_pow, sq_abs]
  · intro b _ hb
    change gradNorm (s • (PiLp.single 2 a u : StokesVelocity Ω) b) ^ 2 = 0
    have hz : gradNorm (0 : SobolevEuclidean 3 1 2 Ω) = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using gradNorm_smul 0 u
    rw [PiLp.single_eq_of_ne 2 hb, smul_zero, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · simp

omit [Finite I] in
/-- A supported scalar component has zero velocity partials wherever the
scalar weak partials vanish, including after multiplying by a coefficient. -/
theorem stokesBrickScalarComponent_partial_off (u : SobolevEuclidean 3 1 2 Ω) (s : ℝ)
    (a : Fin 3) (i : I) (l : Fin 3)
    (hl : (weakDeriv u (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict (K i)] 0)
    (k : Fin 3) : (stokesBrickVelocityPartial k l (s • PiLp.single 2 a u) : V → ℝ) =ᵐ[
      volume.restrict (K i)] 0 := by
  rw [map_smul, stokesBrickVelocityPartial_apply]
  have hm := Measure.restrict_mono (M.partition.cell_le i) (μ := (volume : Measure V)) le_rfl
  by_cases hk : k = a
  · subst k
    rw [PiLp.single_eq_same]
    filter_upwards [ae_mono hm (Lp.coeFn_smul s (weakDeriv u (MultiIndexLE.single l))), hl]
      with x hx hz
    rw [hx, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]
  · rw [PiLp.single_eq_of_ne 2 hk]
    let D := weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)
    change ((s • D 0 : StokesPressure Ω) : V → ℝ) =ᵐ[volume.restrict (K i)] 0
    rw [map_zero, smul_zero]
    exact ae_mono hm (Lp.coeFn_zero _ _ _)

/-- Adding velocities satisfies the triangle inequality for the gradient seminorm. -/
theorem stokesBrickVelocityGradient_add_le (u v : StokesVelocity Ω) :
    stokesVelocityGradientNorm (u + v) ≤
      stokesVelocityGradientNorm u + stokesVelocityGradientNorm v := by
  let g (w : StokesVelocity Ω) : PiLp 2 (fun _ : Fin 3 =>
      PiLp 2 (fun _ : Fin 3 => StokesPressure Ω)) := WithLp.toLp 2 fun k => grad (w k)
  have hg (w : StokesVelocity Ω) : ‖g w‖ = stokesVelocityGradientNorm w := by
    rw [PiLp.norm_eq_of_L2]
    rfl
  have hadd : g (u + v) = g u + g v := by
    apply PiLp.ext
    intro k
    exact grad_add (u k) (v k)
  rw [← hg, hadd, ← hg, ← hg]
  exact norm_add_le _ _

set_option maxHeartbeats 2000000 in
-- The overlap is used before integrating, so no mesh cardinality enters the bound.
/-- A family of physical velocities whose weak partials overlap at most `N`
times on each brick has summed energy at most `N` times its individual energies. -/
theorem stokesBrickVelocityFamily_gradient_sq_le [Fintype E] (v : E → StokesVelocity Ω)
    (S : I → Finset E) (N : ℕ) (hN : ∀ i, (S i).card ≤ N)
    (hoff : ∀ i e, e ∉ S i → ∀ k l,
      (stokesBrickVelocityPartial k l (v e) : V → ℝ) =ᵐ[volume.restrict (K i)] 0) :
    stokesVelocityGradientNorm (∑ e, v e) ^ 2 ≤ N * ∑ e, stokesVelocityGradientNorm (v e) ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  have hpartial (k l : Fin 3) : ‖stokesBrickVelocityPartial k l (∑ e, v e)‖ ^ 2 ≤
      N * ∑ e, ‖stokesBrickVelocityPartial k l (v e)‖ ^ 2 := by
    let D := stokesBrickVelocityPartial k l (∑ e, v e)
    let d (e : E) := stokesBrickVelocityPartial k l (v e)
    have he : D = ∑ e, d e := map_sum (stokesBrickVelocityPartial k l) v _
    have hlocal (i : I) : ∀ᵐ x ∂volume.restrict (K i),
        D x ^ 2 ≤ N * ∑ e, d e x ^ 2 := by
      have hm : volume.restrict (K i) ≤ mΩ :=
        Measure.restrict_mono (M.partition.cell_le i) le_rfl
      have hz (e : E) : ∀ᵐ x ∂volume.restrict (K i), e ∉ S i → d e x = 0 := by
        by_cases hh : e ∈ S i
        · exact Eventually.of_forall fun _ h => (h hh).elim
        · exact (hoff i e hh k l).mono fun x hx _ => hx
      rw [he]
      filter_upwards [ae_mono hm (Lp.coeFn_fun_finsetSum Finset.univ d), ae_all_iff.2 hz]
        with x hx hxz
      rw [hx]
      change (∑ e, d e x) ^ 2 ≤ N * ∑ e, d e x ^ 2
      rw [← Finset.sum_subset (Finset.subset_univ (S i)) (fun e _ hn => hxz e hn)]
      calc
        _ ≤ ((S i).card : ℝ) * ∑ e ∈ S i, d e x ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ N * ∑ e ∈ S i, d e x ^ 2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hN i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
          (Nat.cast_nonneg _)
    have hglobal : ∀ᵐ x ∂mΩ, D x ^ 2 ≤ N * ∑ e, d e x ^ 2 := by
      let P (x : V) : Prop := D x ^ 2 ≤ N * ∑ e, d e x ^ 2
      change ∀ᵐ x ∂mΩ, P x
      rw [M.partition.volume_restrict_eq_sum, ae_finsetSum_measure_iff]
      exact fun i _ => hlocal i
    simp only [L2.norm_sq_eq_integral_sq]
    change (∫ x, D x ^ 2 ∂mΩ) ≤ N * ∑ e, ∫ x, d e x ^ 2 ∂mΩ
    have hi (e : E) : Integrable (fun x => d e x ^ 2) mΩ := (Lp.memLp (d e)).integrable_sq
    rw [← integral_finsetSum Finset.univ (fun e _ => hi e), ← integral_const_mul]
    exact integral_mono_ae (Lp.memLp D).integrable_sq
      ((integrable_finsetSum Finset.univ fun e _ => hi e).const_mul (N : ℝ)) hglobal
  simp only [stokesBrickVelocityGradient_sq_eq_sum]
  calc
    _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, N * ∑ e, ‖stokesBrickVelocityPartial k l (v e)‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpartial k l
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ k : Fin 3, ∑ e, ∑ l : Fin 3, ‖stokesBrickVelocityPartial k l (v e)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

end
end ElmanSilvesterWathen.Chapter03
