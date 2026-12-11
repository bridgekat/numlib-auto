/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm

/-!
# The modified potential reduction method with two logarithmic blocks
-/

open Set InteriorPoint Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "T" => WithLp 2 (EuclideanSpace ℝ (ι ⊕ ι) × Z)
local notation "P" => V × V × Z
local notation "D" => domain ι Z
local notation "S" => orthantLogTarget (ι ⊕ ι) Z

/-- Group the two constrained blocks into the Euclidean space on the
disjoint union of their coordinate indices. -/
noncomputable def doubleBarrierCoordinates : E ≃ₗᵢ[ℝ] T :=
  (LinearIsometryEquiv.withLpProdAssoc 2 ℝ V V Z).symm.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ ι => ℝ)).symm
      (LinearIsometryEquiv.refl ℝ Z))

/-- The ordinary triple coordinates of a point in the regrouped space. -/
noncomputable def doubleBarrierTriple : T ≃L[ℝ] P :=
  (doubleBarrierCoordinates : E ≃ₗᵢ[ℝ] T).symm.toContinuousLinearEquiv.trans mixedIPCoordinates

local notation "X" => doubleBarrierTriple ⁻¹' D

/-- The interior-point map with the first two output blocks grouped
as the constrained coordinates. -/
noncomputable def doubleBarrierIPMap (H : P → W) (t : T) : T :=
  doubleBarrierCoordinates (mixedIPMap H (doubleBarrierCoordinates.symm t))

/-- The modified method enforces strict positivity of the variables
and of the constrained output block. -/
noncomputable def modifiedIPDomain (H : P → W) : Set T :=
  doubleBarrierTriple ⁻¹' interior D ∩ doubleBarrierIPMap H ⁻¹' interior S

/-- The modified potential-reduction algorithm with two logarithmic
blocks, as used in Sections 11.5.2–11.5.3 of [facchinei2003finite]. -/
def modifiedPotentialReduction (H : P → W) (ζ γ : ℝ)
    (σ : ℕ → ℝ) (x d : ℕ → T) (i : ℕ → ℕ) : Prop :=
  (Fintype.card ι : ℝ) < ζ ∧
    algorithm_11_3_2 (modifiedIPDomain H) (doubleBarrierIPMap H) (orthantLogPotential ζ)
      (orthantCenter (ι ⊕ ι) Z) γ 1 σ x d i

variable [Nonempty ι] [FiniteDimensional ℝ Z]

set_option maxHeartbeats 700000 in
-- The conjugated derivative elaborates through nested Hilbert product norms.
/-- The two-block logarithmic potential and a mixed P₀ derivative
supply all the abstract convergence hypotheses for the modified method. -/
theorem modifiedIP_hasPotentialReductionHypotheses {H : P → W} {ζ : ℝ}
    (hζ : (Fintype.card ι : ℝ) < ζ)
    (hH : ContinuousOn H D) (hHd : ContDiffOn ℝ 1 H (interior D))
    (hP : ∀ p ∈ interior D,
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap)) :
    PotentialReductionHypotheses X (modifiedIPDomain H) S (doubleBarrierIPMap H)
      (orthantLogPotential ζ) (orthantCenter (ι ⊕ ι) Z) 1 := by
  let e : E ≃L[ℝ] T := doubleBarrierCoordinates.toContinuousLinearEquiv
  let Ψ : T ≃L[ℝ] P := doubleBarrierTriple
  let I : Set T := Ψ ⁻¹' interior D
  have hζ' : (Fintype.card ι : ℝ) < 2 * ζ := by
    have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    linarith only [hζ, hn]
  have hζ₂ : (Fintype.card (ι ⊕ ι) : ℝ) < 2 * ζ := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith only [hζ]
  have h := mixedIP_hasPotentialReductionHypotheses hζ' hH hHd hP
  have hI : IsOpen I := isOpen_interior.preimage Ψ.continuous
  have hc : ContinuousOn (doubleBarrierIPMap H) X := e.continuous.comp_continuousOn
    (h.continuousOn_map.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _))
  have hd : ContDiffOn ℝ 1 (doubleBarrierIPMap H) I := e.contDiff.comp_contDiffOn
    (h.contDiffOn_map.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hU : IsOpen (modifiedIPDomain H) :=
    hd.continuousOn.isOpen_inter_preimage hI isOpen_interior
  refine ⟨isClosed_domain.preimage Ψ.continuous, isClosed_orthantLogTarget, hU,
    (fun t hp => show Ψ t ∈ D from interior_subset hp.1), fun _ hp => hp.2, ?_, hc,
    hd.mono inter_subset_left, ?_, contDiffOn_orthantLogPotential ζ,
    potentialCoerciveAwayFromZero_orthantLogPotential hζ₂, ?_, ?_, le_rfl⟩
  · intro p hp hG
    have h₁ := mem_interior_orthantLogTarget_iff.mp hG
    have hprod (j : ι) : 0 < (mixedIPMap H (e.symm p)).fst j := h₁ (Sum.inl j)
    have hq := (mem_interior_target_iff (p := interiorMap H (Ψ p))).mpr hprod
    exact ⟨(interiorMap_mem_interior_target_iff (H := H) hp).mp hq, hG⟩
  · intro p hp
    obtain ⟨A, hA⟩ := h.invertible_derivative (e.symm p) hp.1
    have hd₀ := ((h.contDiffOn_map (e.symm p) hp.1).contDiffAt
      (h.open_interior_domain.mem_nhds hp.1)).differentiableAt_one.hasFDerivAt
    rw [hA] at hd₀
    let B := e.symm.trans (A.trans e)
    have hB : HasFDerivAt (doubleBarrierIPMap H) B.toContinuousLinearMap p := by
      change HasFDerivAt (e ∘ mixedIPMap H ∘ e.symm)
        (e.toContinuousLinearMap.comp (A.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)) p
      exact e.hasFDerivAt.comp p (hd₀.comp p e.symm.hasFDerivAt)
    exact ⟨B, hB.fderiv⟩
  · intro p hp _
    rw [fderiv_orthantLogPotential_radial ζ hp]
    exact sub_pos.mpr hζ₂
  · intro p hp
    rw [one_mul]
    exact orthantLogPotential_centering_bound (by
      have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      linarith only [hζ, hn]) hp

end FacchineiPang.Chapter11
