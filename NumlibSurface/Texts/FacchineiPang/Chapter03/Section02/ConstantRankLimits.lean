/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ConstantRankLimits
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability

/-!
# Constant rank and convergence of the active gradient subspaces
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter03

variable {ι : Type*} [Finite ι] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem active_gradient_setLimits_iff_constantRank {X : Type*} [PseudoMetricSpace X]
    {g : ι → E → ℝ} {f : X → E} {p : X}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hf : ContinuousAt f p) :
    let N (J : Finset ι) (q : X) :=
      ((supportedGradientMap g J (f q)).toLinearMap.ker : Set (EuclideanSpace ℝ J))
    let R (J : Finset ι) (q : X) :=
      ((supportedGradientMap g J (f q)).toLinearMap.adjoint.range : Set (EuclideanSpace ℝ J))
    let rank (q : X) (J : Finset ι) :=
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) (f q)))
    let fixedRank := ∀ᶠ q in 𝓝 p, ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g (f p) →
      rank q J = rank p J
    (fixedRank ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g (f p) →
      Multifunction.innerLimit (N J) p = N J p ∧ Multifunction.outerLimit (N J) p = N J p) ∧
    (fixedRank ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g (f p) →
      Multifunction.innerLimit (R J) p = R J p ∧ Multifunction.outerLimit (R J) p = R J p) := by
  classical
  let := Fintype.ofFinite ι
  dsimp only
  rw [eventually_all]
  have hcont (J : Finset ι) : ContinuousAt (fun q => supportedGradientMap g J (f q)) p :=
    ((contDiff_one_supportedGradientMap hg J).continuous.continuousAt).comp hf
  have hN (J : Finset ι) :=
    ContinuousLinearMap.eventually_finrank_range_eq_iff_kernel_setLimits (hcont J)
  have hR (J : Finset ι) :=
    ContinuousLinearMap.eventually_finrank_range_eq_iff_adjoint_range_setLimits (hcont J)
  dsimp only at hN hR
  have hr (J : Finset ι) (q : X) :
      Module.finrank ℝ (supportedGradientMap g J (f q)).toLinearMap.range =
        Module.finrank ℝ (supportedGradientMap g J (f p)).toLinearMap.range ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) (f q))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) (f p))) := by
    rw [range_supportedGradientMap, range_supportedGradientMap]
  constructor
  · constructor
    · exact fun h J hJ => (hN J).mp ((h J).mono fun q hq => (hr J q).mpr (hq hJ))
    · intro h J
      by_cases hJ : (J : Set ι) ⊆ activeSet g (f p)
      · exact ((hN J).mpr (h J hJ)).mono fun q hq _ => (hr J q).mp hq
      · exact Eventually.of_forall fun _ hq => (hJ hq).elim
  · constructor
    · exact fun h J hJ => (hR J).mp ((h J).mono fun q hq => (hr J q).mpr (hq hJ))
    · intro h J
      by_cases hJ : (J : Set ι) ⊆ activeSet g (f p)
      · exact ((hR J).mpr (h J hJ)).mono fun q hq _ => (hr J q).mp hq
      · exact Eventually.of_forall fun _ hq => (hJ hq).elim

/-- **Proposition 3.2.9** of [facchinei2003finite] with the limits taken
within the feasible set. Feasible-relative CRCQ is equivalent to convergence
of the kernels and to convergence of the column spaces of the selected
constraint Jacobians. -/
theorem proposition_3_2_9_within_feasible {g : ι → E → ℝ} {x : E}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hx : x ∈ inequalityFeasible g) :
    let x₀ : inequalityFeasible g := ⟨x, hx⟩
    let N (J : Finset ι) (q : inequalityFeasible g) :=
      ((supportedGradientMap g J q).toLinearMap.ker : Set (EuclideanSpace ℝ J))
    let R (J : Finset ι) (q : inequalityFeasible g) :=
      ((supportedGradientMap g J q).toLinearMap.adjoint.range : Set (EuclideanSpace ℝ J))
    (IsInequalityCRCQPoint g x ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g x →
      Multifunction.innerLimit (N J) x₀ = N J x₀ ∧ Multifunction.outerLimit (N J) x₀ = N J x₀) ∧
    (IsInequalityCRCQPoint g x ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g x →
      Multifunction.innerLimit (R J) x₀ = R J x₀ ∧ Multifunction.outerLimit (R J) x₀ = R J x₀) := by
  have h := active_gradient_setLimits_iff_constantRank (p := (⟨x, hx⟩ : inequalityFeasible g))
    hg continuous_subtype_val.continuousAt
  simpa only [IsInequalityCRCQPoint, nhdsWithin_eq_map_subtype_coe hx, eventually_map,
    hx, true_and] using h

/-- The ambient formulation of **Proposition 3.2.9** of [facchinei2003finite].
Ambient convergence of either gradient subspace family characterizes
constant rank on an ambient neighborhood. -/
theorem proposition_3_2_9_ambient {g : ι → E → ℝ} {x : E} (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    let N (J : Finset ι) (q : E) :=
      ((supportedGradientMap g J q).toLinearMap.ker : Set (EuclideanSpace ℝ J))
    let R (J : Finset ι) (q : E) :=
      ((supportedGradientMap g J q).toLinearMap.adjoint.range : Set (EuclideanSpace ℝ J))
    let rank (q : E) (J : Finset ι) :=
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) q))
    let fixedRank := ∀ᶠ q in 𝓝 x, ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g x →
      rank q J = rank x J
    (fixedRank ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g x →
      Multifunction.innerLimit (N J) x = N J x ∧ Multifunction.outerLimit (N J) x = N J x) ∧
    (fixedRank ↔ ∀ J : Finset ι, (J : Set ι) ⊆ activeSet g x →
      Multifunction.innerLimit (R J) x = R J x ∧ Multifunction.outerLimit (R J) x = R J x) :=
  active_gradient_setLimits_iff_constantRank hg (continuousAt_id (x := x))

end FacchineiPang.Chapter03
