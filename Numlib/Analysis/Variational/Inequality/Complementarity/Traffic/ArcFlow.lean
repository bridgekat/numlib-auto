/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic

/-!
# The arc-flow formulation of elastic traffic equilibrium

The two incidence maps send nonnegative path flows to arc flows and aggregate demands.
If travel costs are additive and demand has an inverse, the Wardrop path equilibrium is
equivalent to a variational inequality on the image of the path orthant.

## Main definitions

* `Traffic.additivePathCost` sums arc costs along each path.
* `Traffic.arcProfile` and `Traffic.arcFeasibleSet` give the profile map and feasible image.
* `Traffic.arcField` is the arc cost paired with negative inverse demand.

## Main results

* `Traffic.isVariationalInequalitySolution_arc_iff` identifies the arc inequality with the
  pulled-back path complementarity problem.
* `Traffic.IsUserEquilibrium.isVariationalInequalitySolution_arc` and
  `Traffic.isUserEquilibrium_of_isVariationalInequalitySolution_arc` relate the arc inequality
  to traffic user equilibrium.
-/

open Complementarity Set Matrix

namespace Traffic

variable {P W I : Type*} [Fintype P] [Fintype W] [Fintype I]
  [DecidableEq P] [DecidableEq W] [DecidableEq I]

local notation "Vec" => EuclideanSpace ℝ

/-- If $\Delta$ is the arc-path incidence matrix and $c$ the arc cost, the additive path
cost is $h\mapsto\Delta^\mathsf{T}c(\Delta h)$. -/
noncomputable def additivePathCost (Δ : Matrix I P ℝ) (c : Vec I → Vec I) (h : Vec P) : Vec P :=
  Δᵀ.toEuclideanLin (c (Δ.toEuclideanLin h))

/-- A path flow $h$ induces the arc-flow and demand profile $(\Delta h,\Omega h)$. -/
noncomputable def arcProfile (od : P → W) (Δ : Matrix I P ℝ) (h : Vec P) :
    WithLp 2 (Vec I × Vec W) :=
  WithLp.toLp 2 (Δ.toEuclideanLin h, aggregateFlow od h)

/-- The arc-flow feasible set consists of the arc-flow and demand profiles of
nonnegative path flows. -/
noncomputable def arcFeasibleSet (od : P → W) (Δ : Matrix I P ℝ) :
    Set (WithLp 2 (Vec I × Vec W)) :=
  arcProfile od Δ '' nonnegOrthant P

/-- The field of the arc-flow VI at $(f,b)$ is $(c(f),-\Phi(b))$, where $c$ is
the arc cost function and $\Phi$ is inverse demand. -/
def arcField (c : Vec I → Vec I) (Φ : Vec W → Vec W) (z : WithLp 2 (Vec I × Vec W)) :
    WithLp 2 (Vec I × Vec W) :=
  WithLp.toLp 2 (c (WithLp.ofLp z).1, -Φ (WithLp.ofLp z).2)

private theorem inner_arcProfile_sub (od : P → W) (Δ : Matrix I P ℝ) (v : Vec I)
    (u : Vec W) (k h : Vec P) :
    inner ℝ (WithLp.toLp 2 (v, -u))
      (arcProfile od Δ k - arcProfile od Δ h) =
      inner ℝ (Δᵀ.toEuclideanLin v - pathCostPullback od u) (k - h) := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ v (Δ.toEuclideanLin k - Δ.toEuclideanLin h) +
    inner ℝ (-u) (aggregateFlow od k - aggregateFlow od h) = _
  rw [← map_sub, ← incidence_toEuclideanLin_apply, ← incidence_toEuclideanLin_apply, ← map_sub,
    inner_neg_left, inner_sub_left, ← Matrix.toEuclideanLin_transpose_inner_left Δ,
    ← Matrix.toEuclideanLin_transpose_inner_left (incidence od),
    incidence_transpose_toEuclideanLin_apply]
  simp only [sub_eq_add_neg]

/-- For a nonnegative path flow $h$, its induced arc profile solves the arc-flow
variational inequality exactly when $h$ solves the path NCP with field
$\Delta^\mathsf{T}c(\Delta h)-\Omega^\mathsf{T}\Phi(\Omega h)$. -/
theorem isVariationalInequalitySolution_arc_iff (od : P → W) (Δ : Matrix I P ℝ)
    (c : Vec I → Vec I) (Φ : Vec W → Vec W) {h : Vec P} (hh : h ∈ nonnegOrthant P) :
    IsVariationalInequalitySolution (arcField c Φ) 0 0 (arcFeasibleSet od Δ) (arcProfile od Δ h) ↔
      IsNonlinearSolution (fun k => additivePathCost Δ c k - pathCostPullback od
        (Φ (aggregateFlow od k))) h := by
  rw [← isVariationalInequalitySolution_iff_isNonlinearSolution,
    isVariationalInequalitySolution_zero_zero_iff, isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨_, hv⟩
    refine ⟨hh, fun k hk => ?_⟩
    have htest := hv _ (show arcProfile od Δ k ∈ arcFeasibleSet od Δ from ⟨k, hk, rfl⟩)
    exact (inner_arcProfile_sub od Δ (c (Δ.toEuclideanLin h)) (Φ (aggregateFlow od h))
      k h) ▸ htest
  · rintro ⟨_, hv⟩
    refine ⟨⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (inner_arcProfile_sub od Δ (c (Δ.toEuclideanLin h)) (Φ (aggregateFlow od h))
      k h).symm ▸ hv k hk

/-- For additive path costs and invertible demand, the arc-flow and demand pair induced
by a traffic user equilibrium solves the arc variational inequality. -/
theorem IsUserEquilibrium.isVariationalInequalitySolution_arc {od : P → W} {Δ : Matrix I P ℝ}
    {c : Vec I → Vec I} {d Φ : Vec W → Vec W} {h : Vec P} {u : Vec W}
    (hEq : IsUserEquilibrium od (additivePathCost Δ c) d h u) (hΦ : Function.LeftInverse Φ d) :
    IsVariationalInequalitySolution (arcField c Φ) 0 0 (arcFeasibleSet od Δ)
      (WithLp.toLp 2 (Δ.toEuclideanLin h, d u)) := by
  obtain ⟨hpath, -, hd⟩ := hEq
  have hh : h ∈ nonnegOrthant P :=
    mem_nonnegOrthant_iff.mpr fun p => (isNonlinearSolution_iff.mp hpath p).1
  rw [← hd]
  apply (isVariationalInequalitySolution_arc_iff od Δ c Φ hh).mpr
  rw [isNonlinearSolution_iff] at hpath ⊢
  simpa only [hd, hΦ u] using hpath

/-- Let a nonnegative path flow induce an arc profile that solves the arc-flow VI.
For additive path costs and an inverse demand that is nonnegative at the aggregate flow,
the path flow and the inverse demand value form a traffic user equilibrium. -/
theorem isUserEquilibrium_of_isVariationalInequalitySolution_arc {od : P → W} {Δ : Matrix I P ℝ}
    {c : Vec I → Vec I} {d Φ : Vec W → Vec W} {h : Vec P}
    (hh : h ∈ nonnegOrthant P) (hΦ : Function.RightInverse Φ d)
    (hu : Φ (aggregateFlow od h) ∈ nonnegOrthant W)
    (hVI : IsVariationalInequalitySolution (arcField c Φ) 0 0
      (arcFeasibleSet od Δ) (arcProfile od Δ h)) :
    IsUserEquilibrium od (additivePathCost Δ c) d h (Φ (aggregateFlow od h)) := by
  refine ⟨?_, hu, (hΦ _).symm⟩
  have hv := (isVariationalInequalitySolution_arc_iff od Δ c Φ hh).mp hVI
  rw [isNonlinearSolution_iff] at hv ⊢
  exact hv

end Traffic
