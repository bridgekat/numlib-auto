/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FixedPointTrajectory
import Numlib.Analysis.Analytic.SemialgebraicProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.UnconditionalCurveTrajectory

/-!
# Tikhonov convergence with polynomial sign descriptions
-/

open Bornology Filter RealAnalyticGeometry Set SignType
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks
local notation "Coordinates" => (Σ i : Fin N, Fin (d i))

private def profileCoordinates (x : Profile) (k : Coordinates) : ℝ :=
  x k.1 k.2

private theorem analyticOnNhd_profileCoordinates (k : Coordinates) :
    AnalyticOnNhd ℝ (fun x : Profile => profileCoordinates x k) univ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k.2).analyticOnNhd univ).comp
    ((PiLp.proj (𝕜 := ℝ) 2 Blocks k.1).analyticOnNhd univ) (mapsTo_univ _ _)

/-- **Theorem 12.2.8** of [facchinei2003finite] for finite polynomial sign
descriptions of the feasible blocks and the field graph. The trajectory
graph on positive parameters is subanalytic, and the convergence conclusion
holds in arbitrary finite block dimensions. -/
theorem theorem_12_2_8_of_polynomial_signs
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    {m : Fin N → ℕ} (q : ∀ i, Fin (m i) → MvPolynomial (Fin (d i)) ℝ)
    (P : ∀ i, (Fin (m i) → SignType) → Prop)
    (hK : ∀ i (x : Blocks i), x ∈ K i ↔ P i (fun j => sign ((q i j).eval x)))
    {ι : Type*} [Finite ι] (r : ι → MvPolynomial (Coordinates ⊕ Coordinates) ℝ)
    (Q : (ι → SignType) → Prop)
    (hgraph : ∀ x y : Profile, F x = y ↔
      Q (fun j => sign ((r j).eval (Sum.elim (fun k : Coordinates => x k.1 k.2)
        (fun k : Coordinates => y k.1 k.2)))))
    (hF : Continuous F) (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    IsSubanalytic ((fun t => (t, u t)) '' Ioi (0 : ℝ)) ∧
      (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hfeas := hu.mem one_pos
  have hne : (equation_12_2_1 K).Nonempty := ⟨u 1, hfeas⟩
  have hPs := isSubanalytic_graph_bestApprox_feasible hne hcl hc fun i =>
    (isSemianalytic_graph_bestApprox_of_polynomial_signs
      ⟨u 1 i, hfeas i⟩ (hcl i) (hc i) (q i) (P i) (hK i)).isSubanalytic
  let v (j : Coordinates ⊕ Coordinates) (z : Profile × Profile) : ℝ :=
    Sum.elim (profileCoordinates z.1) (profileCoordinates z.2) j
  have hv : ∀ j, AnalyticOnNhd ℝ (v j) univ := by
    rintro (j | j)
    · exact (analyticOnNhd_profileCoordinates j).comp analyticOnNhd_fst (mapsTo_univ _ _)
    · exact (analyticOnNhd_profileCoordinates j).comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hFg : IsSubanalytic (range (fun x => (x, F x))) := by
    have he : (range (fun x => (x, F x))) =
        {z | Q (fun j => sign ((r j).eval (fun k => v k z)))} := by
      ext ⟨x, y⟩
      refine Iff.trans ?_ (hgraph x y)
      constructor
      · rintro ⟨w, hw⟩
        have hx : w = x := congrArg Prod.fst hw
        subst w
        exact congrArg Prod.snd hw
      · intro h
        exact ⟨x, Prod.ext rfl h⟩
    rw [he]
    exact (isSemianalytic_polynomial_sign_formula v hv r Q).isSubanalytic
  have hfixed (t : ℝ) (ht : 0 < t) (x : Profile) :
      bestApprox (equation_12_2_1 K) (x - (F x + t • x)) = x ↔ x = u t := by
    have he : IsVariationalInequalitySolution (fun y => F y + t • y) 0 0 (equation_12_2_1 K) x ↔
        bestApprox (equation_12_2_1 K) (x - (F x + t • x)) = x := by
      rw [isVariationalInequalitySolution_iff_naturalMap_eq_zero hne
        (ProductVI.isClosed_feasible hcl) (ProductVI.convex_feasible hc),
        variationalInequalityNaturalMap, sub_eq_zero, eq_comm]
    refine ⟨fun hp => (hP.isPOn_regularization ht).subsingleton_solutions (he.mpr hp) (hu t ht), ?_⟩
    rintro rfl
    exact he.mp (hu t ht)
  exact ⟨isSubanalytic_graph_fixedPointTrajectory hF hFg hPs hfixed,
    theorem_12_2_8_of_subanalytic_projector hcl hc hPs hF (fun z _ => hFg z) hP hu⟩

end FacchineiPang.Chapter12
