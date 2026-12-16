/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter07.Section02.Convergence

/-!
# Ye, Section 5.2.1: Strict complementarity partition

Section 5.2 of [ye1997interior] measures how far the optimal faces are from the boundary by
$$\xi(A, b, c) = \min\Big\{\min_{j \in P^*} \max_{x \in \Omega_p} x_j,\ \min_{j \in Z^*}
\max_{(y, s) \in \Omega_d} s_j\Big\},$$
where $(P^*, Z^*)$ is the strict complementarity partition. Theorem 5.3 shows that once the gap of
an iterate with balanced products $x_j s_j \ge \beta x^Ts$ is below $\beta\xi^2$, the comparison
$x_j \ge s_j$ identifies $P^*$. This module defines $\xi$, proves the estimates (5.4)–(5.8) and
Theorem 5.3, and specializes it to the predictor–corrector algorithm of Section 4.5.

## Main definitions

* Equation (5.3), `Ye.strictComplementaritySize`: the size $\xi(A, b, c)$, built from
  `Ye.primalOptimalCoordinateMax` and `Ye.dualOptimalCoordinateMax`.
* §5.2.1, `Ye.lpDominantPrimalSupport`: the estimated support $\{j : x_j \ge s_j\}$.

## Main results

* Equation (5.4), `Ye.lpOptimal_cross_gap`: $x^Ts^* + (x^*)^Ts = x^Ts$ for an optimal pair.
* Equations (5.5)–(5.8), `Ye.lpOptimal_support_coordinate_bounds`: the coordinate bounds on the two
  blocks of the partition.
* Equation (5.7), `Ye.lpSupportBalance_of_centralNeighborhoodTwo`: the neighborhood of radius $1/4$
  has product balance $3/(4n)$.
* Theorem 5.3, `Ye.theorem_5_3`: the estimated support equals $P^*$ when the gap is below
  $\beta\xi^2$.
* Theorem 5.3, `Ye.theorem_5_3_predictorCorrector`: all predictor–corrector iterates after an
  explicit count identify $P^*$.

## Deviations from the source

* **Theorem 5.3** (reading). The theorem for any algorithm with property (5.7) is stated as a gap
  threshold, and the iteration count is derived for the predictor–corrector algorithm. See
  `Ye.theorem_5_3`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (5.3)** of [ye1997interior]. The largest primal value attainable
at an optimal point in coordinate $j$. -/
noncomputable def primalOptimalCoordinateMax (P : LinearProgram m n) (j : n) : ℝ :=
  sSup ((fun x ↦ x j) '' P.primalOptimal)

/-- **Equation (5.3)** of [ye1997interior]. The largest optimal dual slack
attainable in coordinate $j$. -/
noncomputable def dualOptimalCoordinateMax (P : LinearProgram m n) (j : n) : ℝ :=
  sSup ((fun ys ↦ ys.2 j) '' P.dualOptimal)

/-- **Equation (5.3)** of [ye1997interior]. The smallest of the positive
coordinate maxima on the complementary optimal faces. At each coordinate
exactly one face has a positive maximum. This includes empty support blocks. -/
noncomputable def strictComplementaritySize [Nonempty n] (P : LinearProgram m n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ max (primalOptimalCoordinateMax P j) (dualOptimalCoordinateMax P j))

private theorem primalOptimal_dualOptimal_value_eq {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalOptimal)
    (hy : ys ∈ P.dualOptimal) : P.primalObjective x = P.dualObjective ys := by
  obtain ⟨x', hx', ys', hy', hval⟩ :=
    P.lp_duality_theorem_1_13 ⟨x, hx.1⟩ ⟨ys, hy.1⟩
  refine le_antisymm ?_ (P.weak_duality_theorem_1_11 hx.1 hy.1)
  exact (hx.2 hx'.1).trans (hval.le.trans (hy.2 hy'.1))

private theorem strictlyComplementary_mem_optimal {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys) :
    x ∈ P.primalOptimal ∧ ys ∈ P.dualOptimal := by
  have he := (P.objective_eq_iff_complementary h.1 h.2.1).mpr h.2.2.1
  exact ⟨⟨h.1, fun z hz ↦ he.le.trans (P.weak_duality_theorem_1_11 hz h.2.1)⟩,
    ⟨h.2.1, fun zs hzs ↦ (P.weak_duality_theorem_1_11 h.1 hzs).trans he.le⟩⟩

/-- Under the strict feasibility and full row rank assumptions of §5.2 of
[ye1997interior], the primal and dual optimal faces are compact. -/
theorem isCompact_lpOptimalFaces {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (hA : Function.Injective P.Aᵀ.mulVec) :
    IsCompact P.primalOptimal ∧ IsCompact P.dualOptimal := by
  obtain ⟨x, ys, hopt⟩ :=
    (P.strict_complementarity_theorem_1_14
      ⟨q.x, q.primalInterior.1⟩ ⟨q.ys, q.dualInterior.1⟩).1
  obtain ⟨hxo, hyso⟩ := strictlyComplementary_mem_optimal hopt
  let S := {p : (n → ℝ) × ((m → ℝ) × (n → ℝ)) |
    p.1 ∈ P.primalFeasible ∧ p.2 ∈ P.dualFeasible ∧ p.1 ⬝ᵥ p.2.2 ≤ 0}
  have hS : Bornology.IsBounded S := isBounded_lpGapSublevel q.primalInterior q.dualInterior hA 0
  have hxy {z : n → ℝ} {zs : (m → ℝ) × (n → ℝ)} (hz : z ∈ P.primalOptimal)
      (hzs : zs ∈ P.dualOptimal) : (z, zs) ∈ S := by
    refine ⟨hz.1, hzs.1, ?_⟩
    rw [← P.dualityGap_eq_dotProduct hz.1 hzs.1, LinearProgram.dualityGap,
      primalOptimal_dualOptimal_value_eq hz hzs, sub_self]
  refine ⟨Metric.isCompact_of_isClosed_isBounded ?_ ?_,
    Metric.isCompact_of_isClosed_isBounded ?_ ?_⟩
  · rw [P.primalOptimal_eq_face_of_strictlyComplementary hopt, LinearProgram.primalOptimalFace]
    change IsClosed (P.primalFeasible ∩ {z | ∀ j, 0 < ys.2 j → z j = 0})
    apply (primalFeasible_isClosed P).inter
    simpa only [Set.ofPred_forall] using isClosed_iInter
      (fun j : n ↦ isClosed_iInter fun _ : 0 < ys.2 j ↦
        isClosed_eq (continuous_apply j) (continuous_const : Continuous (fun _ : n → ℝ ↦ (0 : ℝ))))
  · exact (LipschitzWith.prod_fst.isBounded_image hS).subset fun z hz ↦
      ⟨(z, ys), hxy hz hyso, rfl⟩
  · rw [P.dualOptimal_eq_face_of_strictlyComplementary hopt, LinearProgram.dualOptimalFace]
    change IsClosed (P.dualFeasible ∩ {zs | ∀ j, 0 < x j → zs.2 j = 0})
    apply (dualFeasible_isClosed P).inter
    simpa only [Set.ofPred_forall, Function.comp_apply] using isClosed_iInter
      (fun j : n ↦ isClosed_iInter fun _ : 0 < x j ↦
        isClosed_eq ((continuous_apply j).comp continuous_snd)
          (continuous_const : Continuous (fun _ : (m → ℝ) × (n → ℝ) ↦ (0 : ℝ))))
  · exact (LipschitzWith.prod_snd.isBounded_image hS).subset fun zs hzs ↦
      ⟨(x, zs), hxy hxo hzs, rfl⟩

/-- The coordinate maxima in Equation (5.3) of [ye1997interior] are attained. -/
theorem exists_lpOptimalCoordinateMax {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (hA : Function.Injective P.Aᵀ.mulVec) (j : n) :
    (∃ x ∈ P.primalOptimal, x j = primalOptimalCoordinateMax P j ∧
      ∀ z ∈ P.primalOptimal, z j ≤ x j) ∧
    (∃ ys ∈ P.dualOptimal, ys.2 j = dualOptimalCoordinateMax P j ∧
      ∀ zs ∈ P.dualOptimal, zs.2 j ≤ ys.2 j) := by
  obtain ⟨x₀, hx₀, ys₀, hys₀, _⟩ :=
    P.lp_duality_theorem_1_13 ⟨q.x, q.primalInterior.1⟩ ⟨q.ys, q.dualInterior.1⟩
  obtain ⟨hp, hd⟩ := isCompact_lpOptimalFaces q hA
  obtain ⟨x, hx, hxm⟩ := hp.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_apply j).continuousOn
  obtain ⟨ys, hys, hysm⟩ := hd.exists_isMaxOn ⟨ys₀, hys₀⟩
    ((continuous_apply j).comp continuous_snd).continuousOn
  refine ⟨⟨x, hx, ?_, fun z hz ↦ hxm hz⟩, ⟨ys, hys, ?_, fun zs hzs ↦ hysm hzs⟩⟩
  · symm
    exact IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hxm hz⟩
  · symm
    exact IsGreatest.csSup_eq ⟨⟨ys, hys, rfl⟩, by rintro _ ⟨zs, hzs, rfl⟩; exact hysm hzs⟩

variable [Nonempty n]

/-- The size in Equation (5.3) of [ye1997interior] is positive, and it bounds
from below the attained maximum on each supported coordinate. -/
theorem strictComplementaritySize_spec {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys) :
    0 < strictComplementaritySize P ∧
    (∀ j, 0 < x j → ∃ z ∈ P.primalOptimal, strictComplementaritySize P ≤ z j) ∧
    (∀ j, 0 < ys.2 j → ∃ zs ∈ P.dualOptimal, strictComplementaritySize P ≤ zs.2 j) := by
  classical
  obtain ⟨hx, hy⟩ := strictlyComplementary_mem_optimal h
  have hspec (j : n) :
      (0 < x j → 0 < primalOptimalCoordinateMax P j ∧ dualOptimalCoordinateMax P j = 0) ∧
      (0 < ys.2 j → 0 < dualOptimalCoordinateMax P j ∧ primalOptimalCoordinateMax P j = 0) := by
    obtain ⟨⟨z, hz, hzep, hzm⟩, ⟨zs, hzs, hzsd, hzsm⟩⟩ :=
      exists_lpOptimalCoordinateMax q hA j
    constructor
    · intro hj
      rw [← hzep, ← hzsd]
      exact ⟨hj.trans_le (hzm x hx),
        (P.dualOptimal_eq_face_of_strictlyComplementary h ▸ hzs).2 j hj⟩
    · intro hj
      rw [← hzep, ← hzsd]
      exact ⟨hj.trans_le (hzsm ys hy),
        (P.primalOptimal_eq_face_of_strictlyComplementary h ▸ hz).2 j hj⟩
  have hpos : 0 < strictComplementaritySize P := by
    unfold strictComplementaritySize
    refine (Finset.lt_inf'_iff _).mpr fun j _ ↦ ?_
    by_cases hj : 0 < x j
    · exact lt_max_of_lt_left ((hspec j).1 hj).1
    · exact lt_max_of_lt_right ((hspec j).2 (by linarith only [le_of_not_gt hj, h.2.2.2 j])).1
  refine ⟨hpos, ?_, ?_⟩
  · intro j hj
    obtain ⟨⟨z, hz, he, _⟩, _⟩ := exists_lpOptimalCoordinateMax q hA j
    refine ⟨z, hz, ?_⟩
    rw [he]
    have hf := Finset.inf'_le
      (f := fun i ↦ max (primalOptimalCoordinateMax P i) (dualOptimalCoordinateMax P i))
      (Finset.mem_univ j)
    simpa only [strictComplementaritySize, ((hspec j).1 hj).2,
      max_eq_left ((hspec j).1 hj).1.le] using hf
  · intro j hj
    obtain ⟨_, ⟨zs, hzs, he, _⟩⟩ := exists_lpOptimalCoordinateMax q hA j
    refine ⟨zs, hzs, ?_⟩
    rw [he]
    have hf := Finset.inf'_le
      (f := fun i ↦ max (primalOptimalCoordinateMax P i) (dualOptimalCoordinateMax P i))
      (Finset.mem_univ j)
    simpa only [strictComplementaritySize, ((hspec j).2 hj).2,
      max_eq_right ((hspec j).2 hj).1.le] using hf

omit [Nonempty n] in
/-- **Equation (5.4)** of [ye1997interior]. The opposite primal-slack products
with an optimal pair add up to the current gap. -/
theorem lpOptimal_cross_gap {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalOptimal) (hy : ys ∈ P.dualOptimal) :
    q.x ⬝ᵥ ys.2 + x ⬝ᵥ q.ys.2 = q.gap := by
  rw [← P.dualityGap_eq_dotProduct q.primalInterior.1 hy.1,
    ← P.dualityGap_eq_dotProduct hx.1 q.dualInterior.1]
  unfold PrimalDualPotentialState.gap LinearProgram.dualityGap
  linarith only [primalOptimal_dualOptimal_value_eq hx hy]

/-- **Equations (5.5)–(5.8)** of [ye1997interior]. Coordinate upper bounds on the
vanishing entries and lower bounds on the positive entries on the optimal face. -/
theorem lpOptimal_support_coordinate_bounds {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    {β : ℝ} (hβ : 0 < β) (hprod : ∀ j, β * q.gap ≤ q.x j * q.ys.2 j) :
    (∀ j, 0 < x j → q.ys.2 j ≤ q.gap / strictComplementaritySize P ∧
      β * strictComplementaritySize P ≤ q.x j) ∧
    (∀ j, 0 < ys.2 j → q.x j ≤ q.gap / strictComplementaritySize P ∧
      β * strictComplementaritySize P ≤ q.ys.2 j) := by
  obtain ⟨hξ, hp, hd⟩ := strictComplementaritySize_spec q hA h
  obtain ⟨hx, hys⟩ := strictlyComplementary_mem_optimal h
  have bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hm : strictComplementaritySize P * b ≤ q.gap) (hab : β * q.gap ≤ a * b) :
      b ≤ q.gap / strictComplementaritySize P ∧ β * strictComplementaritySize P ≤ a := by
    refine ⟨(le_div_iff₀ hξ).mpr (by simpa only [mul_comm b] using hm), ?_⟩
    apply le_of_mul_le_mul_right _ hb
    exact (mul_assoc β _ b).trans_le ((mul_le_mul_of_nonneg_left hm hβ.le).trans hab)
  constructor
  · intro j hj
    obtain ⟨z, hz, hξz⟩ := hp j hj
    have hd0 := dotProduct_nonneg_of_nonneg (fun i ↦ (q.primalInterior.2 i).le)
      (P.mem_dualFeasible.mp hys.1).2
    have hsum : z ⬝ᵥ q.ys.2 ≤ q.gap := by linarith only [lpOptimal_cross_gap q hz hys, hd0]
    have hsingle : z j * q.ys.2 j ≤ z ⬝ᵥ q.ys.2 :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg
        ((P.mem_primalFeasible.mp hz.1).2 i) (q.dualInterior.2 i).le) (Finset.mem_univ j)
    exact bound (q.primalInterior.2 j) (q.dualInterior.2 j)
      ((mul_le_mul_of_nonneg_right hξz (q.dualInterior.2 j).le).trans (hsingle.trans hsum))
      (hprod j)
  · intro j hj
    obtain ⟨zs, hzs, hξzs⟩ := hd j hj
    have hp0 := dotProduct_nonneg_of_nonneg (P.mem_primalFeasible.mp hx.1).2
      (fun i ↦ (q.dualInterior.2 i).le)
    have hsum : q.x ⬝ᵥ zs.2 ≤ q.gap := by linarith only [lpOptimal_cross_gap q hx hzs, hp0]
    have hsingle : q.x j * zs.2 j ≤ q.x ⬝ᵥ zs.2 :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg
        (q.primalInterior.2 i).le ((P.mem_dualFeasible.mp hzs.1).2 i)) (Finset.mem_univ j)
    have hm : strictComplementaritySize P * q.x j ≤ q.gap := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hξzs (q.primalInterior.2 j).le).trans (hsingle.trans hsum)
    exact bound (q.dualInterior.2 j) (q.primalInterior.2 j) hm
      (by simpa only [mul_comm (q.ys.2 j)] using hprod j)

omit [Fintype m] [Nonempty n] in
/-- **§5.2.1** of [ye1997interior]. The primal support estimated by a coordinatewise
comparison between the current primal vector and the current dual slack. -/
noncomputable def lpDominantPrimalSupport (x s : n → ℝ) : Finset n :=
  open Classical in Finset.univ.filter (fun j ↦ s j ≤ x j)

omit [Nonempty n] in
/-- A coordinate is in the estimated support exactly when $s_j \le x_j$. -/
@[simp] theorem mem_lpDominantPrimalSupport {x s : n → ℝ} {j : n} :
    j ∈ lpDominantPrimalSupport x s ↔ s j ≤ x j := by
  classical
  simp [lpDominantPrimalSupport]

/-- **Theorem 5.3** of [ye1997interior], support identification at the
quantitative gap threshold. The balance condition is the weak form of
Equation (5.7). The gap threshold is strict so that no tie can occur.

**Reading.** The source states the result for the iterates of any interior-point algorithm
with property (5.7), after $O(\sqrt n(\log(R/\xi^2) + \log n))$ iterations. This declaration
states the gap threshold $x^Ts < \beta \xi^2$ that the proof establishes, for a point with
$x_j s_j \ge \beta x^Ts$; `Ye.theorem_5_3_predictorCorrector` derives the iteration count for
the predictor–corrector algorithm. -/
theorem theorem_5_3 {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    {β : ℝ} (hβ : 0 < β) (hprod : ∀ j, β * q.gap ≤ q.x j * q.ys.2 j)
    (hgap : q.gap < β * strictComplementaritySize P ^ 2) :
    (↑(lpDominantPrimalSupport q.x q.ys.2) : Set n) = {j | 0 < x j} := by
  have hξ := (strictComplementaritySize_spec q hA h).1
  have hε : q.gap / strictComplementaritySize P < β * strictComplementaritySize P := by
    apply (div_lt_iff₀ hξ).mpr
    simpa only [pow_two, mul_assoc] using hgap
  obtain ⟨hp, hd⟩ := lpOptimal_support_coordinate_bounds q hA h hβ hprod
  ext j
  simp only [Finset.mem_coe, mem_lpDominantPrimalSupport, Set.mem_ofPred_eq]
  constructor
  · intro hj
    by_contra! hneg
    have hjd : 0 < ys.2 j := by linarith only [hneg, h.2.2.2 j]
    exact (not_lt_of_ge hj) ((hd j hjd).1.trans_lt (hε.trans_le (hd j hjd).2))
  · intro hj
    exact ((hp j hj).1.trans_lt (hε.trans_le (hp j hj).2)).le


/-- **Equation (5.7)** of [ye1997interior]. The radius-$1/4$ Euclidean
neighborhood has product balance with fraction $3/(4n)$. -/
theorem lpSupportBalance_of_centralNeighborhoodTwo {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) (j : n) :
    (3 / (4 * (Fintype.card n : ℝ))) * q.gap ≤ q.x j * q.ys.2 j := by
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hbound := (centralNeighborhoodTwo_product_bounds hq j).1
  rw [q.gap_eq_card_mul_pathFollowingMean]
  convert hbound using 1
  field_simp [hN.ne']
  ring

/-- The identification tolerance leaves strict separation between the two supports
even when the achieved gap and the product balance are given by weak inequalities. -/
noncomputable def lpSupportIdentificationTolerance (P : LinearProgram m n) : ℝ :=
  (3 / (4 * (Fintype.card n : ℝ))) * strictComplementaritySize P ^ 2 / 2

/-- **Theorem 5.3** of [ye1997interior] for the predictor–corrector algorithm.
By the stated iteration bound, all subsequent iterates identify the same exact
primal support. The second support is its complement by Theorem 1.14. -/
theorem theorem_5_3_predictorCorrector [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (h : P.strictlyComplementary x ys) :
    ∃ hε : 0 < lpSupportIdentificationTolerance P,
      ∃ K ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) *
        Real.log (q₀.gap / lpSupportIdentificationTolerance P)⌉₊,
        ∀ k ≥ K,
          let q := predictorCorrectorRun P hA hε q₀ hq₀ k
          (↑(lpDominantPrimalSupport q.x q.ys.2) : Set n) = {j | 0 < x j} := by
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hξ := (strictComplementaritySize_spec q₀ hinj h).1
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hβ : (0 : ℝ) < 3 / (4 * (Fintype.card n : ℝ)) := by positivity
  have hε : 0 < lpSupportIdentificationTolerance P := by
    unfold lpSupportIdentificationTolerance
    positivity
  obtain ⟨K, hK, hgap⟩ := theorem_4_18 P hA hε q₀ hq₀
  refine ⟨hε, K, hK, fun k hk ↦ ?_⟩
  let run := predictorCorrectorRun P hA hε q₀ hq₀
  have hNbd (l : ℕ) := lemma_4_16 P hA hε q₀ hq₀ l
  have hmono : Antitone (fun l ↦ (run l).gap) := antitone_nat_of_succ_le fun l ↦
    (predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ l).gap_le hA hε (hNbd l)
  have hsmall := (hmono hk).trans hgap
  refine theorem_5_3 (run k) hinj h hβ (lpSupportBalance_of_centralNeighborhoodTwo (hNbd k))
    (hsmall.trans_lt ?_)
  change (3 / (4 * (Fintype.card n : ℝ))) * strictComplementaritySize P ^ 2 / 2 <
    (3 / (4 * (Fintype.card n : ℝ))) * strictComplementaritySize P ^ 2
  exact div_lt_self (by positivity) (by norm_num)

end Ye
