/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolynomialResidualBound
import Numlib.Analysis.Variational.Inequality.Complementarity.ImplicitResidual
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ErrorBounds
import Mathlib.Analysis.Convex.Continuous

/-!
# Hölderian error bounds for polynomial sign descriptions
-/

open Bornology Complementarity ErrorBound Metric MvPolynomial RealAnalyticGeometry Set SignType

namespace FacchineiPang.Chapter06

variable {μ ι κ : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
variable {X T : Set (EuclideanSpace ℝ μ)}
  {g : ι → EuclideanSpace ℝ μ → ℝ} {h : κ → EuclideanSpace ℝ μ → ℝ}

private noncomputable def residual (g : ι → EuclideanSpace ℝ μ → ℝ)
    (h : κ → EuclideanSpace ℝ μ → ℝ) (x : EuclideanSpace ℝ μ) : ℝ :=
  (∑ i, max 0 (g i x)) + ∑ j, |h j x|

omit [Fintype μ] in
private theorem residual_nonneg (x : EuclideanSpace ℝ μ) : 0 ≤ residual g h x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [Fintype μ] in
private theorem residual_eq_zero_iff (x : EuclideanSpace ℝ μ) :
    residual g h x = 0 ↔ (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0 := by
  rw [residual, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_left _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  simp only [Finset.mem_univ, true_implies, max_eq_left_iff, abs_eq_zero]

omit [Fintype μ] in
private theorem residual_continuousOn (hg : ∀ i, ContinuousOn (g i) X)
    (hh : ∀ j, ContinuousOn (h j) X) : ContinuousOn (residual g h) X :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_const.sup (hg i)).add
    (continuousOn_finsetSum _ fun j _ => (hh j).abs)

omit [Fintype μ] in
private theorem residual_graph_signs
    (hX : HasFinitePolynomialSignDescription (fun x : EuclideanSpace ℝ μ => (x : μ → ℝ)) X)
    (hg : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (g i)))
    (hh : ∀ j, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (h j))) :
    HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (residual g h)) := by
  classical
  let I := ι ⊕ κ
  let Z := (I → ℝ) × (EuclideanSpace ℝ μ × ℝ)
  let a (z : Z) := Sum.elim z.1 (euclideanScalarGraphCoordinates z.2)
  let f : I → EuclideanSpace ℝ μ → ℝ := Sum.elim g h
  have hf : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (f i)) := by
    rintro (i | j)
    · exact hg i
    · exact hh j
  let A (i : I) : Set Z := {z | (z.2.1, z.1 i) ∈ X.graphOn (f i)}
  have hA : HasFinitePolynomialSignDescription a (⋂ i, A i) :=
    HasFinitePolynomialSignDescription.iInter fun i =>
      (hf i).preimage (a := a) (f := fun z => (z.2.1, z.1 i))
        (Sum.elim (fun j => MvPolynomial.X (.inr (.inl j)))
          (fun _ => MvPolynomial.X (.inl i)))
        (by rintro z (j | j) <;> simp [a, euclideanScalarGraphCoordinates])
  have hXa : HasFinitePolynomialSignDescription a {z | z.2.1 ∈ X} :=
    hX.preimage (a := a) (f := fun z => z.2.1) (fun j => MvPolynomial.X (.inr (.inl j)))
      (fun z j => eval_X _)
  let t : MvPolynomial (I ⊕ (μ ⊕ Unit)) ℝ := MvPolynomial.X (.inr (.inr ()))
  let v (i : I) : MvPolynomial (I ⊕ (μ ⊕ Unit)) ℝ := MvPolynomial.X (.inl i)
  let d (mask : I → Bool) : MvPolynomial (I ⊕ (μ ⊕ Unit)) ℝ :=
    ((∑ i : ι, if mask (.inl i) then v (.inl i) else 0) +
      ∑ j : κ, if mask (.inr j) then v (.inr j) else -v (.inr j)) - t
  let s (z : Z) : ℝ := (∑ i : ι, max 0 (z.1 (.inl i))) + ∑ j : κ, |z.1 (.inr j)|
  have hsum : HasFinitePolynomialSignDescription a {z | s z = z.2.2} := by
    apply HasFinitePolynomialSignDescription.of_family (Sum.elim v d)
      (fun signs => signs (.inr (fun i => decide (signs (.inl i) ≠ -1))) = 0)
    intro z
    have hv (i : I) : (v i).eval (a z) = z.1 i := eval_X _
    have ht : t.eval (a z) = z.2.2 := eval_X _
    let mask : I → Bool := fun i => decide (sign (z.1 i) ≠ -1)
    change (s z = z.2.2) ↔
      sign ((d (fun i => decide (sign ((v i).eval (a z)) ≠ -1))).eval (a z)) = 0
    simp only [hv, sign_eq_zero_iff]
    change s z = z.2.2 ↔ (d mask).eval (a z) = 0
    have hd : (d mask).eval (a z) = s z - z.2.2 := by
      dsimp only [d]
      rw [map_sub, ht, map_add, map_sum, map_sum]
      congr 2
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 ≤ z.1 (.inl i)
        · simp [mask, sign_eq_neg_one_iff, hi, hv]
        · simp [mask, sign_eq_neg_one_iff, hi, max_eq_left (le_of_not_ge hi)]
      · apply Finset.sum_congr rfl
        intro j _
        by_cases hj : 0 ≤ z.1 (.inr j)
        · simp [mask, sign_eq_neg_one_iff, hj, hv, abs_of_nonneg hj]
        · simp [mask, sign_eq_neg_one_iff, hj, hv, abs_of_nonpos (le_of_not_ge hj)]
    rw [hd, sub_eq_zero]
  have hDesc := (hXa.inter (hA.inter hsum)).exists_witness
  convert hDesc using 1
  ext z
  rw [mem_graphOn]
  constructor
  · rintro ⟨hx, hr⟩
    refine ⟨fun i => f i z.1, hx, mem_iInter.mpr (fun _ => mem_graphOn.mpr ⟨hx, rfl⟩), hr⟩
  · rintro ⟨y, hx, hy, hr⟩
    have hy' (i : I) : f i z.1 = y i :=
      (mem_graphOn.mp (mem_iInter.mp hy i)).2
    have he (i : ι) : y (.inl i) = g i z.1 := (hy' (.inl i)).symm
    have he' (j : κ) : y (.inr j) = h j z.1 := (hy' (.inr j)).symm
    refine ⟨hx, ?_⟩
    simpa only [mem_ofPred_eq, Prod.fst, Prod.snd, s, he, he', residual] using hr

/-- **Corollary 6.6.4** of [facchinei2003finite] for sets and scalar constraint graphs
with finite polynomial sign descriptions. -/
theorem corollary_6_6_4_of_polynomial_graphOn (hX : IsClosed X)
    (hXP : HasFinitePolynomialSignDescription (fun x : EuclideanSpace ℝ μ => (x : μ → ℝ)) X)
    (hT : IsCompact T)
    (hTP : HasFinitePolynomialSignDescription (fun x : EuclideanSpace ℝ μ => (x : μ → ℝ)) T)
    (hTX : T ⊆ X)
    (hg : ∀ i, ContinuousOn (g i) X) (hh : ∀ j, ContinuousOn (h j) X)
    (hgP : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (g i)))
    (hhP : ∀ j, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (X.graphOn (h j)))
    (hne : {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}.Nonempty) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        c * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ := by
  let r := residual g h
  let S := {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}
  have hS : S = X ∩ r ⁻¹' {0} := by
    ext y
    exact and_congr_right fun _ => (residual_eq_zero_iff y).symm
  have hr := residual_continuousOn hg hh
  have hSc : IsClosed S := hS ▸ hr.preimage_isClosed_of_isClosed hX isClosed_singleton
  have hG := residual_graph_signs hXP hgP hhP
  have hSP : HasFinitePolynomialSignDescription
      (fun x : EuclideanSpace ℝ μ => (x : μ → ℝ)) S := by
    have hpre := hG.preimage (a := fun x : EuclideanSpace ℝ μ => (x : μ → ℝ))
      (f := fun x => (x, (0 : ℝ)))
      (Sum.elim MvPolynomial.X (fun _ => 0))
      (by rintro x (i | i) <;> simp [euclideanScalarGraphCoordinates])
    convert hpre using 1
    ext x
    simp only [hS, mem_inter_iff, mem_preimage, mem_graphOn, mem_singleton_iff, r]
  have hRP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (T.graphOn r) := by
    have hb := hTP.preimage (a := euclideanScalarGraphCoordinates) (f := Prod.fst)
      (fun j => MvPolynomial.X (.inl j)) (fun _ _ => eval_X _)
    convert hb.inter hG using 1
    ext x
    simp only [mem_graphOn, mem_inter_iff, mem_preimage]
    exact ⟨fun hx => ⟨hx.1, hTX hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  obtain ⟨ρ, hρ, N, hN, hbound⟩ :=
    exists_compact_distance_power_comparison_of_polynomial_graphOn
      hSc hne hSP hT hTP (hr.mono hTX) hRP
      (fun x _ => residual_nonneg x) (fun x hx hx0 => ⟨hTX hx, (residual_eq_zero_iff x).mp hx0⟩)
  exact corollary_6_6_4_of_power_comparison hρ hN hbound

/-- **Corollary 6.6.5** of [facchinei2003finite] for convex inequalities with finite
polynomial sign descriptions of their graphs. -/
theorem corollary_6_6_5_of_polynomial_graphOn (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hgP : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (univ.graphOn (g i)))
    (hne : {y | ∀ i, g i y ≤ 0}.Nonempty) (hbdd : IsBounded {y | ∀ i, g i y ≤ 0}) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x,
      infDist x {y | ∀ i, g i y ≤ 0} ≤ c * ((∑ i, max 0 (g i x)) + (∑ i, max 0 (g i x)) ^ γ) := by
  classical
  let h₀ : Fin 0 → EuclideanSpace ℝ μ → ℝ := fun j => j.elim0
  let r (x : EuclideanSpace ℝ μ) := ∑ i, max 0 (g i x)
  have hrc : ∀ i, ContinuousOn (g i) univ := fun i => (hcv i).continuousOn isOpen_univ
  have hr : IsResidual r {y | ∀ i, g i y ≤ 0} :=
    ⟨fun x => Finset.sum_nonneg fun i _ => le_max_left 0 (g i x), fun x => by
      simpa [r, residual, h₀] using (residual_eq_zero_iff (g := g) (h := h₀) x)⟩
  have hcon : Continuous r := continuous_finsetSum _ fun i _ =>
    continuous_const.max (continuousOn_univ.mp (hrc i))
  have hconv : ConvexOn ℝ univ r := by
    unfold r
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((convexOn_const (0 : ℝ) convex_univ).sup (hcv i)).add ih
  refine corollary_6_6_5_of_compact_bounds hne hbdd hr hcon hconv fun U hU => ?_
  obtain ⟨R, hUR⟩ := hU.isBounded.subset_closedBall (0 : EuclideanSpace ℝ μ)
  have hUniv := HasFinitePolynomialSignDescription.univ
    (fun x : EuclideanSpace ℝ μ => (x : μ → ℝ))
  have hB := HasFinitePolynomialSignDescription.closedBall (0 : EuclideanSpace ℝ μ)
    (le_max_left 0 R)
  obtain ⟨c, hc, γ, hγ, hb⟩ := corollary_6_6_4_of_polynomial_graphOn (h := h₀)
    isClosed_univ hUniv (isCompact_closedBall _ _) hB (subset_univ _) hrc (fun j => j.elim0)
    hgP (fun j => j.elim0) (by simpa using hne)
  exact ⟨c, hc, γ, hγ, fun x hx => by
    have hxB : x ∈ closedBall 0 (max 0 R) :=
      mem_closedBall.mpr ((hUR hx : dist x 0 ≤ R).trans (le_max_right _ _))
    simpa [r, h₀] using hb x hxB⟩

section ImplicitComplementarity

variable {n m p : ℕ}

local notation "J" => ((Fin n ⊕ Fin n) ⊕ Fin m)
local notation "U" => EuclideanSpace ℝ J
local notation "W" => EuclideanSpace ℝ (Fin p)

set_option maxHeartbeats 450000 in
-- Coordinate-block norm comparisons and elimination signatures require additional elaboration.
/-- **Proposition 6.6.6** of [facchinei2003finite] when each coordinate graph of the
implicit map has a finite polynomial sign description. The test set is arbitrary compact. -/
theorem proposition_6_6_6_of_polynomial_coordinate_graphOn {H : U → W} {T : Set U}
    (hH : Continuous H)
    (hHP : ∀ j, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (univ.graphOn fun x => H x j))
    (hne : (implicitOrthantSolutions H).Nonempty) (hT : IsCompact T) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x (implicitOrthantSolutions H) ≤ c * (implicitOrthantResidual H x) ^ γ := by
  classical
  let g (i : Fin n ⊕ Fin n) (x : U) := -x (.inl i)
  let h : Fin p ⊕ Unit → U → ℝ := Sum.elim (fun i x => H x i)
    (fun _ x => inner ℝ (implicitPrimalBlock x) (implicitDualBlock x))
  let q (i : Fin n ⊕ Fin n) : MvPolynomial J ℝ := -MvPolynomial.X (.inl i)
  let d : MvPolynomial J ℝ :=
    ∑ i : Fin n, MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inl (.inr i))
  have hP (x : U) (i : Fin n) : implicitPrimalBlock x i = x (.inl (.inl i)) := rfl
  have hD (x : U) (i : Fin n) : implicitDualBlock x i = x (.inl (.inr i)) := rfl
  have hd (x : U) : d.eval x = h (.inr ()) x := by
    simp [d, h, PiLp.inner_apply, hP, hD, mul_comm]
  have hU := HasFinitePolynomialSignDescription.univ (fun x : U => (x : J → ℝ))
  have hgP : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (univ.graphOn (g i)) := fun i => by
    simpa only [q, map_neg, eval_X, g] using hU.graphOn_eval (q i)
  have hhP : ∀ i, HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (univ.graphOn (h i)) := by
    rintro (i | ⟨⟩)
    · exact hHP i
    · simpa only [hd] using hU.graphOn_eval d
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i : J)).continuous.neg
  have hhc : ∀ i, Continuous (h i) := by
    rintro (i | ⟨⟩)
    · exact (EuclideanSpace.proj i).continuous.comp hH
    · exact implicitPrimalBlock.continuous.inner implicitDualBlock.continuous
  have hS : {y ∈ (univ : Set U) | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} =
      implicitOrthantSolutions H := by
    ext x
    rw [← (isResidual_implicitOrthantResidual H).2 x]
    simp only [mem_ofPred_eq, mem_univ, true_and, implicitOrthantResidual]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (abs_nonneg _),
      add_eq_zero_iff_of_nonneg (by positivity) (norm_nonneg _),
      add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)]
    simp only [norm_eq_zero, abs_eq_zero]
    have hN (u : EuclideanSpace ℝ (Fin n)) :
        negativePart u = 0 ↔ ∀ i, 0 ≤ u i := by
      rw [PiLp.ext_iff]
      simp only [negativePart_apply, PiLp.zero_apply, max_eq_left_iff, neg_nonpos]
    simp only [hN, g, h, Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_const,
      neg_nonpos, hP, hD, PiLp.ext_iff, PiLp.zero_apply, and_assoc, and_left_comm]
  obtain ⟨R, hTR⟩ := hT.isBounded.subset_closedBall (0 : U)
  have hB := HasFinitePolynomialSignDescription.closedBall (0 : U) (le_max_left 0 R)
  obtain ⟨c, hc, γ, hγ, hb⟩ := corollary_6_6_4_of_polynomial_graphOn isClosed_univ hU
    (isCompact_closedBall _ _) hB (subset_univ _) (fun i => (hgc i).continuousOn)
    (fun i => (hhc i).continuousOn) hgP hhP (hS.symm ▸ hne)
  rw [hS] at hb
  let C : ℝ := (Fintype.card (Fin n ⊕ Fin n) : ℝ) + Fintype.card (Fin p ⊕ Unit)
  have hC : 0 < C := by
    simp only [C, Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    positivity
  refine ⟨c * C ^ γ, mul_pos hc (Real.rpow_pos_of_pos hC _), γ, hγ, fun x hx => ?_⟩
  let r := implicitOrthantResidual H x
  have hr : 0 ≤ r := (isResidual_implicitOrthantResidual H).1 x
  have hgR (i : Fin n ⊕ Fin n) : max 0 (g i x) ≤ r := by
    rcases i with i | i
    · have he := PiLp.norm_apply_le (negativePart (implicitPrimalBlock x)) i
      simp only [Real.norm_eq_abs, negativePart_apply, hP] at he
      have he' := (le_abs_self _).trans he
      dsimp [g, r, implicitOrthantResidual]
      linarith [norm_nonneg (H x), norm_nonneg (negativePart (implicitDualBlock x)),
        abs_nonneg (inner ℝ (implicitPrimalBlock x) (implicitDualBlock x))]
    · have he := PiLp.norm_apply_le (negativePart (implicitDualBlock x)) i
      simp only [Real.norm_eq_abs, negativePart_apply, hD] at he
      have he' := (le_abs_self _).trans he
      dsimp [g, r, implicitOrthantResidual]
      linarith [norm_nonneg (H x), norm_nonneg (negativePart (implicitPrimalBlock x)),
        abs_nonneg (inner ℝ (implicitPrimalBlock x) (implicitDualBlock x))]
  have hhR (i : Fin p ⊕ Unit) : |h i x| ≤ r := by
    rcases i with i | ⟨⟩
    · have he := PiLp.norm_apply_le (H x) i
      rw [Real.norm_eq_abs] at he
      dsimp [h, r, implicitOrthantResidual]
      linarith [norm_nonneg (negativePart (implicitPrimalBlock x)),
        norm_nonneg (negativePart (implicitDualBlock x)),
        abs_nonneg (inner ℝ (implicitPrimalBlock x) (implicitDualBlock x))]
    · dsimp [h, r, implicitOrthantResidual]
      linarith [norm_nonneg (H x), norm_nonneg (negativePart (implicitPrimalBlock x)),
        norm_nonneg (negativePart (implicitDualBlock x))]
  have hsum : residual g h x ≤ C * r := by
    calc
      _ ≤ (∑ _ : Fin n ⊕ Fin n, r) + ∑ _ : Fin p ⊕ Unit, r :=
        add_le_add (Finset.sum_le_sum fun i _ => hgR i) (Finset.sum_le_sum fun i _ => hhR i)
      _ = _ := by simp [C, nsmul_eq_mul, add_mul]
  calc
    _ ≤ c * residual g h x ^ γ := hb x
      (mem_closedBall.mpr ((hTR hx : dist x 0 ≤ R).trans (le_max_right _ _)))
    _ ≤ c * (C * r) ^ γ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (residual_nonneg _) hsum hγ.le) hc.le
    _ = _ := by rw [Real.mul_rpow hC.le hr, mul_assoc]

end ImplicitComplementarity

end FacchineiPang.Chapter06
