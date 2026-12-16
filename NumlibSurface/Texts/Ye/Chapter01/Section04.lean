/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.LiminfLimsup
import Numlib.Nonlinear.Order

/-!
# Ye, Section 1.4: Algorithms and computation models

The order and ratio of convergence in [ye1997interior] are defined by the limsup of
successive error ratios. All limsups and the order supremum are taken in the
extended real line. At a zero denominator, the ratio is zero if the next error
is zero and infinite if the next error is nonzero. This includes finite
termination and keeps the finite-limsup criterion equivalent to an eventual
error bound, even for sequences with zero terms.

## Deviations from the source

* **Definition 1.1** (reading). At a zero error the successive ratio is $0$ or $+\infty$, and the
  limsup and the supremum are taken in the extended reals. See `Ye.convergenceOrder`.
-/

namespace Ye

open Filter Topology MeasureTheory

/-- **§1.4.1** of [ye1997interior]. Worst-case cost on instances of a fixed size. -/
noncomputable def worstCaseComplexity {Z : Type*} (cost : Z → ℕ) (instances : Set Z) :
    WithTop ℕ :=
  sSup ((fun z ↦ (cost z : WithTop ℕ)) '' instances)

/-- **§1.4.3** of [ye1997interior]. Average cost with respect to a probability distribution. -/
noncomputable def averageComplexity {Z : Type*} [MeasurableSpace Z]
    (cost : Z → ℝ) (μ : Measure Z) [IsProbabilityMeasure μ] : ℝ :=
  ∫ z, cost z ∂μ

/-- The ratio of the next error to the current error raised to the power $p$. -/
noncomputable def convergenceRatio (r : ℕ → ℝ) (p : ℝ) (k : ℕ) : EReal :=
  if |r k| ^ p = 0 ∧ r (k + 1) ≠ 0 then ⊤ else
    ((|r (k + 1)| / |r k| ^ p : ℝ) : EReal)

private theorem convergenceRatio_le_iff (r : ℕ → ℝ) (p : ℝ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    convergenceRatio r p k ≤ (C : EReal) ↔ |r (k + 1)| ≤ C * |r k| ^ p := by
  by_cases hden : |r k| ^ p = 0
  · by_cases hnext : r (k + 1) = 0
    · simp [convergenceRatio, hden, hnext, hC]
    · simp [convergenceRatio, hden, hnext, (abs_pos.mpr hnext).not_ge]
  · have hpos : 0 < |r k| ^ p := lt_of_le_of_ne (Real.rpow_nonneg (abs_nonneg _) _) (Ne.symm hden)
    simpa [convergenceRatio, hden] using
      (div_le_iff₀ hpos : |r (k + 1)| / |r k| ^ p ≤ C ↔ _)

/-- An extended-real ratio has finite upper limit exactly when the sequence
satisfies an eventual error estimate of the same order. -/
theorem limsup_convergenceRatio_lt_top_iff (r : ℕ → ℝ) (p : ℝ) :
    limsup (convergenceRatio r p) atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, |r (k + 1)| ≤ C * |r k| ^ p := by
  constructor
  · intro hlim
    let L := limsup (convergenceRatio r p) atTop
    let C := max 0 L.toReal + 1
    have hC : 0 < C := by dsimp [C]; linarith [le_max_left 0 L.toReal]
    have hLC : L < (C : EReal) := by
      refine (EReal.le_coe_toReal hlim.ne).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
      dsimp [C]
      linarith [le_max_right 0 L.toReal]
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hLC] with k hk
    exact (convergenceRatio_le_iff r p k hC.le).mp hk.le
  · rintro ⟨C, hC, h⟩
    have hratio : ∀ᶠ k in atTop, convergenceRatio r p k ≤ (C : EReal) :=
      h.mono fun k hk ↦ (convergenceRatio_le_iff r p k hC.le).mpr hk
    exact (limsup_le_of_le (by isBoundedDefault) hratio).trans_lt (EReal.coe_lt_top C)

/-- **Definition 1.1** of [ye1997interior]. For an error sequence converging to zero,
its order is the supremum of the nonnegative exponents with finite ratio limsup.

**Reading.** The source does not say how to read the ratio $|r^{k+1}|/|r^k|^p$ when
$r^k = 0$. Here the ratio is $0$ if $r^{k+1} = 0$ and $+\infty$ otherwise
(`Ye.convergenceRatio`), and the limsup and the supremum are taken in the extended reals. With
this reading a finite limsup is equivalent to an eventual error bound, also for sequences that
terminate. -/
noncomputable def convergenceOrder (r : ℕ → ℝ) : EReal :=
  sSup {p : EReal | ∃ q : ℝ, p = (q : EReal) ∧ 0 ≤ q ∧ limsup (convergenceRatio r q) atTop < ⊤}

/-- **Definition 1.2** of [ye1997interior]. Quadratic convergence to zero means
that the quadratic successive-error ratio has finite limsup. -/
def ConvergesQuadratically (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop (𝓝 0) ∧ limsup (convergenceRatio r 2) atTop < ⊤

/-- **Definition 1.3** of [ye1997interior]. Linear convergence to zero with ratio
$\beta<1$ means that the limsup of the successive-error ratio equals $\beta$. -/
def ConvergesLinearlyWith (r : ℕ → ℝ) (β : ℝ) : Prop :=
  Tendsto r atTop (𝓝 0) ∧ limsup (convergenceRatio r 1) atTop = (β : EReal) ∧ β < 1

/-- **Definition 1.2** of [ye1997interior] in the eventual estimate formulation. -/
theorem convergesQuadratically_iff_convergesWithOrder (r : ℕ → ℝ) :
    ConvergesQuadratically r ↔ ConvergesWithOrder r 0 2 := by
  simp only [ConvergesQuadratically, ConvergesWithOrder, limsup_convergenceRatio_lt_top_iff,
    sub_zero, Real.norm_eq_abs]

end Ye
