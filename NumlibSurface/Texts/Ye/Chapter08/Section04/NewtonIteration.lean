/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonNeighborhood
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ye, Section 8.4.4: Iteration of the homogeneous MCP method

Starting from the all-ones pair, the homogeneous method stays in its
central neighborhood. Its complementarity mean and residual have the
same exact geometric rate [ye1997interior]. Relative error tolerances are
measured against the initial errors. Absolute error tolerances carry the
initial error scale inside their logarithmic iteration bound.
-/

open Set Filter Bornology Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))
local notation "N" => (Fintype.card (n ⊕ Unit) : ℝ)
local notation "e" => homogeneousMcpOnes

/-- The residual forcing of the homogeneous MCP iteration in Theorem 8.29. -/
noncomputable def homogeneousMcpRunForcing (n : Type*) [Fintype n] (v : ℝ → ℝ) : ℝ :=
  homogeneousMcpNeighborhoodRadius v / Real.sqrt (Fintype.card (n ⊕ Unit))

/-- The retained fraction of the gap and residual in each full step. -/
noncomputable def homogeneousMcpRunRate (n : Type*) [Fintype n] (v : ℝ → ℝ) : ℝ :=
  1 - homogeneousMcpRunForcing n v

/-- A run starts at the all-ones pair and takes a full corrected Newton
step with the parameters of Theorem 8.29 at each iteration. -/
structure IsHomogeneousMcpRun (f : V → V) (v : ℝ → ℝ) (p : ℕ → W × W) : Prop where
  start : p 0 = (e, e)
  step (k : ℕ) : ∃ d, homogeneousMcpNewtonSystem f (p k)
      (homogeneousMcpRunForcing n v) (homogeneousMcpRunRate n v) d ∧
    p (k + 1) = homogeneousMcpStep f (p k) d 1

private theorem ones_mem_positiveOrthant : (e : W) ∈ W₊ :=
  mem_interior_nonnegOrthant_iff.mpr fun _ => one_pos

/-- The initial complementarity gap of the all-ones pair is $n+1$. -/
theorem homogeneousMcp_initial_gap : ⟪(e : W), e⟫ = N := by
  rw [inner_eq_sum_coordProduct]
  simp

private theorem ones_mean : homogeneousMcpMean ((e : W), e) = 1 := by
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [homogeneousMcpMean, homogeneousMcp_initial_gap, div_self hN.ne']

private theorem ones_mem_homogeneousMcpNeighborhood (β : ℝ) (hβ : 0 ≤ β) :
    ((e : W), e) ∈ homogeneousMcpNeighborhood β := by
  have hprod : coordProduct (e : W) e = e := by
    ext i
    change (1 : ℝ) * 1 = 1
    norm_num
  refine ⟨⟨ones_mem_positiveOrthant, ones_mem_positiveOrthant⟩, ?_⟩
  change ‖coordProduct (e : W) e - homogeneousMcpMean ((e : W), e) • e‖ ≤ _
  simpa only [hprod, ones_mean, one_smul, sub_self, norm_zero, mul_one] using hβ

/-- A verified modulus gives a positive neighborhood radius at most one third. -/
theorem homogeneousMcpRun_radius_bounds {f : V → V} {v : ℝ → ℝ}
    (hv : IsScaledLipschitz (homogeneousMcpField f) v) :
    0 < homogeneousMcpNeighborhoodRadius v ∧ homogeneousMcpNeighborhoodRadius v ≤ 1 / 3 := by
  let q := Real.sqrt 2 / 2
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    have hq₀ : 0 < q := by dsimp [q]; positivity
    have hsq : q ^ 2 = 1 / 2 := by
      dsimp only [q]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact ⟨hq₀, (sq_lt_sq₀ hq₀.le zero_le_one).mp (by rw [hsq]; norm_num)⟩
  have hB := (hv.2.2 q hq).1
  have hd : 0 < 3 + 4 * v q := by linarith only [hB]
  change 0 < 1 / (3 + 4 * v q) ∧ 1 / (3 + 4 * v q) ≤ 1 / 3
  exact ⟨one_div_pos.mpr hd,
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hB])⟩

/-- The synchronized rate of a verified run lies strictly between zero and one. -/
theorem homogeneousMcpRunRate_bounds {f : V → V} {v : ℝ → ℝ}
    (hv : IsScaledLipschitz (homogeneousMcpField f) v) :
    0 < homogeneousMcpRunRate n v ∧ homogeneousMcpRunRate n v < 1 := by
  obtain ⟨hβ, hβ₃⟩ := homogeneousMcpRun_radius_bounds hv
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hr₁ : 1 ≤ Real.sqrt N := by
    apply (sq_le_sq₀ zero_le_one hr.le).1
    rwa [one_pow, Real.sq_sqrt hN.le]
  have hη : 0 < homogeneousMcpRunForcing n v := div_pos hβ hr
  have hη₃ : homogeneousMcpRunForcing n v ≤ 1 / 3 := by
    change homogeneousMcpNeighborhoodRadius v / Real.sqrt N ≤ _
    apply (div_le_iff₀ hr).2
    exact hβ₃.trans (le_mul_of_one_le_right (by norm_num) hr₁)
  change 0 < 1 - homogeneousMcpRunForcing n v ∧ 1 - homogeneousMcpRunForcing n v < 1
  constructor <;> linarith only [hη, hη₃]

/-- Every run with a verified modulus stays strictly positive and remains
in the central neighborhood. -/
theorem IsHomogeneousMcpRun.mem_neighborhood {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (k : ℕ) :
    p k ∈ homogeneousMcpNeighborhood (homogeneousMcpNeighborhoodRadius v) := by
  induction k with
  | zero =>
    rw [hr.start]
    exact ones_mem_homogeneousMcpNeighborhood _ (homogeneousMcpRun_radius_bounds hv).1.le
  | succ k hk =>
    obtain ⟨d, hd, he⟩ := hr.step k
    rw [he]
    exact (theorem_8_29 hv hmono hk hd).1

/-- The all-ones starting point admits a full homogeneous MCP run.
Each step is obtained from the unique Newton direction. -/
theorem exists_homogeneousMcpRun {f : V → V} {v : ℝ → ℝ}
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ p : ℕ → W × W, IsHomogeneousMcpRun f v p := by
  let β := homogeneousMcpNeighborhoodRadius v
  let S := homogeneousMcpNeighborhood (n := n) β
  have hstep (p : S) :
      ∃ p' : S, ∃ d,
        homogeneousMcpNewtonSystem f p.val (homogeneousMcpRunForcing n v)
          (homogeneousMcpRunRate n v) d ∧
        p'.val = homogeneousMcpStep f p.val d 1 := by
    obtain ⟨d, hd, _⟩ := homogeneousMcpNewtonSystem_existsUnique hf hmono p.2.1
      (homogeneousMcpRunForcing n v) (homogeneousMcpRunRate n v)
    exact ⟨⟨homogeneousMcpStep f p.val d 1, (theorem_8_29 hv hmono p.2 hd).1⟩, d, hd, rfl⟩
  let next (p : S) : S := Classical.choose (hstep p)
  let p : ℕ → S := Nat.rec ⟨(e, e), ones_mem_homogeneousMcpNeighborhood β
    (homogeneousMcpRun_radius_bounds hv).1.le⟩ (fun _ s => next s)
  exact ⟨fun k => (p k).val, ⟨rfl, fun k => Classical.choose_spec (hstep (p k))⟩⟩

/-- The original field's scaled Lipschitz condition supplies a run with
the verified global modulus from Theorem 8.25(iii). -/
theorem exists_homogeneousMcpRun_of_scaledLipschitz {f : V → V} {v : ℝ → ℝ}
    (hv : IsScaledLipschitz f v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ p : ℕ → W × W, IsHomogeneousMcpRun f (globalHomogeneousMcpModulus v) p :=
  exists_homogeneousMcpRun hv.1 (theorem_8_25_iii_global hv) hmono

/-- The mean coordinate product and residual of the all-ones run decay
by the exact same geometric factor. -/
theorem IsHomogeneousMcpRun.geometric {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (k : ℕ) :
    homogeneousMcpMean (p k) = homogeneousMcpRunRate n v ^ k ∧
      homogeneousMcpResidual f (p k) =
        (homogeneousMcpRunRate n v ^ k) • homogeneousMcpResidual f (e, e) := by
  induction k with
  | zero => rw [hr.start, pow_zero, ones_mean, one_smul]; exact ⟨rfl, rfl⟩
  | succ k hk =>
    obtain ⟨d, hd, he⟩ := hr.step k
    have hx := (hr.mem_neighborhood hv hmono k).1.1
    have hs := homogeneousMcpStep_synchronized hx
      (hf _ (normalize_mem_positiveOrthant hx)) hd 1
    change homogeneousMcpMean (p (k + 1)) = homogeneousMcpRunRate n v ^ (k + 1) ∧ _
    rw [he, pow_succ]
    have hs₁ := hs.1
    have hs₂ := hs.2
    rw [one_mul] at hs₁ hs₂
    change homogeneousMcpResidual f (homogeneousMcpStep f (p k) d 1) =
      homogeneousMcpRunRate n v • homogeneousMcpResidual f (p k) at hs₁
    change homogeneousMcpMean (homogeneousMcpStep f (p k) d 1) =
      homogeneousMcpRunRate n v * homogeneousMcpMean (p k) at hs₂
    rw [hs₂, hk.1, hs₁, hk.2, smul_smul, mul_comm (homogeneousMcpRunRate n v)]
    exact ⟨rfl, rfl⟩

/-- The gap and the norm of the residual are their initial magnitudes
times the same geometric factor. -/
theorem IsHomogeneousMcpRun.errors {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (k : ℕ) :
    ⟪(p k).1, (p k).2⟫ = N * homogeneousMcpRunRate n v ^ k ∧
      ‖homogeneousMcpResidual f (p k)‖ =
        ‖homogeneousMcpResidual f (e, e)‖ * homogeneousMcpRunRate n v ^ k := by
  obtain ⟨hμ, hr'⟩ := hr.geometric hf hv hmono k
  rw [← homogeneousMcp_card_mul_mean (p k), hμ, hr', norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (homogeneousMcpRunRate_bounds hv).1.le _)]
  exact ⟨rfl, mul_comm _ _⟩


/-- Both error magnitudes converge to zero with the verified run rate. -/
theorem IsHomogeneousMcpRun.tendsto_errors_zero {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    Tendsto (fun k => ⟪(p k).1, (p k).2⟫) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖homogeneousMcpResidual f (p k)‖) atTop (𝓝 0) := by
  obtain ⟨hγ, hγ₁⟩ := homogeneousMcpRunRate_bounds hv
  have hdec := tendsto_pow_atTop_nhds_zero_of_lt_one hγ.le hγ₁
  have hg := (tendsto_const_nhds (x := N)).mul hdec
  have hs := (tendsto_const_nhds (x := ‖homogeneousMcpResidual f (e, e)‖)).mul hdec
  rw [mul_zero] at hg hs
  exact ⟨hg.congr fun k => (hr.errors hf hv hmono k).1.symm,
    hs.congr fun k => (hr.errors hf hv hmono k).2.symm⟩

private theorem scaled_geometric_at_ceil_le {η M ε : ℝ}
    (hη : 0 < η) (hγ : 0 ≤ 1 - η) (hM : 0 < M) (hε : 0 < ε) :
    M * (1 - η) ^ ⌈Real.log (M / ε) / η⌉₊ ≤ ε := by
  let k : ℕ := ⌈Real.log (M / ε) / η⌉₊
  have hk : Real.log (M / ε) ≤ (k : ℝ) * η :=
    (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have hγexp : 1 - η ≤ Real.exp (-η) := by
    linarith only [Real.add_one_le_exp (-η)]
  have hexp : (1 - η) ^ k ≤ Real.exp (-(k : ℝ) * η) :=
    (pow_le_pow_left₀ hγ hγexp k).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hcomp := Real.exp_le_exp.mpr (show -(k : ℝ) * η ≤ -Real.log (M / ε) by
    linarith only [hk])
  change M * (1 - η) ^ k ≤ ε
  calc
    _ ≤ M * Real.exp (-(k : ℝ) * η) := mul_le_mul_of_nonneg_left hexp hM.le
    _ ≤ M * Real.exp (-Real.log (M / ε)) := mul_le_mul_of_nonneg_left hcomp hM.le
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hM hε), inv_div]
      field_simp

/-- Both errors can be reduced by the same factor $\epsilon$ within
$\lceil(\sqrt{n+1}/\beta)\log(1/\epsilon)\rceil$ steps. The reference
magnitudes are the gap and residual norm at the all-ones start. -/
theorem IsHomogeneousMcpRun.relative_complexity {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ ⌈Real.log (1 / ε) / homogeneousMcpRunForcing n v⌉₊,
      ⟪(p k).1, (p k).2⟫ ≤ ε * N ∧
        ‖homogeneousMcpResidual f (p k)‖ ≤ ε * ‖homogeneousMcpResidual f (e, e)‖ := by
  let η := homogeneousMcpRunForcing n v
  let k := ⌈Real.log (1 / ε) / η⌉₊
  have hγ := homogeneousMcpRunRate_bounds hv
  have hη : 0 < η := by
    have h := hγ.2
    change 1 - η < 1 at h
    linarith only [h]
  have hk : homogeneousMcpRunRate n v ^ k ≤ ε := by
    change (1 - η) ^ ⌈Real.log (1 / ε) / η⌉₊ ≤ ε
    simpa only [one_mul] using scaled_geometric_at_ceil_le hη hγ.1.le zero_lt_one hε
  refine ⟨k, le_rfl, ?_⟩
  obtain ⟨hg, hs⟩ := hr.errors hf hv hmono k
  rw [hg, hs, mul_comm ε N, mul_comm ε ‖homogeneousMcpResidual f (e, e)‖]
  exact ⟨mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hk (norm_nonneg _)⟩

/-- The unscaled gap and residual norm are both at most $\epsilon$ within
$\lceil(\sqrt{n+1}/\beta)\log(M/\epsilon)\rceil$ steps, where $M$ is
the larger initial error magnitude. -/
theorem IsHomogeneousMcpRun.absolute_complexity {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) {ε : ℝ} (hε : 0 < ε) :
    let M := max N ‖homogeneousMcpResidual f (e, e)‖
    ∃ k ≤ ⌈Real.log (M / ε) / homogeneousMcpRunForcing n v⌉₊,
      ⟪(p k).1, (p k).2⟫ ≤ ε ∧ ‖homogeneousMcpResidual f (p k)‖ ≤ ε := by
  let M := max N ‖homogeneousMcpResidual f (e, e)‖
  let η := homogeneousMcpRunForcing n v
  let k := ⌈Real.log (M / ε) / η⌉₊
  have hM : 0 < M := (Nat.cast_pos.mpr Fintype.card_pos).trans_le (le_max_left _ _)
  have hγ := homogeneousMcpRunRate_bounds hv
  have hη : 0 < η := by
    have h := hγ.2
    change 1 - η < 1 at h
    linarith only [h]
  have hk : M * homogeneousMcpRunRate n v ^ k ≤ ε :=
    scaled_geometric_at_ceil_le hη hγ.1.le hM hε
  change ∃ j ≤ k, ⟪(p j).1, (p j).2⟫ ≤ ε ∧ ‖homogeneousMcpResidual f (p j)‖ ≤ ε
  refine ⟨k, le_rfl, ?_⟩
  obtain ⟨hg, hs⟩ := hr.errors hf hv hmono k
  have hpow := pow_nonneg hγ.1.le k
  rw [hg, hs]
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hpow).trans hk,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow).trans hk⟩

end Ye
