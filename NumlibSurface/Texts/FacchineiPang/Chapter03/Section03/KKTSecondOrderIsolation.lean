/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.KKTDirection
import Numlib.Optimization.Optimality.Approximate
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.KKTIsolation

/-!
# Isolation from homogeneous KKT linearizations
-/

open Constrained Filter InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n p m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin p → ℝ) × (Fin m → ℝ))

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

local notation "K" => equation_1_3_4 h g
local notation "C" => viCriticalCone K F x
local notation "D" a => fderiv ℝ (fun y => vectorLagrangian F h g y a.1 a.2) x

private theorem eq_of_eventually_eq {X : Type*} [TopologicalSpace X] {x : X}
    {P : X → Prop} (hx : P x) (h : ∀ᶠ y in 𝓝 x, P y → y = x) :
    ∃ U ∈ 𝓝 x, {y | P y} ∩ U = {x} := by
  refine ⟨_, h, ?_⟩
  ext y
  exact ⟨fun hy => mem_singleton_iff.mpr (hy.2 hy.1),
    fun hy => (mem_singleton_iff.mp hy).symm ▸ ⟨hx, mem_of_mem_nhds h⟩⟩

private theorem isIsolated_of_kkt_directions {P : E → Prop} (hx : x ∈ K)
    (hF : DifferentiableAt ℝ F x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hR : ∀ a ∈ viKKTMultiplierSet h g F x, ∀ v,
      Complementarity.IsSolution C (D a) v → v = 0)
    (hseq : ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, P (u k)) →
      ∃ (p : ℕ → M) (B : ℝ), ∀ᶠ k in atTop,
        IsVIKKTPoint F h g (u k) (p k).1 (p k).2 ∧ p k ∈ closedBall 0 B) :
    ∀ᶠ y in 𝓝 x, P y → y = x := by
  by_contra he
  have hfreq : ∃ᶠ y in 𝓝 x, P y ∧ y ≠ x :=
    (not_eventually.mp he).mono fun _ hy => not_imp.mp hy
  obtain ⟨u, hu, hpu⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨p, B, hKKT⟩ := hseq u hu fun k => (hpu k).1
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_closedBall (0 : M) B).tendsto_subseq'
    (hKKT.mono fun _ hk => hk.2).frequently
  have hφat := hφ.tendsto_atTop
  have hup := hu.comp hφat
  have hKKTp := hφat.eventually (hKKT.mono fun _ hk => hk.1)
  have hbase : a ∈ viKKTMultiplierSet h g F x :=
    isVIKKTPoint_of_tendsto_primal_multiplier hx hup ha (fun j => (hh j).of_le (by norm_num))
      (fun i => (hg i).of_le (by norm_num)) hF.continuousAt.continuousWithinAt hKKTp
  obtain ⟨v, hv, hvC⟩ := exists_unit_critical_direction_of_convergent_kkt hx hup ha
    (fun k => (hpu (φ k)).2) hKKTp hF hh hg
  simp [hR a hbase v hvC] at hv

/-- **Theorem 3.3.12(a)** of [facchinei2003finite]. The sequentially bounded
constraint qualification and trivial homogeneous critical problems imply primal isolation. -/
theorem theorem_3_3_12_a (hq : HasFixedVISBCQAt F h g x)
    (hF : DifferentiableAt ℝ F x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hR : ∀ a ∈ viKKTMultiplierSet h g F x, ∀ v,
      Complementarity.IsSolution C (D a) v → v = 0) :
    definition_3_3_1 K F x := by
  obtain ⟨hx, hbounded⟩ := hq
  exact eq_of_eventually_eq hx (isIsolated_of_kkt_directions
    (isVariationalInequalitySolution_zero_zero_iff.mp hx).1 hF hh hg hR (by
      intro u hu hsu
      obtain ⟨p, hp, hKKT⟩ := hbounded u hsu hu
      obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : M)).mp hp
      exact ⟨p, B, hKKT.mono fun k hk => ⟨hk, hB (mem_range_self k)⟩⟩))

/-- **Theorem 3.3.12(b)** of [facchinei2003finite]. Under the homogeneous
critical-cone condition, local isolation of a KKT triple is equivalent to
uniqueness of the multiplier pair at its primal vector. -/
theorem theorem_3_3_12_b {a : M}
    (hF : DifferentiableAt ℝ F x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hR : ∀ v, Complementarity.IsSolution C (D a) v → v = 0) :
    IsIsolatedVIKKTPoint F h g x a ↔ viKKTMultiplierSet h g F x = {a} := by
  refine ⟨theorem_3_3_12_b_multiplier_unique, fun ha => ?_⟩
  have hbase : a ∈ viKKTMultiplierSet h g F x := ha ▸ mem_singleton a
  have hk : IsVIKKTPoint F h g x a.1 a.2 := hbase
  refine ⟨hk, ?_⟩
  by_contra he
  have hfreq : ∃ᶠ z : E × M in 𝓝 (x, a),
      IsVIKKTPoint F h g z.1 z.2.1 z.2.2 ∧ z ≠ (x, a) :=
    (not_eventually.mp he).mono fun _ hz => not_imp.mp hz
  obtain ⟨z, hz, hzK⟩ := exists_seq_forall_of_frequently hfreq
  have hne (k : ℕ) : (z k).1 ≠ x := by
    intro he
    have hmem : (z k).2 ∈ viKKTMultiplierSet h g F x := he ▸ (hzK k).1
    rw [ha, mem_singleton_iff] at hmem
    exact (hzK k).2 (Prod.ext he hmem)
  obtain ⟨v, hv, hvC⟩ := exists_unit_critical_direction_of_convergent_kkt hk.mem_feasible
    ((continuous_fst.tendsto (x, a)).comp hz) ((continuous_snd.tendsto (x, a)).comp hz)
    hne (Eventually.of_forall fun k => (hzK k).1) hF hh hg
  simp [hR v hvC] at hv

private theorem nlp_hasFDerivAt_lagrangian {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) (hh : ∀ j, DifferentiableAt ℝ (h j) y)
    (hg : ∀ i, DifferentiableAt ℝ (g i) y) (a : M) :
    HasFDerivAt (kktLagrangian f h g a.1 a.2)
      (toDual ℝ E (vectorLagrangian (gradient f) h g y a.1 a.2)) y := by
  simpa only [vectorLagrangian, map_add, map_sum, map_smul, toDual_gradient] using
    (hasFDerivAt_kktLagrangian (l := a.1) (μ := a.2) hf.hasFDerivAt
      (fun j => (hh j).hasFDerivAt) (fun i => (hg i).hasFDerivAt))

private theorem nlp_hessian_eq_vectorLagrangian_derivative {f : E → ℝ} (a : M)
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) :
    hessianOperator (kktLagrangian f h g a.1 a.2) x =
      fderiv ℝ (fun y => vectorLagrangian (gradient f) h g y a.1 a.2) x := by
  unfold hessianOperator
  apply Filter.EventuallyEq.fderiv_eq
  have hf' := hf.eventually (by decide)
  have hh' := Filter.eventually_all.mpr fun j => (hh j).eventually (by decide)
  have hg' := Filter.eventually_all.mpr fun i => (hg i).eventually (by decide)
  filter_upwards [hf', hh', hg'] with y hyf hyh hyg
  exact (hasGradientAt_iff_hasFDerivAt.mpr (nlp_hasFDerivAt_lagrangian
    (hyf.differentiableAt (by norm_num)) (fun j => (hyh j).differentiableAt (by norm_num))
    (fun i => (hyg i).differentiableAt (by norm_num)) a)).gradient

/-- **Proposition 3.3.19** of [facchinei2003finite]. At an MFCQ stationary point,
if each homogeneous critical-cone quadratic problem has only the zero stationary
direction, then the primal stationary point is isolated. The quadratic stationarity
condition is expressed by its conic complementarity system. -/
theorem proposition_3_3_19 {f : E → ℝ} (hx : equation_1_3_3 K f x)
    (hq : IsMFCQPoint h g x) (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hR : ∀ a ∈ viKKTMultiplierSet h g (gradient f) x, ∀ v,
      Complementarity.IsSolution (viCriticalCone K (gradient f) x)
        (hessianOperator (kktLagrangian f h g a.1 a.2) x) v → v = 0) :
    definition_3_3_16 K f x := by
  have hdf := (hasFDerivAt_gradient_hessianOperator hf).differentiableAt
  have hhc : ∀ j, ContDiffAt ℝ 1 (h j) x := fun j => (hh j).of_le (by norm_num)
  have hgc : ∀ i, ContDiffAt ℝ 1 (g i) x := fun i => (hg i).of_le (by norm_num)
  have hR' (a : M) (ha : a ∈ viKKTMultiplierSet h g (gradient f) x) :
      ∀ v, Complementarity.IsSolution (viCriticalCone K (gradient f) x)
        (fderiv ℝ (fun y => vectorLagrangian (gradient f) h g y a.1 a.2) x) v → v = 0 := by
    rw [← nlp_hessian_eq_vectorLagrangian_derivative a hf hh hg]
    exact hR a ha
  refine eq_of_eventually_eq hx
    (isIsolated_of_kkt_directions (P := equation_1_3_3 K f) hx.1 hdf hh hg hR' ?_)
  intro u hu hs
  obtain ⟨B, _, hnear⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hhc hgc
    hdf.continuousAt.continuousWithinAt
  have hhnear := Filter.eventually_all.mpr fun j => (hhc j).eventually (by decide)
  have hgnear := Filter.eventually_all.mpr fun i => (hgc i).eventually (by decide)
  have hex : ∀ᶠ k in atTop, ∃ a : M,
      IsVIKKTPoint (gradient f) h g (u k) a.1 a.2 ∧ a ∈ closedBall 0 B := by
    filter_upwards [hu.eventually hnear, hu.eventually hhnear, hu.eventually hgnear]
      with k hk hhk hgk
    have hstat := hs k
    have hab := (hk.1 hstat.1).isAbadiePoint
      (fun j => (hhk j).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun i => (hgk i).differentiableAt one_ne_zero)
    have hm : ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
        IsVIKKTPoint (gradient f) h g (u k) μ lam := by
      refine exists_kkt_of_linearized_feasible_directions hstat.1 fun d hd hdi => ?_
      have hdir : d ∈ tangentCone K (u k) := by
        rw [show tangentCone K (u k) = posTangentConeAt (feasible h g) (u k) from rfl, hab.2]
        exact mem_linearizationCone_iff.mpr ⟨hd, hdi⟩
      simpa only [add_sub_cancel_left, toDual_apply_apply] using hstat.2 (u k + d) ⟨d, hdir, rfl⟩
    obtain ⟨μ, lam, hkl⟩ := hm
    exact ⟨(μ, lam), hkl, by simpa only [mem_closedBall, dist_zero_right] using hk.2.2 _ hkl⟩
  classical
  let ps (k : ℕ) := if hk : ∃ a : M, IsVIKKTPoint (gradient f) h g (u k) a.1 a.2 ∧
    a ∈ closedBall 0 B then hk.choose else 0
  refine ⟨ps, B, hex.mono fun k hk => ?_⟩
  dsimp only [ps]
  rw [dite_eq_left hk]
  exact hk.choose_spec

end FacchineiPang.Chapter03
