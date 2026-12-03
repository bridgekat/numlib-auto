/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.MultiplierLimits

/-!
# Isolation of KKT triples and variational inequality solutions
-/

open Filter Metric Set
open scoped Topology

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "M" => ((ι → ℝ) × (κ → ℝ))

variable {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} {a : (ι → ℝ) × (κ → ℝ)}

/-- A KKT triple is isolated in the product of primal and multiplier spaces. -/
def IsIsolatedVIKKTPoint (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (x : E) (a : M) : Prop :=
  IsVIKKTPoint F h g x a.1 a.2 ∧
    ∀ᶠ z : E × M in 𝓝 (x, a), IsVIKKTPoint F h g z.1 z.2.1 z.2.2 → z = (x, a)

/-- The multiplier fiber at a fixed feasible vector is convex. -/
theorem convex_viKKTMultiplierFiber : Convex ℝ {p : M | IsVIKKTPoint F h g x p.1 p.2} := by
  intro u hu v hv r s hr hs hrs
  change IsVIKKTPoint F h g x u.1 u.2 at hu
  change IsVIKKTPoint F h g x v.1 v.2 at hv
  refine ⟨hu.feasible_eq, hu.feasible_ineq, ?_, ?_, ?_⟩
  · have he := congrArg₂ (fun f q : E →L[ℝ] ℝ => r • f + s • q)
      hu.stationary hv.stationary
    simp only [smul_zero, add_zero, smul_add, Finset.smul_sum, smul_smul] at he
    change _ + ∑ i, (r * u.1 i + s * v.1 i) • fderiv ℝ (h i) x +
      ∑ j, (r * u.2 j + s * v.2 j) • fderiv ℝ (g j) x = 0
    simp only [add_smul, Finset.sum_add_distrib]
    calc
      _ = r • InnerProductSpace.toDual ℝ E (F x) + s • InnerProductSpace.toDual ℝ E (F x) +
          ((∑ i, (r * u.1 i) • fderiv ℝ (h i) x) +
            ∑ i, (s * v.1 i) • fderiv ℝ (h i) x) +
          ((∑ j, (r * u.2 j) • fderiv ℝ (g j) x) +
            ∑ j, (s * v.2 j) • fderiv ℝ (g j) x) := by rw [← add_smul, hrs, one_smul]
      _ = 0 := by
        convert he using 1
        abel
  · intro j
    exact add_nonneg (mul_nonneg hr (hu.nonneg j)) (mul_nonneg hs (hv.nonneg j))
  · intro j
    change (r * u.2 j + s * v.2 j) * g j x = 0
    rw [add_mul, mul_assoc, mul_assoc, hu.complementary j, hv.complementary j]
    simp

/-- In an isolated KKT triple the multiplier pair is globally unique at the fixed primal point. -/
theorem IsIsolatedVIKKTPoint.multiplier_eq (ha : IsIsolatedVIKKTPoint F h g x a)
    {b : M} (hb : IsVIKKTPoint F h g x b.1 b.2) : b = a := by
  let u (t : ℝ) := (1 - t) • a + t • b
  have hu : Continuous (fun t : ℝ => (x, u t)) :=
    continuous_const.prodMk (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hu0 : (x, u 0) = (x, a) := by simp [u]
  have ht : Tendsto (fun t : ℝ => (x, u t)) (𝓝[>] (0 : ℝ)) (𝓝 (x, a)) := by
    rw [← hu0]
    exact (hu.tendsto _).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, he⟩ := (hpos.and (ht.eventually ha.2)).exists
  have hk : u t ∈ {p : M | IsVIKKTPoint F h g x p.1 p.2} :=
    convex_viKKTMultiplierFiber ha.1 hb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hEq := congrArg Prod.snd (he hk)
  have hdiff : t • (b - a) = 0 := by
    change (1 - t) • a + t • b = a at hEq
    rw [sub_smul, one_smul] at hEq
    rw [smul_sub]
    exact sub_eq_zero.mpr (by
      have hc := congrArg (fun m : M => m - a + t • a) hEq
      convert hc using 1 <;> abel)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ht.1.ne')

/-- Isolation of a KKT triple at a VI solution implies primal isolation. -/
theorem IsIsolatedVIKKTPoint.eventually_eq_of_isVariationalInequalitySolution
    (ha : IsIsolatedVIKKTPoint F h g x a)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (feasible h g) x) :
    ∀ᶠ y in 𝓝 x, IsVariationalInequalitySolution F 0 0 (feasible h g) y → y = x := by
  have hm : {p : M | IsVIKKTPoint F h g x p.1 p.2} = {a} := by
    ext b
    exact ⟨fun hb => mem_singleton_iff.mpr (ha.multiplier_eq hb),
      fun hb => (mem_singleton_iff.mp hb).symm ▸ ha.1⟩
  have hq := (isSMFCQPoint_iff_kktMultiplierSet_eq_singleton ha.1).mpr hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ha.2
  filter_upwards [ball_mem_nhds x hr,
      hq.isMFCQPoint.eventually_viKKTMultiplier_close hh hg hF (half_pos hr)] with y hy hm hysol
  obtain ⟨⟨b, hb⟩, hclose⟩ := hm hysol
  obtain ⟨c, hc, hbc⟩ := hclose b hb
  have hba : dist b a < r := by
    rw [ha.multiplier_eq hc] at hbc
    exact hbc.trans_lt (half_lt_self hr)
  have hnear : (y, b) ∈ ball (x, a) r := by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hy hba
  exact congrArg Prod.fst (hball hnear hb)

end Constrained
