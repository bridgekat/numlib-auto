/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Optimization.Constrained.MultiplierLimits
import Numlib.Optimization.Constrained.VICriticalCone
import Numlib.Optimization.Optimality.Unconstrained

/-!
# Critical directions from accumulating primal–dual KKT points
-/

open Filter InnerProductSpace Metric Set
open scoped NNReal Topology

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E → ℝ} {g : κ → E → ℝ} {F : E → E} {x : E}

local notation "M" => ((ι → ℝ) × (κ → ℝ))
local notation "C" => ConvexAnalysis.criticalConeAt (feasible h g) x (-F x)

private theorem differentiableAt_gradient_of_contDiffAt_two {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (gradient f) x :=
  (toDual ℝ E).symm.differentiableAt.comp x
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

omit [FiniteDimensional ℝ E] in
private theorem scaled_tendsto_sub_of_hasFDerivAt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {G : E → Y} {A : E →L[ℝ] Y} (hG : HasFDerivAt G A x)
    {α : Type*} {l : Filter α} {u : α → E} {r : α → ℝ} {v : E} (hu : Tendsto u l (𝓝 x))
    (hr : ∀ᶠ k in l, 0 < r k)
    (hv : Tendsto (fun k => (r k)⁻¹ • (u k - x)) l (𝓝 v)) :
    Tendsto (fun k => (r k)⁻¹ • (G (u k) - G x)) l (𝓝 (A v)) := by
  have herror := ((hG.isLittleO.comp_tendsto hu).trans_isBigO
    (Optimization.isBigO_of_tendsto_inv_smul hr hv)).tendsto_inv_smul_nhds_zero
  have hmain := (A.continuous.tendsto v).comp hv
  have hs := hmain.add herror
  rw [add_zero] at hs
  apply hs.congr'
  exact Eventually.of_forall fun k => by
    simp only [Function.comp_apply]
    rw [A.map_smul, smul_sub _ (_ - _)]
    abel

private noncomputable def vectorLagrangianDerivative (F : E → E) (h : ι → E → ℝ)
    (g : κ → E → ℝ) (x : E) (a : M) : E →L[ℝ] E :=
  fderiv ℝ F x + ∑ i, a.1 i • fderiv ℝ (gradient (h i)) x +
    ∑ j, a.2 j • fderiv ℝ (gradient (g j)) x

/-- The spatial derivative of the vector Lagrangian differentiates the field and each
constraint gradient while keeping the multipliers fixed. -/
theorem hasFDerivAt_vectorLagrangian (hF : DifferentiableAt ℝ F x)
    (hh : ∀ i, ContDiffAt ℝ 2 (h i) x) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (a : M) :
    HasFDerivAt (fun y => vectorLagrangian F h g y a.1 a.2)
      (fderiv ℝ F x + ∑ i, a.1 i • fderiv ℝ (gradient (h i)) x +
        ∑ j, a.2 j • fderiv ℝ (gradient (g j)) x) x := by
  exact (hF.hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (differentiableAt_gradient_of_contDiffAt_two (hh i)).hasFDerivAt.const_smul (a.1 i))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (differentiableAt_gradient_of_contDiffAt_two (hg j)).hasFDerivAt.const_smul (a.2 j))

/-- Convergent KKT triples for vanishing constant field perturbations have a
KKT limit for the unperturbed field. -/
theorem isVIKKTPoint_of_tendsto_constant_perturbation
    {u : ℕ → E} {p : ℕ → M} {a : M} {e : ℕ → E} (hx : x ∈ feasible h g)
    (hu : Tendsto u atTop (𝓝 x)) (ha : Tendsto p atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (hF : ContinuousAt F x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hK : ∀ᶠ k in atTop, IsVIKKTPoint (fun y => F y - e k) h g (u k) (p k).1 (p k).2) :
    IsVIKKTPoint F h g x a.1 a.2 := by
  have hgrad (f : E → ℝ) (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (gradient f) x :=
    (toDual ℝ E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)
  have hEq (i : ι) : Tendsto (fun k => (p k).1 i) atTop (𝓝 (a.1 i)) :=
    (((continuous_apply i).comp continuous_fst).tendsto a).comp ha
  have hIn (j : κ) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (a.2 j)) :=
    (((continuous_apply j).comp continuous_snd).tendsto a).comp ha
  have hlim : Tendsto (fun k => vectorLagrangian (fun y => F y - e k) h g
      (u k) (p k).1 (p k).2) atTop (𝓝 (vectorLagrangian F h g x a.1 a.2)) := by
    simpa only [vectorLagrangian, sub_zero, Function.comp_apply] using
      (((hF.tendsto.comp hu).sub he).add (tendsto_finsetSum Finset.univ fun i _ =>
        (hEq i).smul ((hgrad _ (hh i)).tendsto.comp hu))).add
        (tendsto_finsetSum Finset.univ fun j _ =>
          (hIn j).smul ((hgrad _ (hg j)).tendsto.comp hu))
  refine isVIKKTPoint_iff.mpr ⟨hx, tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hK.mono fun _ hk => (isVIKKTPoint_iff.mp hk).2.1.symm)),
    fun j => ge_of_tendsto (hIn j) (hK.mono fun _ hk => hk.nonneg j), fun j => ?_⟩
  exact tendsto_nhds_unique ((hIn j).mul ((hg j).continuousAt.tendsto.comp hu))
    (tendsto_const_nhds.congr' (hK.mono fun _ hk => (hk.complementary j).symm))

set_option maxHeartbeats 800000 in
-- The normalized vector Lagrangian has three sums whose convergence is elaborated together.
/-- A convergent KKT direction for a first-order constant perturbation satisfies
the affine complementarity problem obtained from the base Lagrangian derivative. -/
theorem critical_direction_of_tendsto_kkt_perturbation
    {u : ℕ → E} {r : ℕ → ℝ} {p : ℕ → M} {a : M} {v d : E} (hx : x ∈ feasible h g)
    (hu : Tendsto u atTop (𝓝 x)) (ha : Tendsto p atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 0)) (hpos : ∀ k, 0 < r k)
    (hv : Tendsto (fun k => (r k)⁻¹ • (u k - x)) atTop (𝓝 v))
    (hK : ∀ᶠ k in atTop, IsVIKKTPoint (fun y => F y - r k • d) h g (u k) (p k).1 (p k).2)
    (hF : DifferentiableAt ℝ F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) :
    Complementarity.IsSolution C
      (fun w => fderiv ℝ (fun y => vectorLagrangian F h g y a.1 a.2) x w - d) v := by
  rw [(hasFDerivAt_vectorLagrangian hF hh hg a).fderiv]
  let χ (k : ℕ) := (r k)⁻¹
  have hp : ∀ᶠ k in atTop, 0 < r k := Eventually.of_forall hpos
  have hχ (k : ℕ) : 0 ≤ χ k := inv_nonneg.mpr (hpos k).le
  have hhu (i : ι) := ((hh i).differentiableAt (by norm_num)).hasFDerivAt
  have hgu (j : κ) := ((hg j).differentiableAt (by norm_num)).hasFDerivAt
  have hTan : v ∈ posTangentConeAt (feasible h g) x := by
    refine mem_tangentConeAt_of_seq atTop (fun k => (⟨χ k, hχ k⟩ : ℝ≥0))
      (fun k => u k - x) ?_ ?_ hv
    · simpa only [sub_self] using hu.sub_const x
    · exact hK.mono fun k hk => by simpa only [add_sub_cancel] using hk.mem_feasible
  have he : Tendsto (fun k => r k • d) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x := d))
  have hbase := isVIKKTPoint_of_tendsto_constant_perturbation hx hu ha he hF.continuousAt
    (fun i => (hh i).of_le (by norm_num)) (fun j => (hg j).of_le (by norm_num)) hK
  have hinactive (j : κ) (hj : j ∉ activeSet g x) :
      ∀ᶠ k in atTop, (p k).2 j = 0 := by
    have hxg : g j x < 0 := lt_of_le_of_ne ((mem_feasible.mp hx).2 j)
      (fun he => hj (mem_activeSet.mpr he))
    filter_upwards [hK, (hgu j).continuousAt.tendsto.comp hu |>.eventually
      (gt_mem_nhds hxg)] with k hk hneg
    exact (mul_eq_zero.mp (hk.complementary j)).resolve_right hneg.ne
  have hsupport (j : κ) :
      ∀ᶠ k in atTop, (p k).2 j * fderiv ℝ (g j) x v = 0 := by
    by_cases hj : j ∈ activeSet g x
    · by_cases hd : fderiv ℝ (g j) x v = 0
      · simp [hd]
      have hlim := scaled_tendsto_sub_of_hasFDerivAt (hgu j) hu hp hv
      filter_upwards [hK, hlim.eventually (eventually_ne_nhds hd)] with k hk hn
      have hgj : g j (u k) ≠ 0 := fun he => by
        apply hn
        simp [he, mem_activeSet.mp hj]
      rw [(mul_eq_zero.mp (hk.complementary j)).resolve_right hgj, zero_mul]
    · exact (hinactive j hj).mono fun k hk => by rw [hk, zero_mul]
  have hsupport_all : ∀ᶠ k in atTop, ∀ j, (p k).2 j * fderiv ℝ (g j) x v = 0 :=
    Filter.eventually_all.mpr hsupport
  have hlin (w : E) (hw : w ∈ posTangentConeAt (feasible h g) x) :=
    mem_linearizationCone_iff.mp (posTangentConeAt_subset_linearizationCone hx hhu hgu hw)
  have hμ (i : ι) : Tendsto (fun k => (p k).1 i) atTop (𝓝 (a.1 i)) :=
    (((continuous_apply i).comp continuous_fst).tendsto a).comp ha
  have hlam (j : κ) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (a.2 j)) :=
    (((continuous_apply j).comp continuous_snd).tendsto a).comp ha
  have hgzero (j : κ) : a.2 j * fderiv ℝ (g j) x v = 0 :=
    tendsto_nhds_unique ((hlam j).mul_const _)
      (tendsto_const_nhds.congr' ((hsupport j).mono fun _ hk => hk.symm))
  have hvF : inner ℝ (F x) v = 0 := by
    have he := congrArg (fun w : E => inner ℝ w v) (isVIKKTPoint_iff.mp hbase).2.1
    simpa only [vectorLagrangian, inner_add_left, sum_inner, real_inner_smul_left,
      inner_gradient_left, (hlin v hTan).1, hgzero, inner_zero_left, mul_zero,
      Finset.sum_const_zero, add_zero] using he
  have hvC : v ∈ C := ConvexAnalysis.mem_criticalConeAt.mpr
    ⟨hTan, by rw [inner_neg_right, real_inner_comm, hvF, neg_zero]⟩
  let Q (k : ℕ) :=
    χ k • (F (u k) - F x) +
      ∑ i, (p k).1 i • (χ k • (gradient (h i) (u k) - gradient (h i) x)) +
      ∑ j, (p k).2 j • (χ k • (gradient (g j) (u k) - gradient (g j) x))
  have hlim : Tendsto Q atTop (𝓝 (vectorLagrangianDerivative F h g x a v)) := by
    have hEq (i : ι) := (hμ i).smul (scaled_tendsto_sub_of_hasFDerivAt
      (differentiableAt_gradient_of_contDiffAt_two (hh i)).hasFDerivAt hu hp hv)
    have hIn (j : κ) := (hlam j).smul (scaled_tendsto_sub_of_hasFDerivAt
      (differentiableAt_gradient_of_contDiffAt_two (hg j)).hasFDerivAt hu hp hv)
    simpa only [Q, χ, vectorLagrangianDerivative, add_apply, sum_apply, smul_apply] using
      ((scaled_tendsto_sub_of_hasFDerivAt hF.hasFDerivAt hu hp hv).add
        (tendsto_finsetSum Finset.univ fun i _ => hEq i)).add
        (tendsto_finsetSum Finset.univ fun j _ => hIn j)
  have hQ : ∀ᶠ k in atTop, Q k - d = -χ k • vectorLagrangian F h g x (p k).1 (p k).2 := by
    filter_upwards [hK] with k hk
    have hzero := (isVIKKTPoint_iff.mp hk).2.1
    have hz : vectorLagrangian F h g (u k) (p k).1 (p k).2 = r k • d := by
      apply sub_eq_zero.mp
      calc
        _ = vectorLagrangian (fun y => F y - r k • d) h g (u k) (p k).1 (p k).2 := by
          simp only [vectorLagrangian, sub_add_eq_add_sub]
        _ = 0 := hzero
    have heq : Q k = χ k • (vectorLagrangian F h g (u k) (p k).1 (p k).2 -
        vectorLagrangian F h g x (p k).1 (p k).2) := by
      simp only [Q, vectorLagrangian, smul_add, smul_sub, Finset.smul_sum, smul_smul,
        Finset.sum_sub_distrib, mul_comm (χ k)]
      abel
    rw [heq, hz, smul_sub, inv_smul_smul₀ (hpos k).ne', neg_smul]
    abel
  have hinner (w : E) : Tendsto (fun k => inner ℝ (Q k - d) w) atTop
      (𝓝 (inner ℝ (vectorLagrangianDerivative F h g x a v - d) w)) :=
    (hlim.sub_const d).inner (tendsto_const_nhds (x := w))
  have hterm (w : E) (hw : w ∈ C) :
      ∀ᶠ k in atTop, inner ℝ (Q k - d) w =
        -χ k * (∑ j, (p k).2 j * fderiv ℝ (g j) x w) := by
    have hwF : inner ℝ (F x) w = 0 := by
      have he := (ConvexAnalysis.mem_criticalConeAt.mp hw).2
      rwa [inner_neg_right, neg_eq_zero, real_inner_comm] at he
    filter_upwards [hQ] with k hk
    rw [hk, real_inner_smul_left]
    simp only [vectorLagrangian, inner_add_left, sum_inner, real_inner_smul_left,
      inner_gradient_left, hwF, (hlin w hw.1).1, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add]
  refine Complementarity.isSolution_iff.mpr ⟨hvC, PointedCone.mem_dual.mpr ?_, ?_⟩
  · intro w hw
    have ht := hterm w hw
    simp only [innerₗ_apply_apply]
    rw [real_inner_comm]
    apply ge_of_tendsto (hinner w)
    have hinactive_all : ∀ᶠ k in atTop, ∀ j ∉ activeSet g x, (p k).2 j = 0 := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j ∈ activeSet g x
      · exact Eventually.of_forall fun _ h => (h hj).elim
      · exact (hinactive j hj).mono fun _ he _ => he
    filter_upwards [ht, hK, hinactive_all] with k hk hkK hkzero
    rw [hk]
    apply mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hχ k))
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j ∈ activeSet g x
    · exact mul_nonpos_of_nonneg_of_nonpos (hkK.nonneg j) ((hlin w hw.1).2 j hj)
    · rw [hkzero j hj, zero_mul]
  · rw [real_inner_comm]
    apply tendsto_nhds_unique (hinner v)
    apply tendsto_const_nhds.congr'
    filter_upwards [hterm v hvC, hsupport_all] with k hk hz
    rw [hk]
    simp [hz]

/-- A sequence of distinct primal vectors with convergent KKT triples gives a nonzero
solution of the homogeneous complementarity system on the geometric critical cone. -/
theorem exists_unit_critical_direction_of_convergent_kkt
    {u : ℕ → E} {p : ℕ → M} {a : M} (hx : x ∈ feasible h g)
    (hu : Tendsto u atTop (𝓝 x)) (ha : Tendsto p atTop (𝓝 a)) (hne : ∀ k, u k ≠ x)
    (hK : ∀ᶠ k in atTop, IsVIKKTPoint F h g (u k) (p k).1 (p k).2)
    (hF : DifferentiableAt ℝ F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) :
    ∃ v, ‖v‖ = 1 ∧ Complementarity.IsSolution C
      (fderiv ℝ (fun y => vectorLagrangian F h g y a.1 a.2) x) v := by
  let w (k : ℕ) := ‖u k - x‖⁻¹ • (u k - x)
  have hpos (k : ℕ) : 0 < ‖u k - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
  have hw (k : ℕ) : w k ∈ sphere (0 : E) 1 := by
    simp only [mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hpos k).ne']
  obtain ⟨v, hvs, φ, hφ, hv⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw
  have hsub := hφ.tendsto_atTop
  have hr : Tendsto (fun k => ‖u (φ k) - x‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using ((hu.comp hsub).sub_const x).norm
  have hK' : ∀ᶠ k in atTop, IsVIKKTPoint
      (fun y => F y - ‖u (φ k) - x‖ • (0 : E)) h g (u (φ k)) (p (φ k)).1 (p (φ k)).2 := by
    simpa only [smul_zero, sub_zero] using hsub.eventually hK
  have hcomp := critical_direction_of_tendsto_kkt_perturbation hx (hu.comp hsub) (ha.comp hsub)
    hr (fun k => hpos (φ k)) hv hK' hF hh hg
  exact ⟨v, by simpa only [mem_sphere, dist_zero_right] using hvs, by
    simpa only [sub_zero] using hcomp⟩

end Constrained
