/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Topology.Degree.Derivative

/-!
# Local openness of bi-Lipschitz maps using degree

Rademacher's theorem provides a differentiable point in a bi-Lipschitz chart.
The inverse Lipschitz estimate gives nonsingularity there. Moving the target
along the image of a segment transfers the index to any base point of the chart.
-/

open Filter MeasureTheory Metric Module Set Topology
open scoped NNReal

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {U : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι} {K L : ℝ≥0}

private theorem isIsolatingNeighborhood_subball (hU : IsOpen U) (haU : a ∈ U)
    (hf : ContinuousOn f U) (hInj : InjOn f U) :
    ∃ r > (0 : ℝ), closure (ball a r) ⊆ U ∧
      ∀ b ∈ ball a r, IsIsolatingNeighborhood f b (ball a r) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU a haU
  let r := ρ / 2
  let V := ball a r
  have hVU : closure V ⊆ U := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hρ)).trans hball)
  have hb' (b : E) (hb : b ∈ V) : b ∈ U := hVU (subset_closure hb)
  refine ⟨r, half_pos hρ, hVU, fun b hb ↦ ?_⟩
  refine ⟨⟨isOpen_ball, isBounded_ball, hf.mono hVU, ?_⟩, hb,
    fun x hx he ↦ hInj (hb' x hx) (hb' b hb) he⟩
  rintro ⟨x, hx, he⟩
  have hxb := hInj (hVU hx.1) (hb' b hb) he
  exact hx.2 ((isOpen_ball : IsOpen V).interior_eq.symm ▸ hxb.symm ▸ hb)

private theorem injOn_of_antilipschitzWith (hInv : AntilipschitzWith L (fun x : U ↦ f x)) :
    InjOn f U := fun x hx y hy hxy ↦ congrArg Subtype.val (hInv.injective (a₁ := ⟨x, hx⟩)
      (a₂ := ⟨y, hy⟩) hxy)

/-- The local index is constant near a point of an open set on which the
map is continuous and injective. -/
theorem eventually_index_eq_of_injOn (d : BrouwerDegree E)
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContinuousOn f U) (hi : InjOn f U) :
    ∀ᶠ b in 𝓝 a, d.index f b = d.index f a := by
  obtain ⟨r, hr, hVU, hIso⟩ := isIsolatingNeighborhood_subball hU ha hf hi
  let V := ball a r
  have haV : a ∈ V := mem_ball_self hr
  have hAdm := (hIso a haV).1
  have hC : IsCompact (frontier V) :=
    isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hCV := hC.image_of_continuousOn (hf.mono (frontier_subset_closure.trans hVU))
  obtain ⟨ε, hε, hdis⟩ := Metric.isOpen_iff.mp hCV.isClosed.isOpen_compl (f a) hAdm.2.2.2
  have hnear : ∀ᶠ b in 𝓝 a, f b ∈ ball (f a) ε :=
    ((hf a ha).continuousAt (hU.mem_nhds ha)).eventually (ball_mem_nhds _ hε)
  filter_upwards [ball_mem_nhds a hr, hnear] with b hb hb'
  rw [d.index_eq_value (hIso b hb), d.index_eq_value (hIso a haV)]
  apply (d.value_eq_at_nearby_target hAdm ?_).symm
  intro z hz
  rw [dist_comm (f a) (f b)]
  apply (mem_ball.mp hb').trans_le
  exact not_lt.mp fun he => hdis (mem_ball.mpr he) (mem_image_of_mem f hz)

/-- An injective bi-Lipschitz chart in Euclidean space has index $1$ or $-1$
at each point in its domain. -/
theorem index_eq_one_or_neg_one_of_bilipschitz (d : BrouwerDegree E)
    (hU : IsOpen U) (ha : a ∈ U) (hLip : LipschitzOnWith K f U)
    (hInv : AntilipschitzWith L (fun x : U ↦ f x)) :
    d.index f a = 1 ∨ d.index f a = -1 := by
  classical
  have hf := hLip.continuousOn
  have hi := injOn_of_antilipschitzWith hInv
  obtain ⟨r, hr, hVU, hiso⟩ := isIsolatingNeighborhood_subball hU ha hf hi
  let V := ball a r
  have hV : IsOpen V := isOpen_ball
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ E).addHaar
  have hDiff : ∀ᵐ b ∂μ, b ∈ U → DifferentiableAt ℝ f b := by
    filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := μ)] with b hb hbU
    exact (hb hbU).differentiableAt (hU.mem_nhds hbU)
  obtain ⟨b, hbDiff, hb⟩ := (Measure.dense_of_ae hDiff).exists_mem_open hV
    ⟨a, mem_ball_self hr⟩
  have hbU := hVU (subset_closure hb)
  have hder := (show DifferentiableAt ℝ f b from hbDiff hbU).hasFDerivAt
  have hB := hder.hasBouligandDerivativeAt_of_lipschitzOnWith (hU.mem_nhds hbU) hLip
  have hlin := (hB.antilipschitzWith (hU.mem_nhds hbU) hInv).injective
  have hbIndex := d.index_eq_det_sign_of_hasFDerivAt hV hb (hf.mono hVU) hder hlin
  let q (t : ℝ) := a + t • (b - a)
  have hqV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t ∈ V := by
    have hb' : ‖b - a‖ < r := by simpa only [V, mem_ball, dist_eq_norm] using hb
    change dist (a + t • (b - a)) a < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hb'
  have hqc : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hF : ContinuousOn (fun p : ℝ × E ↦ f p.2) (Icc 0 1 ×ˢ closure V) :=
    (hf.mono hVU).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hQ : ContinuousOn (f ∘ q) (Icc 0 1) :=
    hf.comp hqc.continuousOn fun t ht ↦ hVU (subset_closure (hqV t ht))
  have hno (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier V) :
      f x ≠ (f ∘ q) t := by
    intro he
    have hEq := hi (hVU hx.1) (hVU (subset_closure (hqV t ht))) he
    exact hx.2 (hV.interior_eq.symm ▸ hEq.symm ▸ hqV t ht)
  have hmove := d.homotopy_invariance (U := V) hV isBounded_ball hF hQ hno
    0 (by simp) 1 (by simp)
  have he : d.value f V (f a) = d.value f V (f b) := by
    simpa [q] using hmove
  rw [← d.index_eq_value (hiso a (mem_ball_self hr)), ← d.index_eq_value (hiso b hb),
    hbIndex] at he
  rw [he]
  split <;> simp_all

/-- For a supplied Brouwer degree a bi-Lipschitz chart has a neighborhood
of the base value in its image. -/
theorem image_mem_nhds_of_bilipschitz (d : BrouwerDegree E)
    (hU : IsOpen U) (ha : a ∈ U) (hLip : LipschitzOnWith K f U)
    (hInv : AntilipschitzWith L (fun x : U ↦ f x)) :
    f '' U ∈ 𝓝 (f a) := by
  have hf := hLip.continuousOn
  have hi := injOn_of_antilipschitzWith hInv
  obtain ⟨r, hr, hVU, hiso⟩ := isIsolatingNeighborhood_subball hU ha hf hi
  let V := ball a r
  have hIso := hiso a (mem_ball_self hr)
  have hNonzero : d.value f V (f a) ≠ 0 := by
    rw [← d.index_eq_value hIso]
    rcases d.index_eq_one_or_neg_one_of_bilipschitz hU ha hLip hInv with hi | hi <;>
      simp [hi]
  let ε : ℝ := r / ((L : ℝ) + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  have hDist (x : E) (hx : x ∈ frontier V) : ε ≤ dist (f x) (f a) := by
    have hdx : dist x a = r := by
      apply mem_sphere.mp
      exact frontier_ball_subset_sphere hx
    have hh : dist x a ≤ (L : ℝ) * dist (f x) (f a) :=
      hInv.le_mul_dist ⟨x, hVU hx.1⟩ ⟨a, ha⟩
    dsimp only [ε]
    rw [div_le_iff₀ (by positivity : 0 < (L : ℝ) + 1), ← hdx, mul_comm (dist (f x) (f a))]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy ↦ ?_⟩
  have hy' : dist (f a) y < ε := by simpa only [dist_comm (f a) y] using mem_ball.mp hy
  have hclose (x : E) (hx : x ∈ frontier V) := hy'.trans_le (hDist x hx)
  have hAdm : Admissible f V y := by
    refine ⟨hIso.1.1, hIso.1.2.1, hIso.1.2.2.1, ?_⟩
    rintro ⟨x, hx, rfl⟩
    apply (lt_irrefl (dist (f x) (f a)))
    simpa only [dist_comm (f x) (f a)] using hclose x hx
  obtain ⟨x, hx, he⟩ := d.exists_preimage_of_value_ne_zero hAdm
    ((d.value_eq_at_nearby_target hIso.1 hclose) ▸ hNonzero)
  exact ⟨x, hVU (subset_closure hx), he⟩

/-- The image of an open bi-Lipschitz chart is open. -/
theorem isOpen_image_of_bilipschitz (d : BrouwerDegree E)
    (hU : IsOpen U) (hLip : LipschitzOnWith K f U)
    (hInv : AntilipschitzWith L (fun x : U ↦ f x)) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact d.image_mem_nhds_of_bilipschitz hU hx hLip hInv

end BrouwerDegree
