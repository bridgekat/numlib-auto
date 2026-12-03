/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricMultiplierStability
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Directional affine models of an inequality-constrained VI
-/

open Asymptotics Bornology ContinuousLinearMap Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- Primal directions satisfying the linearized active inequalities. -/
def directionalLinearizedFeasible (I : Set ι) (a : ι → E) (b : ι → ℝ) : Set E :=
  {w | ∀ i ∈ I, ⟪a i, w⟫ + b i ≤ 0}

/-- The directional linear program's set of optimal primal directions. -/
def directionalCriticalPrimalSet (I : Set ι) (a : ι → E) (b : ι → ℝ) (f : E) : Set E :=
  {w ∈ directionalLinearizedFeasible I a b |
    IsMinOn (fun v => ⟪f, v⟫) (directionalLinearizedFeasible I a b) w}

/-- The directional linear program's set of optimal dual multipliers. -/
def directionalCriticalMultipliers (I : Set ι) (a : ι → E) (b : ι → ℝ) (f : E) : Set M :=
  {ell ∈ inequalityMultiplierSet I a f |
    IsMaxOn (fun μ : M => ∑ i, μ i * b i) (inequalityMultiplierSet I a f) ell}

private theorem scaled_derivative_limit {X Y α : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter α} {q : α → X} {q₀ : X} {G : X → Y} {A : X →L[ℝ] Y}
    {s : α → ℝ} {u : X} (hG : HasFDerivAt G A q₀)
    (hq : Tendsto q l (𝓝 q₀)) (hs : ∀ᶠ n in l, 0 ≤ s n)
    (hu : Tendsto (fun n => s n • (q n - q₀)) l (𝓝 u)) :
    Tendsto (fun n => s n • (G (q n) - G q₀)) l (𝓝 (A u)) := by
  let e (n : α) := G (q n) - G q₀ - A (q n - q₀)
  have hnorm : Tendsto (fun n => s n * ‖q n - q₀‖) l (𝓝 ‖u‖) := by
    refine hu.norm.congr' ?_
    exact hs.mono fun n hn => norm_smul_of_nonneg hn _
  have herr : Tendsto (fun n => ‖q n - q₀‖⁻¹ • e n) l (𝓝 0) :=
    ((hG.isLittleO.comp_tendsto hq).norm_right).tendsto_inv_smul_nhds_zero
  have he : Tendsto (fun n => s n • e n) l (𝓝 0) := by
    have h := hnorm.smul herr
    rw [smul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    by_cases hq' : q n = q₀
    · simp [e, hq']
    · rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq')),
        mul_one]
  have h := ((A.continuous.tendsto u).comp hu).add he
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only [Function.comp_apply, e]
    rw [A.map_smul, smul_sub _ (_ - _)]
    abel

private theorem hasFDerivAt_partialGradient {g : E × P → ℝ} {q₀ : E × P}
    (hg : ContDiffAt ℝ 2 g q₀) :
    HasFDerivAt (partialGradient g) (fderiv ℝ (partialGradient g) q₀) q₀ := by
  let L := ContinuousLinearMap.inl ℝ E P
  let T := (ContinuousLinearMap.compL ℝ E (E × P) ℝ).flip L
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) q₀ :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (fun q => (toDual ℝ E).symm (T (fderiv ℝ g q))) q₀ :=
    (toDual ℝ E).symm.differentiableAt.comp q₀ (T.differentiableAt.comp q₀ hdiff)
  have he : partialGradient g =ᶠ[𝓝 q₀] fun q => (toDual ℝ E).symm (T (fderiv ℝ g q)) := by
    have hg1 : ContDiffAt ℝ 1 g q₀ := hg.of_le (by norm_num)
    filter_upwards [hg1.eventually (by norm_num)] with q hq
    have hF : fderiv ℝ (fun x => g (x, q.2)) q.1 = (fderiv ℝ g q).comp L :=
      ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).fderiv
    unfold partialGradient gradient
    rw [hF]
    rfl
  exact (hd.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt.hasFDerivAt

private theorem directional_pairing {g : E × P → ℝ} {q₀ : E × P}
    (hg : DifferentiableAt ℝ g q₀) (w : E) (dp : P) :
    fderiv ℝ g q₀ (w, dp) =
      ⟪partialGradient g q₀, w⟫ + fderiv ℝ g q₀ (0, dp) := by
  have hF : fderiv ℝ (fun x => g (x, q₀.2)) q₀.1 =
      (fderiv ℝ g q₀).comp (ContinuousLinearMap.inl ℝ E P) :=
    (hg.hasFDerivAt.comp q₀.1
      ((hasFDerivAt_id q₀.1).prodMk (hasFDerivAt_const q₀.2 q₀.1))).fderiv
  rw [show (w, dp) = (w, (0 : P)) + ((0 : E), dp) by simp, map_add, partialGradient,
    inner_gradient_left, hF]
  rfl

set_option maxHeartbeats 1000000 in
-- The scaled stationarity and finite-sum limits are elaborated together.
/-- The limiting multiplier is directionally optimal and the primal direction
solves its affine VI on the directional critical primal set. -/
theorem directional_avi_of_tendsto_parametric_multipliers
    {g : ι → E × P → ℝ} {F : E × P → E} {q₀ : E × P} {v : E} {dp : P}
    {q : ℕ → E × P} {s : ℕ → ℝ} {ell : ℕ → M} {μ : M}
    (hq : Tendsto q atTop (𝓝 q₀)) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hdir : Tendsto (fun n => s n • (q n - q₀)) atTop (𝓝 (v, dp)))
    (hμ : Tendsto ell atTop (𝓝 μ))
    (hQ : ∀ᶠ n in atTop, (∀ i, g i (q n) ≤ 0) ∧
      ell n ∈ inequalityMultiplierSet {i | g i (q n) = 0}
        (fun i => partialGradient (g i) (q n)) (F (q n)))
    (hF : DifferentiableAt ℝ F q₀) (hg : ∀ i, ContDiffAt ℝ 2 (g i) q₀) :
    let I := {i | g i q₀ = 0}
    let a := fun i => partialGradient (g i) q₀
    let b := fun i => fderiv ℝ (g i) q₀ (0, dp)
    let L := fderiv ℝ (fun p => F p + ∑ i, μ i • partialGradient (g i) p) q₀
    μ ∈ directionalCriticalMultipliers I a b (F q₀) ∧
      IsVariationalInequalitySolution (fun z => L (z, dp)) 0 0
        (directionalCriticalPrimalSet I a b (F q₀)) v := by
  classical
  let I := {i | g i q₀ = 0}
  let a := fun i => partialGradient (g i) q₀
  let b := fun i => fderiv ℝ (g i) q₀ (0, dp)
  let c (i : ι) (w : E) := ⟪a i, w⟫ + b i
  let S := directionalLinearizedFeasible I a b
  let D := directionalCriticalPrimalSet I a b (F q₀)
  let L := fderiv ℝ (fun p => F p + ∑ i, μ i • partialGradient (g i) p) q₀
  have hgd (i : ι) : HasFDerivAt (g i) (fderiv ℝ (g i) q₀) q₀ :=
    ((hg i).differentiableAt (by norm_num)).hasFDerivAt
  have hAd (i : ι) := hasFDerivAt_partialGradient (hg i)
  have hell (i : ι) : Tendsto (fun n => ell n i) atTop (𝓝 (μ i)) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.tendsto.comp hμ
  have hbase (i : ι) : Tendsto (fun n => g i (q n)) atTop (𝓝 (g i q₀)) :=
    (hgd i).continuousAt.tendsto.comp hq
  have hfirst (i : ι) (hi : i ∈ I) :
      Tendsto (fun n => s n * g i (q n)) atTop (𝓝 (c i v)) := by
    have h := scaled_derivative_limit (hgd i) hq hs hdir
    rw [directional_pairing (hgd i).differentiableAt] at h
    simpa only [show g i q₀ = 0 from hi, sub_zero, smul_eq_mul, c, a, b] using h
  have hinactive (i : ι) (hi : i ∉ I) : ∀ᶠ n in atTop, ell n i = 0 := by
    have hne : g i q₀ ≠ 0 := hi
    filter_upwards [hQ, (hbase i).eventually (eventually_ne_nhds hne)] with n hn h
    exact hn.2.2.1 i h
  have htight (i : ι) (hi : i ∈ I) (hc : c i v ≠ 0) :
      ∀ᶠ n in atTop, ell n i = 0 := by
    filter_upwards [hQ, (hfirst i hi).eventually (eventually_ne_nhds hc)] with n hn h
    refine hn.2.2.1 i (fun he => h ?_)
    change g i (q n) = 0 at he
    rw [he, mul_zero]
  have hnon (i : ι) : 0 ≤ μ i :=
    ge_of_tendsto (hell i) (hQ.mono fun _ h => h.2.1 i)
  have hzero (i : ι) (h : ∀ᶠ n in atTop, ell n i = 0) : μ i = 0 :=
    tendsto_nhds_unique (hell i) (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))
  have hstat : F q₀ + ∑ i, μ i • a i = 0 := by
    have hlim := (hF.continuousAt.tendsto.comp hq).add
      (tendsto_finsetSum Finset.univ fun i _ =>
        (hell i).smul ((hAd i).continuousAt.tendsto.comp hq))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hQ.mono fun _ h => h.2.2.2.symm))
  have hμS : μ ∈ inequalityMultiplierSet I a (F q₀) :=
    ⟨hnon, fun i hi => hzero i (hinactive i hi), hstat⟩
  have hvS : v ∈ S := fun i hi => le_of_tendsto (hfirst i hi)
    ((hs.and hQ).mono fun n hn => mul_nonpos_of_nonneg_of_nonpos hn.1 (hn.2.1 i))
  have hprod (i : ι) : μ i * c i v = 0 := by
    by_cases hi : i ∈ I
    · by_cases hc : c i v = 0
      · rw [hc, mul_zero]
      · rw [hzero i (htight i hi hc), zero_mul]
    · rw [hzero i (hinactive i hi), zero_mul]
  have hdifference (w : E) (z : M) (hz : z ∈ inequalityMultiplierSet I a (F q₀)) :
      ⟪F q₀, w⟫ - ∑ i, z i * b i = -(∑ i, z i * c i w) := by
    have h := congrArg (fun y : E => ⟪y, w⟫) hz.2.2
    simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at h
    simp only [c, mul_add, Finset.sum_add_distrib]
    linarith
  have hweak (w : E) (hw : w ∈ S) (z : M)
      (hz : z ∈ inequalityMultiplierSet I a (F q₀)) :
      ∑ i, z i * b i ≤ ⟪F q₀, w⟫ := by
    apply sub_nonneg.mp
    rw [hdifference w z hz, neg_nonneg]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ I
    · exact mul_nonpos_of_nonneg_of_nonpos (hz.1 i) (hw i hi)
    · simp [hz.2.1 i hi]
  have hvval : ⟪F q₀, v⟫ = ∑ i, μ i * b i := by
    apply sub_eq_zero.mp
    rw [hdifference v μ hμS]
    simp only [hprod, Finset.sum_const_zero, neg_zero]
  have hvD : v ∈ D := ⟨hvS, fun w hw => hvval.trans_le (hweak w hw μ hμS)⟩
  have hmax : μ ∈ directionalCriticalMultipliers I a b (F q₀) :=
    ⟨hμS, fun z hz => (hweak v hvS z hz).trans_eq hvval⟩
  let R (n : ℕ) := s n • (F (q n) - F q₀) +
    ∑ i, ell n i • (s n • (partialGradient (g i) (q n) - a i))
  have hL : fderiv ℝ (fun p => F p + ∑ i, μ i • partialGradient (g i) p) q₀ =
      fderiv ℝ F q₀ + ∑ i, μ i • fderiv ℝ (partialGradient (g i)) q₀ :=
    (hF.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ => (hAd i).const_smul (μ i))).fderiv
  have hR : Tendsto R atTop (𝓝 (L (v, dp))) := by
    have h := (scaled_derivative_limit hF.hasFDerivAt hq hs hdir).add
      (tendsto_finsetSum Finset.univ fun i _ => (hell i).smul
        (scaled_derivative_limit (hAd i) hq hs hdir))
    simpa only [L, hL, add_apply, sum_apply, smul_apply, R, a] using h
  refine ⟨hmax, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hvD, fun w hw => ?_⟩⟩
  have hwF : ⟪F q₀, w - v⟫ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm (isMinOn_iff.mp hw.2 _ hvS) (isMinOn_iff.mp hvD.2 _ hw.1)
  have hsum : ∀ᶠ n in atTop, ∀ i, ell n i * ⟪a i, w - v⟫ ≤ 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ I
    · by_cases hc : c i v = 0
      · filter_upwards [hQ] with n hn
        apply mul_nonpos_of_nonneg_of_nonpos (hn.2.1 i)
        have he : ⟪a i, w - v⟫ = c i w - c i v := by simp only [c, inner_sub_right]; ring
        rw [he, hc, sub_zero]
        exact hw.1 i hi
      · exact (htight i hi hc).mono fun _ h => by simp [h]
    · exact (hinactive i hi).mono fun _ h => by simp [h]
  apply ge_of_tendsto (hR.inner tendsto_const_nhds)
  filter_upwards [hQ, hs, hsum] with n hn hsn hsum'
  have hR' : R n = -s n • (F q₀ + ∑ i, ell n i • a i) := by
    have h : R n = s n • ((F (q n) + ∑ i, ell n i • partialGradient (g i) (q n)) -
        (F q₀ + ∑ i, ell n i • a i)) := by
      simp only [R, smul_sub, smul_add, Finset.smul_sum, smul_smul, mul_comm (s n),
        Finset.sum_sub_distrib]
      abel
    rw [h, hn.2.2.2, zero_sub, smul_neg, neg_smul]
  rw [hR', real_inner_smul_left, inner_add_left, sum_inner, hwF, zero_add]
  simp only [real_inner_smul_left]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hsn)
    (Finset.sum_nonpos fun i _ => hsum' i)


private theorem isBounded_base_multipliers {I : Set ι} {a : ι → E} {f d : E}
    (hd : ∀ i ∈ I, ⟪a i, d⟫ < 0) :
    IsBounded (inequalityMultiplierSet I a f) := by
  classical
  let e (i : Option ι) : ℝ := i.elim' 1 fun j => if j ∈ I then -⟪a j, d⟫ else 1
  have he (i : Option ι) : 0 < e i := by
    cases i with
    | none => exact zero_lt_one
    | some j =>
      by_cases hj : j ∈ I
      · simpa only [e, Option.elim'_some, hj, ite_true] using neg_pos.mpr (hd j hj)
      · simpa only [e, Option.elim'_some, hj, ite_false] using (zero_lt_one : (0 : ℝ) < 1)
  let huniv : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' huniv e
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => he i
  let C := |⟪f, d⟫| / δ
  let B : Set (ι → ℝ) := Set.pi univ fun _ => Icc 0 C
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let T := (EuclideanSpace.equiv ι ℝ).symm
  apply (hB.image T.continuous).isBounded.subset
  intro z hz
  refine ⟨EuclideanSpace.equiv ι ℝ z, ?_, (EuclideanSpace.equiv ι ℝ).symm_apply_apply z⟩
  refine Set.mem_pi.mpr fun i _ => ⟨hz.1 i, ?_⟩
  have hneg (j : ι) : δ * z j ≤ -(z j * ⟪a j, d⟫) := by
    by_cases hj : j ∈ I
    · have hp := Finset.inf'_le e (Finset.mem_univ (some j))
      simp only [e, Option.elim'_some, hj, ite_true] at hp
      rw [mul_comm δ, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hp (hz.1 j)
    · simp [hz.2.1 j hj]
  have hstat := congrArg (fun u : E => ⟪u, d⟫) hz.2.2
  simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at hstat
  apply (le_div_iff₀ hδ).mpr
  calc
    _ = δ * z i := mul_comm ..
    _ ≤ δ * ∑ j, z j := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)) hδ.le
    _ ≤ -(∑ j, z j * ⟪a j, d⟫) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hneg j
    _ = ⟪f, d⟫ := (eq_neg_of_add_eq_zero_left hstat).symm
    _ ≤ _ := le_abs_self _

set_option maxHeartbeats 800000 in
-- This proof composes subsequence limits of the field and all active gradients.
/-- The strict MFCQ direction at the base point ensures an accumulating
multiplier for perturbations along any convergent sequence of scaled directions. -/
theorem exists_directional_avi_of_tendsto_parametric_solutions
    {g : ι → E × P → ℝ} {F : E × P → E} {q₀ : E × P} {v : E} {dp : P}
    {q : ℕ → E × P} {s : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hdir : Tendsto (fun n => s n • (q n - q₀)) atTop (𝓝 (v, dp)))
    (hx : IsVariationalInequalitySolution (fun x => F (x, q₀.2)) 0 0
      {x | ∀ i, g i (x, q₀.2) ≤ 0} q₀.1)
    (hQ : ∀ᶠ n in atTop, IsVariationalInequalitySolution (fun x => F (x, (q n).2)) 0 0
      {x | ∀ i, g i (x, (q n).2) ≤ 0} (q n).1)
    (hF : DifferentiableAt ℝ F q₀) (hg : ∀ i, ContDiffAt ℝ 2 (g i) q₀)
    (hd : ∃ d : E, ∀ i, g i q₀ = 0 → ⟪partialGradient (g i) q₀, d⟫ < 0) :
    let I := {i | g i q₀ = 0}
    let a := fun i => partialGradient (g i) q₀
    let b := fun i => fderiv ℝ (g i) q₀ (0, dp)
    ∃ μ ∈ directionalCriticalMultipliers I a b (F q₀),
      let L := fderiv ℝ (fun p => F p + ∑ i, μ i • partialGradient (g i) p) q₀
      IsVariationalInequalitySolution (fun z => L (z, dp)) 0 0
        (directionalCriticalPrimalSet I a b (F q₀)) v := by
  classical
  let I (p : E × P) := {i | g i p = 0}
  let a (p : E × P) := fun i => partialGradient (g i) p
  let S (p : E × P) := inequalityMultiplierSet (I p) (a p) (F p)
  let R (p : E × P) := ‖F p - F q₀‖ + ∑ i with g i q₀ = 0, ‖a p i - a q₀ i‖
  have hg1 (i : ι) : ContDiffAt ℝ 1 (g i) q₀ := (hg i).of_le (by norm_num)
  obtain ⟨c, hc, hn⟩ := eventually_parametric_viInequalityMultipliers_close hx hg1
    hF.continuousAt hd
  have hchoose : ∀ᶠ n in atTop, ∃ ell ∈ S (q n), ∃ μ ∈ S q₀, ‖ell - μ‖ ≤ c * R (q n) := by
    filter_upwards [hq.eventually hn, hQ] with n hnear hsol
    obtain ⟨⟨ell, hell⟩, hM⟩ := hnear hsol
    obtain ⟨μ, hμ, hb⟩ := hM ell hell
    exact ⟨ell, hell, μ, hμ, hb⟩
  let ell (n : ℕ) : M := if h : ∃ ell ∈ S (q n), ∃ μ ∈ S q₀,
    ‖ell - μ‖ ≤ c * R (q n) then h.choose else 0
  let μ (n : ℕ) : M := if h : ∃ ell ∈ S (q n), ∃ μ ∈ S q₀,
    ‖ell - μ‖ ≤ c * R (q n) then h.choose_spec.2.choose else 0
  have hsel : ∀ᶠ n in atTop, ell n ∈ S (q n) ∧ μ n ∈ S q₀ ∧
      ‖ell n - μ n‖ ≤ c * R (q n) := hchoose.mono fun n h => by
    simp only [ell, μ, dite_eq_left h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec⟩
  obtain ⟨d, hd⟩ := hd
  have hb : IsBounded (S q₀) := isBounded_base_multipliers (d := d) hd
  obtain ⟨μ₀, _, φ, hφ, hμ⟩ := tendsto_subseq_of_frequently_bounded hb
    (hsel.mono fun _ h => h.2.1).frequently
  have hR : Tendsto (fun n => c * R (q n)) atTop (𝓝 0) := by
    have h1 := ((hF.continuousAt.tendsto.comp hq).sub_const (F q₀)).norm
    have h2 (i : ι) := (((continuousAt_partialGradient (hg1 i)).tendsto.comp hq).sub_const
      (a q₀ i)).norm
    have ht := (h1.add (tendsto_finsetSum (Finset.univ.filter fun i => g i q₀ = 0)
      fun i _ => h2 i)).const_mul c
    simpa only [a, R, Function.comp_apply, sub_self, norm_zero, Finset.sum_const_zero,
      add_zero, mul_zero] using ht
  have he : Tendsto (fun n => ell n - μ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hsel.mono fun _ h => h.2.2) hR
  have hsub := hφ.tendsto_atTop
  have hell : Tendsto (ell ∘ φ) atTop (𝓝 μ₀) := by
    have hl := (he.comp hsub).add hμ
    change Tendsto (fun n => ell (φ n)) atTop (𝓝 μ₀)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hl
  have hQ' : ∀ᶠ n in atTop, (∀ i, g i (q n) ≤ 0) ∧ ell n ∈ S (q n) := by
    filter_upwards [hQ, hsel] with n hn h
    exact ⟨hn.1, h.1⟩
  obtain ⟨hM, hV⟩ := directional_avi_of_tendsto_parametric_multipliers (s := s ∘ φ)
    (hq.comp hsub) (hsub.eventually hs) (hdir.comp hsub) hell (hsub.eventually hQ') hF hg
  exact ⟨μ₀, hM, hV⟩

end Constrained
