/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Natural maps of P fields on products

Fibers of the natural residual solve translated variational inequalities.
Global P gives injectivity and openness of the residual. Positive identity
regularizations yield open embeddings converging uniformly on bounded sets.
-/

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace

namespace ProductVI

/-- Each block pairing against a solution is bounded by the natural residual
and an increment bound centered at the solution. -/
theorem blockPairing_le_naturalMap_of_norm_sub_le
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E}
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    {a x : PiLp 2 E} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    {L : ℝ} (hL : ‖F x - F a‖ ≤ L * ‖x - a‖) (hL₀ : 0 ≤ L) (i : ι) :
    blockPairing F x a i ≤ (1 + L) * ‖x - a‖ *
      ‖variationalInequalityNaturalMap (feasible K) F x‖ := by
  let D := feasible K
  let p := bestApprox D (x - F x)
  let r := x - p
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hne : D.Nonempty := ⟨a, haK⟩
  have hPc : IsClosed D := isClosed_feasible hcl
  have hPv : Convex ℝ D := convex_feasible hcv
  have hp : IsVariationalInequalitySolution (fun _ => F x - r) 0 0 D p := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨bestApprox_mem hne hPc hPv _, fun y hy => ?_⟩
    have hs := inner_sub_bestApprox_le_zero hne hPc hPv (x - F x) y hy
    have he : x - F x - p = -(F x - r) := by dsimp only [r]; abel
    change ⟪x - F x - p, y - p⟫_ℝ ≤ 0 at hs
    rwa [he, inner_neg_left, neg_nonpos] at hs
  have hp' := isVariationalInequalitySolution_zero_zero_pi_iff.mp hp
  have ha' := isVariationalInequalitySolution_zero_zero_pi_iff.mp ha
  have hpi := (hp' i).2 (a i) ((ha' i).1)
  have hai := (ha' i).2 (p i) ((hp' i).1)
  change 0 ≤ ⟪F x i - r i, a i - p i⟫_ℝ at hpi
  have hm : ⟪F x i - F a i, p i - a i⟫_ℝ ≤ ⟪r i, p i - a i⟫_ℝ := by
    rw [show a i - p i = -(p i - a i) by abel, inner_neg_right, inner_sub_left] at hpi
    rw [inner_sub_left]
    linarith only [hpi, hai]
  have he (j : ι) : p j - a j = (x - a) j - r j := by
    change p j - a j = x j - a j - (x j - p j)
    abel
  rw [he, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at hm
  have hbound : blockPairing F x a i ≤ (1 + L) * ‖x - a‖ * ‖r‖ := by
    have hr := norm_nonneg r
    have hx := norm_nonneg (x - a)
    have h₁ := (real_inner_le_norm (r i) ((x - a) i)).trans
      (mul_le_mul (PiLp.norm_apply_le r i) (PiLp.norm_apply_le (x - a) i) (norm_nonneg _) hr)
    have h₂ := (real_inner_le_norm ((F x - F a) i) (r i)).trans
      (mul_le_mul ((PiLp.norm_apply_le (F x - F a) i).trans hL)
        (PiLp.norm_apply_le r i) (norm_nonneg _) (mul_nonneg hL₀ hx))
    change ⟪F x i - F a i, (x - a) i⟫_ℝ ≤ _
    change ⟪F x i - F a i, r i⟫_ℝ ≤ _ at h₂
    linarith only [hm, h₁, h₂, sq_nonneg ‖r i‖]
  exact hbound

section Projection

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {D : Set W} {F G : W → W}

/-- The fiber of the natural map at a value is the corresponding translated VI. -/
theorem naturalMap_eq_iff_solution_translate
    (hne : D.Nonempty) (hcl : IsClosed D) (hc : Convex ℝ D) (q x : W) :
    variationalInequalityNaturalMap D F x = q ↔
      IsVariationalInequalitySolution (fun y => F (q + y) - q) 0 0 D (x - q) := by
  rw [isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hc]
  unfold variationalInequalityNaturalMap
  have harg : x - q - (F (q + (x - q)) - q) = x - F x := by
    rw [show q + (x - q) = x by abel]
    abel
  rw [harg, show x - q - bestApprox D (x - F x) =
    (x - bestApprox D (x - F x)) - q by abel, sub_eq_zero]

/-- A change in the field changes the natural residual at a point by at most
the size of the field change there. -/
theorem dist_naturalMap_le
    (hne : D.Nonempty) (hcl : IsClosed D) (hc : Convex ℝ D) (x : W) :
    dist (variationalInequalityNaturalMap D F x) (variationalInequalityNaturalMap D G x) ≤
      dist (F x) (G x) := by
  have hp := (lipschitzWith_bestApprox hne hcl hc).dist_le_mul (x - F x) (x - G x)
  rw [NNReal.coe_one, one_mul] at hp
  rw [variationalInequalityNaturalMap, variationalInequalityNaturalMap,
    dist_eq_norm, show x - bestApprox D (x - F x) - (x - bestApprox D (x - G x)) =
      -(bestApprox D (x - F x) - bestApprox D (x - G x)) by abel, norm_neg, ← dist_eq_norm]
  refine hp.trans_eq ?_
  rw [dist_eq_norm, show x - F x - (x - G x) = -(F x - G x) by abel,
    norm_neg, ← dist_eq_norm]

/-- A continuous field has a continuous natural residual on a nonempty closed convex set. -/
theorem continuous_naturalMap (hne : D.Nonempty) (hcl : IsClosed D) (hc : Convex ℝ D)
    (hF : Continuous F) : Continuous (variationalInequalityNaturalMap D F) :=
  continuous_id.sub ((lipschitzWith_bestApprox hne hcl hc).continuous.comp
    (continuous_id.sub hF))

end Projection

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

omit [Fintype ι] in
/-- Translating a globally P field in its argument and value preserves the P property. -/
theorem IsPOn.translate {F : V → V} (h : IsPOn F univ) (q r : V) (D : Set V) :
    IsPOn (fun y => F (q + y) - r) D := by
  intro x _ y _ hxy
  obtain ⟨i, hi⟩ := h (mem_univ (q + x)) (mem_univ (q + y))
    (fun he => hxy (add_left_cancel he))
  refine ⟨i, ?_⟩
  simpa only [blockPairing, PiLp.add_apply, PiLp.sub_apply, add_sub_add_left_eq_sub,
    sub_sub_sub_cancel_right] using hi

omit [Fintype ι] in
/-- A constant shift of the values of a P₀ field preserves P₀. -/
theorem IsPZeroOn.add_const {F : V → V} {D : Set V} (h : IsPZeroOn F D) (q : V) :
    IsPZeroOn (fun x => q + F x) D := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hp⟩ := h hx hy hxy
  exact ⟨i, hi, by simpa [blockPairing, PiLp.add_apply] using hp⟩

variable [∀ i, FiniteDimensional ℝ (E i)]

/-- A globally P field gives an injective natural map on a nonempty closed convex product. -/
theorem IsPOn.injective_naturalMap {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsPOn F univ) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) :
    Function.Injective (variationalInequalityNaturalMap (feasible K) F) := by
  let := FiniteDimensional.completeSpace ℝ V
  intro x y hxy
  let q := variationalInequalityNaturalMap (feasible K) F x
  have hmem {z : V} (hz : variationalInequalityNaturalMap (feasible K) F z = q) :
      IsVariationalInequalitySolution (fun w => F (q + w) - q) 0 0 (feasible K) (z - q) :=
    (naturalMap_eq_iff_solution_translate hne (isClosed_feasible hcl)
      (convex_feasible hc) q z).mp hz
  exact sub_left_inj.mp ((hP.translate q q _).subsingleton_solutions (hmem rfl) (hmem hxy.symm))

/-- A continuous globally P field gives an open embedding as its natural map.
The inverse is continuous locally because solutions of the translated VI
on a compact product box are unique and have a closed graph. -/
theorem IsPOn.isOpenEmbedding_naturalMap {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsPOn F univ) (hF : Continuous F) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) :
    IsOpenEmbedding (variationalInequalityNaturalMap (feasible K) F) := by
  classical
  let := FiniteDimensional.completeSpace ℝ V
  have hKcl := isClosed_feasible hcl
  have hKcv := convex_feasible hc
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_naturalMap hne hKcl hKcv hF) (hP.injective_naturalMap hne hcl hc) ?_
  intro O hO
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hxO, rfl⟩
  let q₀ := variationalInequalityNaturalMap (feasible K) F x
  let u := x - q₀
  let L (q : V) (y : V) := F (q + y) - q
  have hu : IsVariationalInequalitySolution (L q₀) 0 0 (feasible K) u :=
    (naturalMap_eq_iff_solution_translate hne hKcl hKcv q₀ x).mp rfl
  let C (i : ι) := K i ∩ closedBall (u i) 1
  let D := feasible C
  have huD : u ∈ D := fun i =>
    ⟨(isVariationalInequalitySolution_zero_zero_iff.mp hu).1 i, mem_closedBall_self zero_le_one⟩
  have hDne : D.Nonempty := ⟨u, huD⟩
  have hDcv : Convex ℝ D := convex_feasible (fun i => (hc i).inter (convex_closedBall _ _))
  have hDc : IsCompact D := by
    have he : D = (PiLp.homeomorph 2 E) ⁻¹' {y | ∀ i, y i ∈ C i} := rfl
    rw [he]
    exact (PiLp.homeomorph 2 E).isCompact_preimage.mpr
      (isCompact_pi_infinite fun i => (isCompact_closedBall (u i) 1).inter_left (hcl i))
  have hLc (q : V) : Continuous (L q) :=
    (hF.comp (continuous_const.add continuous_id)).sub continuous_const
  have hex (q : V) : ∃! y, IsVariationalInequalitySolution (L q) 0 0 D y := by
    obtain ⟨y, hy⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hDne hDc hDcv
      (hLc q).continuousOn).1
    exact ⟨y, hy, fun v hv => (hP.translate q q D).subsingleton_solutions hv hy⟩
  choose y hy hyuniq using hex
  let s (q : V) : D := ⟨y q, (isVariationalInequalitySolution_zero_zero_iff.mp (hy q)).1⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  have hs : Continuous s := by
    apply continuous_of_isClosed_graph
    let M (p : V × D) := variationalInequalityNaturalMap D (L p.1) p.2.val
    have hLc' : Continuous (fun p : V × D => L p.1 p.2.val) :=
      (hF.comp (continuous_fst.add (continuous_subtypeVal.comp continuous_snd))).sub continuous_fst
    have hMc : Continuous M :=
      (continuous_subtypeVal.comp continuous_snd).sub
        ((lipschitzWith_bestApprox hDne hDc.isClosed hDcv).continuous.comp
          ((continuous_subtypeVal.comp continuous_snd).sub hLc'))
    have hgraph : s.graph = {p | M p = 0} := by
      ext p
      change s p.1 = p.2 ↔ M p = 0
      rw [← isVariationalInequalitySolution_iff_naturalMap_eq_zero hDne hDc.isClosed hDcv]
      exact ⟨fun h => congrArg Subtype.val h ▸ hy p.1,
        fun h => Subtype.ext (hyuniq p.1 p.2.val h).symm⟩
    rw [hgraph]
    exact isClosed_eq hMc continuous_const
  have hyc : Continuous y := continuous_subtypeVal.comp hs
  have hy₀ : y q₀ = u := by
    have hu' : IsVariationalInequalitySolution (L q₀) 0 0 D u := by
      have ht := isVariationalInequalitySolution_zero_zero_iff.mp hu
      exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨huD, fun w hw =>
        ht.2 w (fun i => (hw i).1)⟩
    exact (hyuniq q₀ u hu').symm
  have hcenter : y q₀ + q₀ = x := by rw [hy₀]; apply sub_add_cancel
  have hbNear : ∀ᶠ q in 𝓝 q₀, y q ∈ ball u 1 := by
    apply hyc.continuousAt.eventually
    rw [hy₀]
    exact ball_mem_nhds u one_pos
  have hONear : ∀ᶠ q in 𝓝 q₀, y q + q ∈ O := by
    have hx : y q₀ + q₀ ∈ O := by rwa [hcenter]
    exact (hyc.add continuous_id).continuousAt.eventually (hO.mem_nhds hx)
  filter_upwards [hbNear, hONear] with q hqBall hqO
  refine ⟨y q + q, hqO, ?_⟩
  apply (naturalMap_eq_iff_solution_translate hne hKcl hKcv q _).mpr
  rw [add_sub_cancel_right]
  let B := feasible (fun i => closedBall (u i) 1)
  have hD : D = feasible K ∩ B := by
    ext z
    exact forall_and
  have hB : ball u 1 ⊆ B := by
    intro z hz i
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z - u‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
    exact ((PiLp.norm_apply_le (z - u) i).trans hz'.le)
  have hI : y q ∈ interior B :=
    interior_maximal hB isOpen_ball hqBall
  exact (hD ▸ hy q).of_inter_of_mem_interior hKcv hI

/-- Positive identity regularizations of a continuous globally P₀ field give
natural maps that are open embeddings and converge uniformly on bounded sets. -/
theorem IsPZeroOn.exists_openEmbedding_approximation_naturalMap
    {K : ∀ i, Set (E i)} {F : V → V} (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) :
    ∃ G : ℕ → V → V, (∀ n, IsOpenEmbedding (G n)) ∧
      ∀ S : Set V, IsBounded S →
        TendstoUniformlyOn G (variationalInequalityNaturalMap (feasible K) F) atTop S := by
  let := FiniteDimensional.completeSpace ℝ V
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  let Fε (n : ℕ) (x : V) := F x + ε n • x
  refine ⟨fun n => variationalInequalityNaturalMap (feasible K) (Fε n), fun n => ?_, ?_⟩
  · have hsmul : Continuous (fun x : V => ε n • x) := by fun_prop
    have hFe : Continuous (Fε n) := hF.add hsmul
    exact (hP.isPOn_regularization (hε n)).isOpenEmbedding_naturalMap hFe hne hcl hc
  · intro S hS
    obtain ⟨C, hC, hCS⟩ := hS.exists_pos_norm_le
    refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
    have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => ε n * C) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hεlim.mul tendsto_const_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hr)] with n hn x hx
    rw [dist_comm]
    calc
      _ ≤ dist (Fε n x) (F x) := dist_naturalMap_le hne
        (isClosed_feasible hcl) (convex_feasible hc) x
      _ = ε n * ‖x‖ := by
        change dist (F x + ε n • x) (F x) = ε n * ‖x‖
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hε n)]
      _ ≤ ε n * C := mul_le_mul_of_nonneg_left (hCS x hx) (hε n).le
      _ < r := hn

end ProductVI
