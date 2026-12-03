/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.EReal.Lemmas
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Parameter trajectories of variational inequalities

Limits of regularized solutions solve the corresponding limiting variational
inequality when the fields are continuous on the closed feasible set.
-/

open Bornology Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F G : E → E}

/-- A limit of solutions of standard variational inequalities is a solution
if the feasible set is closed and the evaluated fields converge. -/
theorem IsVariationalInequalitySolution.of_tendsto {α : Type*} {l : Filter α} [NeBot l]
    {u : α → E} {A : α → E → E} {z : E}
    (hsol : ∀ᶠ n in l, IsVariationalInequalitySolution (A n) 0 0 K (u n))
    (hcl : IsClosed K) (hu : Tendsto u l (𝓝 z))
    (hA : Tendsto (fun n => A n (u n)) l (𝓝 (F z))) :
    IsVariationalInequalitySolution F 0 0 K z := by
  have huK : ∀ᶠ n in l, u n ∈ K :=
    hsol.mono fun _ hn => (isVariationalInequalitySolution_zero_zero_iff.mp hn).1
  refine isVariationalInequalitySolution_zero_zero_iff.mpr
    ⟨hcl.mem_of_tendsto hu huK, fun y hy => ?_⟩
  exact ge_of_tendsto (hA.inner (tendsto_const_nhds.sub hu))
    (hsol.mono fun _ hn => (isVariationalInequalitySolution_zero_zero_iff.mp hn).2 y hy)

/-- A trajectory assigns to each positive parameter a solution of the VI
obtained by adding that parameter times a fixed regularizing field. -/
def IsVariationalInequalityRegularizationTrajectory (K : Set E) (F G : E → E)
    (u : ℝ → E) : Prop :=
  ∀ t > 0, IsVariationalInequalitySolution (fun x => F x + t • G x) 0 0 K (u t)

namespace IsVariationalInequalityRegularizationTrajectory

variable {u : ℝ → E} (h : IsVariationalInequalityRegularizationTrajectory K F G u)

include h

/-- A regularization trajectory is feasible at every positive parameter. -/
theorem mem {t : ℝ} (ht : 0 < t) : u t ∈ K :=
  (isVariationalInequalitySolution_zero_zero_iff.mp (h t ht)).1

/-- Cluster points at a parameter limit solve the VI at that parameter. -/
theorem solution_of_mapClusterPt {l : Filter ℝ} {t : ℝ} {z : E}
    (hcl : IsClosed K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (ht : l ≤ 𝓝 t) (hpos : ∀ᶠ s in l, 0 < s) (hz : MapClusterPt z l u) :
    IsVariationalInequalitySolution (fun x => F x + t • G x) 0 0 K z := by
  let L := comap u (𝓝 z) ⊓ l
  have : NeBot L := neBot_inf_comap_iff_map'.mpr hz
  have hu : Tendsto u L (𝓝 z) := tendsto_comap.mono_left inf_le_left
  have hp : ∀ᶠ s in L, 0 < s := hpos.filter_mono inf_le_right
  have huK : ∀ᶠ s in L, u s ∈ K := hp.mono fun _ hs => h.mem hs
  have hzK : z ∈ K := hcl.mem_of_tendsto hu huK
  have huw : Tendsto u L (𝓝[K] z) := tendsto_nhdsWithin_iff.mpr ⟨hu, huK⟩
  have hs : Tendsto (fun s : ℝ => s) L (𝓝 t) := (tendsto_id'.mpr ht).mono_left inf_le_right
  have hA := ((hF z hzK).tendsto.comp huw).add (hs.smul ((hG z hzK).tendsto.comp huw))
  exact IsVariationalInequalitySolution.of_tendsto (hp.mono fun s hs => h s hs) hcl hu hA

/-- A trajectory with a cluster point at a vanishing parameter gives a solution
to the original, unregularized VI. -/
theorem solution_of_mapClusterPt_zero {z : E} (hcl : IsClosed K)
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) u) :
    IsVariationalInequalitySolution F 0 0 K z := by
  simpa only [zero_smul, add_zero] using h.solution_of_mapClusterPt hcl hF hG
    nhdsWithin_le_nhds (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) hz

omit h [InnerProductSpace ℝ E] in
/-- Eventual boundedness as the regularization parameter decreases to zero
is equivalent to finiteness of the upper limit of the trajectory norms. -/
theorem limsup_norm_lt_top_iff {u : ℝ → E} :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ ↔
      ∃ R : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u t‖ ≤ R := by
  constructor
  · intro hlim
    obtain ⟨R, hR, -⟩ := EReal.exists_between_coe_real hlim
    exact ⟨R, (eventually_lt_of_limsup_lt hR).mono fun _ hq => (EReal.coe_lt_coe_iff.mp hq).le⟩
  · rintro ⟨R, hR⟩
    exact (limsup_le_of_le (h := hR.mono fun _ ht => EReal.coe_le_coe_iff.mpr ht)).trans_lt
      (EReal.coe_lt_top _)

omit h [InnerProductSpace ℝ E] in
/-- A convergent trajectory is bounded near zero. -/
theorem limsup_norm_lt_top_of_tendsto {u : ℝ → E} {z : E}
    (hz : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ :=
  limsup_norm_lt_top_iff.mpr ⟨‖z‖ + 1,
    (hz.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))).mono fun _ ht => ht.le⟩

/-- A regularization trajectory with bounded norms near zero has a cluster
point at zero, which solves the original VI. -/
theorem nonempty_solutions_of_limsup_norm_lt_top [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hb : limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤) :
    {z | IsVariationalInequalitySolution F 0 0 K z}.Nonempty := by
  obtain ⟨R, hR⟩ := limsup_norm_lt_top_iff.mp hb
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R := by
    simpa only [mem_closedBall, dist_zero_right] using hR
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E) R).exists_mapClusterPt_of_frequently
    hmem.frequently
  exact ⟨z, h.solution_of_mapClusterPt_zero hcl hF hG hz⟩

end IsVariationalInequalityRegularizationTrajectory
