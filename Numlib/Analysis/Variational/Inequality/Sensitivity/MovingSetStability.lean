/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Parameter
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation

/-!
# Local stability with moving feasible sets
-/

open Bornology Filter Metric Set Topology

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {p₀ : P} {x : E}

/-- A family of continuous maps that is jointly continuous at the base
parameter on an isolating boundary preserves a nonzero index there. -/
theorem BrouwerDegree.eventually_exists_zero_of_locally_jointlyContinuous (d : BrouwerDegree E)
    {G : P → E → E} (hc : ∀ᶠ p in 𝓝 p₀, Continuous (G p))
    (hJ : ∀ᶠ z in 𝓝 x, ContinuousAt (fun q : P × E => G q.1 q.2) (p₀, z))
    (hx : G p₀ x = 0) (hi : d.index (G p₀) x ≠ 0) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 p₀, ∃ z ∈ U, G p z = 0 := by
  obtain ⟨V, hV⟩ : ∃ V, BrouwerDegree.IsIsolatingNeighborhood (G p₀) x V := by
    by_contra hn
    exact hi (by simp only [BrouwerDegree.index, dite_eq_right hn])
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hV.1.1.mem_nhds hV.2.1) hU) hJ)
  let W := ball x (r / 2)
  have hWx : x ∈ W := mem_ball_self (half_pos hr)
  have ho : IsOpen W := isOpen_ball
  have hcl : closure W ⊆ (V ∩ U) ∩ {z | ContinuousAt (fun q : P × E => G q.1 q.2) (p₀, z)} :=
    closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hr)).trans hrV)
  have hG0 : Continuous (G p₀) := mem_of_mem_nhds hc
  have havoid (z : E) (hz : z ∈ frontier W) : G p₀ z ≠ 0 := by
    intro he
    have h := hV.2.2 z (hcl hz.1).1.1 (he.trans hx.symm)
    exact hz.2 (ho.interior_eq.symm ▸ h ▸ hWx)
  have hadm : BrouwerDegree.Admissible (G p₀) W 0 := by
    refine ⟨ho, isBounded_ball, hG0.continuousOn, ?_⟩
    rintro ⟨z, hz, he⟩
    exact havoid z hz he
  have hiso : BrouwerDegree.IsIsolatingNeighborhood (G p₀) x W :=
    ⟨hx.symm ▸ hadm, hWx, fun z hz h => hV.2.2 z (hcl (subset_closure hz)).1.1 h⟩
  have hne : d.value (G p₀) W 0 ≠ 0 := by rwa [← hx, ← d.index_eq_value hiso]
  have hcompact : IsCompact (frontier W) :=
    isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hclose : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ frontier W, dist (G p z) (G p₀ z) < dist (G p₀ z) 0 := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro z hz
    have hbase : ContinuousAt (fun q : P × E => G p₀ q.2) (p₀, z) :=
      hG0.continuousAt.comp continuous_snd.continuousAt
    exact (((hcl hz.1).2).dist hbase).eventually_lt (hbase.dist continuousAt_const)
      (by simpa only [dist_self] using dist_pos.mpr (havoid z hz))
  filter_upwards [hc, hclose] with p hpc hnear
  obtain ⟨haP, he⟩ := d.admissible_and_value_eq_of_boundary_close hadm hpc.continuousOn hnear
  obtain ⟨z, hz, h⟩ := d.exists_preimage_of_value_ne_zero haP (he ▸ hne)
  exact ⟨z, (hcl (subset_closure hz)).1.2, h⟩

/-- Joint continuity near every base point is sufficient for nearby zeros. -/
theorem BrouwerDegree.eventually_exists_zero_of_jointlyContinuous (d : BrouwerDegree E)
    {G : P → E → E} (hc : ∀ᶠ p in 𝓝 p₀, Continuous (G p))
    (hJ : ∀ z, ContinuousAt (fun q : P × E => G q.1 q.2) (p₀, z))
    (hx : G p₀ x = 0) (hi : d.index (G p₀) x ≠ 0) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 p₀, ∃ z ∈ U, G p z = 0 :=
  d.eventually_exists_zero_of_locally_jointlyContinuous hc (Eventually.of_forall hJ) hx hi hU

variable {K : P → Set E} {F : E × P → E}

/-- Local joint continuity of the projector and a nonzero normal index
give solutions in any neighborhood of the base VI solution. -/
theorem eventually_exists_isVariationalInequalitySolution_of_local_projector_index_ne_zero
    (d : BrouwerDegree E) (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hnear : ∀ᶠ p in 𝓝 p₀, (K p).Nonempty)
    (hP : ∀ᶠ z in 𝓝 (x - F (x, p₀)),
      ContinuousAt (fun q : P × E => bestApprox (K q.1) q.2) (p₀, z))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hi : d.index (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (x - F (x, p₀)) ≠ 0) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 p₀, ∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let G (p : P) := variationalInequalityNormalMap (K p) (fun w => F (w, p))
  let z := x - F (x, p₀)
  let Q (q : P × E) := bestApprox (K q.1) q.2
  have hne : (K p₀).Nonempty := ⟨x, hx.1⟩
  have hPx : Q (p₀, z) = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne (hcl p₀) (hcv p₀)).mp hx)).symm
  have hz : G p₀ z = 0 := by
    change F (Q (p₀, z), p₀) + z - Q (p₀, z) = 0
    rw [hPx]
    dsimp only [z]
    abel
  have hcont : ∀ᶠ p in 𝓝 p₀, Continuous (G p) := hnear.mono fun p hp => by
    have hQ := (lipschitzWith_bestApprox hp (hcl p) (hcv p)).continuous
    exact ((hF.comp (hQ.prodMk continuous_const)).add continuous_id).sub hQ
  have hJ : ∀ᶠ w in 𝓝 z, ContinuousAt (fun q : P × E => G q.1 q.2) (p₀, w) :=
    hP.mono fun _ hw =>
      ((hF.continuousAt.comp (hw.prodMk continuous_fst.continuousAt)).add
        continuous_snd.continuousAt).sub hw
  have hQAt : ContinuousAt Q (p₀, z) := hP.self_of_nhds
  have hQN : Q ⁻¹' N ∈ 𝓝 (p₀, z) := hQAt (show N ∈ 𝓝 (Q (p₀, z)) by rwa [hPx])
  obtain ⟨U, hU, W, hW, hQW⟩ := mem_nhds_prod_iff.mp hQN
  have hex := d.eventually_exists_zero_of_locally_jointlyContinuous hcont hJ hz hi hW
  filter_upwards [hU, hnear, hex] with p hp hpn hG
  obtain ⟨w, hw, hw0⟩ := hG
  exact ⟨Q (p, w), hQW ⟨hp, hw⟩,
    ((variationalInequalityNormalMap_eq_zero_iff hpn (hcl p) (hcv p)).mp hw0).1⟩

/-- Converging closed convex feasible sets give local existence if the
fixed-slice normal map has nonzero index. -/
theorem eventually_exists_isVariationalInequalitySolution_of_movingSet_index_ne_zero
    (d : BrouwerDegree E) (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hi : d.index (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (x - F (x, p₀)) ≠ 0) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 p₀, ∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hnear, hP⟩ :=
    (eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hcv ⟨x, hx.1⟩).mpr hlim
  exact eventually_exists_isVariationalInequalitySolution_of_local_projector_index_ne_zero
    d hcl hcv hF hnear (Eventually.of_forall hP) hx hi hN

/-- Nearby existence and uniqueness on the closure of a bounded
localization force uniform convergence of its moving-set VI solutions. -/
theorem tendsto_sSup_norm_sub_movingSet_solutions_of_local_projector
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hnear : ∀ᶠ p in 𝓝 p₀, (K p).Nonempty)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    {N : Set E} (hb : IsBounded N)
    (hP : ∀ y ∈ closure N, ContinuousAt (fun q : P × E => bestApprox (K q.1) q.2)
      (p₀, y - F (y, p₀)))
    (huniq : {y | IsVariationalInequalitySolution (fun w => F (w, p₀)) 0 0 (K p₀) y} ∩
      closure N ⊆ {x})
    (hex : ∀ᶠ p in 𝓝 p₀, ∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) :
    Tendsto (fun p => sSup ((fun y => ‖y - x‖) ''
      ({y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y} ∩ N)))
      (𝓝 p₀) (𝓝 0) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let R (p : P) := variationalInequalityNaturalMap (K p) (fun w => F (w, p))
  let S (p : P) := {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y} ∩ N
  have hne : (K p₀).Nonempty := ⟨x, hx.1⟩
  have hJ (w : E) (hw : w ∈ closure N) : ContinuousAt (fun q : P × E => R q.1 q.2) (p₀, w) := by
    have hg : Continuous (fun q : P × E => (q.1, q.2 - F (q.2, q.1))) :=
      continuous_fst.prodMk (continuous_snd.sub
        (hF.comp (continuous_snd.prodMk continuous_fst)))
    let φ (q : P × E) := (q.1, q.2 - F (q.2, q.1))
    have hφ : ContinuousAt φ (p₀, w) := hg.continuousAt
    have hQ : ContinuousAt (fun q : P × E => bestApprox (K q.1) q.2) (φ (p₀, w)) :=
      hP w hw
    exact continuous_snd.continuousAt.sub (hQ.comp hφ)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ p in 𝓝 p₀, ∀ y ∈ S p, ‖y - x‖ < ε := by
    let C := closure N \ ball x ε
    have hC : IsCompact C := hb.isCompact_closure.diff isOpen_ball
    have havoid : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ C, R p y ≠ 0 := by
      apply hC.eventually_forall_of_forall_eventually
      intro y hy
      have hn : R p₀ y ≠ 0 := by
        intro h
        have hsol := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne (hcl p₀)
          (hcv p₀)).mpr h
        have he := mem_singleton_iff.mp (huniq ⟨hsol, hy.1⟩)
        exact hy.2 (he.symm ▸ mem_ball_self hε)
      exact (hJ y hy.1) (isOpen_compl_singleton.mem_nhds hn)
    filter_upwards [hnear, havoid] with p hp hav y hy
    by_contra! hn
    have hyC : y ∈ C := ⟨subset_closure hy.2, fun h => hn.not_gt (by simpa [dist_eq_norm] using h)⟩
    exact hav y hyC ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hp (hcl p)
      (hcv p)).mp hy.1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsmall (ε / 2) (half_pos hε), hex] with p hpc hpx
  have hS : (S p).Nonempty := by
    obtain ⟨y, hy, hys⟩ := hpx
    exact ⟨y, hys, hy⟩
  let T := (fun y => ‖y - x‖) '' S p
  have hT : T.Nonempty := hS.image _
  have hbound : ∀ t ∈ T, t ≤ ε / 2 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hpc y hy).le
  have hnonneg : 0 ≤ sSup T := by
    obtain ⟨y, hy⟩ := hS
    exact (norm_nonneg _).trans (le_csSup ⟨_, hbound⟩ (mem_image_of_mem _ hy))
  change dist (sSup T) 0 < ε
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact (csSup_le hT hbound).trans_lt (half_lt_self hε)

/-- Under convergence of the feasible sets, a bounded region whose closure
contains exactly one base solution has uniform attraction of nearby solutions. -/
theorem tendsto_sSup_norm_sub_movingSet_solutions
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    {N : Set E} (hb : IsBounded N)
    (huniq : {y | IsVariationalInequalitySolution (fun w => F (w, p₀)) 0 0 (K p₀) y} ∩
      closure N ⊆ {x})
    (hex : ∀ᶠ p in 𝓝 p₀, ∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) :
    Tendsto (fun p => sSup ((fun y => ‖y - x‖) ''
      ({y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y} ∩ N)))
      (𝓝 p₀) (𝓝 0) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hnear, hP⟩ :=
    (eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hcv ⟨x, hx.1⟩).mpr hlim
  exact tendsto_sSup_norm_sub_movingSet_solutions_of_local_projector hcl hcv hF hnear hx hb
    (fun y _ => hP (y - F (y, p₀))) huniq hex
