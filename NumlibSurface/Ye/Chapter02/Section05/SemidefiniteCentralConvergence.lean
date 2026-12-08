import Numlib.Analysis.Analytic.FiniteDimensionalCurveSelection
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky
import NumlibSurface.Ye.Chapter02.Section05.SemidefiniteCentralRank

/-!
# Convergence of the semidefinite central path

Corollary 2.20(iii) of [ye1997interior] follows by applying analytic curve
selection to the central graph at an optimal maximal-rank cluster point.
The parameter coordinate of the arc covers a positive interval by the
intermediate value theorem. Uniqueness at each parameter identifies the
central path with the corresponding values along this arc.
-/

open Filter Metric Set Topology Matrix
open RealAnalyticGeometry
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

private theorem tendsto_of_semianalytic_graph_and_cluster
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ → E} {a : E}
    (hgraph : IsSemianalytic ((Ioi (0 : ℝ)).graphOn p))
    (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hμlim : Tendsto id (U : Filter ℝ) (𝓝 (0 : ℝ)) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ μ in (U : Filter ℝ), 0 < μ := hU self_mem_nhdsWithin
  have hcl : ((0 : ℝ), a) ∈ closure ((Ioi (0 : ℝ)).graphOn p) := by
    apply mem_closure_of_tendsto (hμlim.prodMk_nhds hlim)
    exact hpos.mono fun _ ht ↦ mem_graphOn.mpr ⟨ht, rfl⟩
  obtain ⟨δ, hδ, γ, hγ, hγ₀, hmap⟩ :=
    hgraph.hasAnalyticArcWithinAt_finiteDimensional hcl (by simp)
  have hγ₀₁ : (γ 0).1 = 0 := congrArg Prod.fst hγ₀
  have hγ₀₂ : (γ 0).2 = a := congrArg Prod.snd hγ₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (Prod.snd ∘ γ) 0 :=
    continuous_snd.continuousAt.comp (hγ 0 ⟨le_rfl, hδ.le⟩).continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually_mem (ball_mem_nhds _ hε))
  let t₀ := min (η / 2) δ
  have ht₀ : t₀ ∈ Ioc 0 δ := ⟨lt_min (half_pos hη) hδ, min_le_right _ _⟩
  have hpos₀ : 0 < (γ t₀).1 := (mem_graphOn.mp (hmap ht₀)).1
  have hIoc := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).mpr
    ⟨(γ t₀).1, hpos₀, subset_rfl (a := Ioc (0 : ℝ) (γ t₀).1)⟩
  filter_upwards [hIoc] with μ hμ
  have hcont₁ : ContinuousOn (Prod.fst ∘ γ) (Icc 0 t₀) :=
    (continuous_fst.continuousOn.comp hγ.continuousOn (mapsTo_univ _ _)).mono
      (Icc_subset_Icc_right ht₀.2)
  have hIVT := intermediate_value_Icc ht₀.1.le hcont₁
  obtain ⟨t, ht, htμ⟩ := hIVT (show μ ∈ Icc ((γ 0).1) ((γ t₀).1) by
    rw [hγ₀₁]
    exact ⟨hμ.1.le, hμ.2⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 fun he ↦
    hμ.1.ne' (htμ.symm.trans (he ▸ hγ₀₁))
  have hpt : p μ = (γ t).2 := by
    rw [← htμ]
    exact (mem_graphOn.mp (hmap ⟨htpos, ht.2.trans ht₀.2⟩)).2
  rw [hpt, ← hγ₀₂]
  apply hball
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)

private theorem isSemianalytic_setOf_forall {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] {f : ι → E → Prop}
    (h : ∀ i, IsSemianalytic {x | f i x}) :
    IsSemianalytic {x | ∀ i, f i x} := by
  convert IsSemianalytic.iInter_finite h using 1
  ext x
  simp

private theorem isSemianalytic_posDef_of_analytic_entries {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite n] {F : E → Matrix n n ℝ}
    (hF : ∀ i j, AnalyticOnNhd ℝ (fun x ↦ F x i j) univ) :
    IsSemianalytic {x | (F x).PosDef} := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let e := Fintype.equivFin n
  let : LinearOrder n := LinearOrder.lift' e e.injective
  have hSymm : IsSemianalytic {x | ∀ i j, F x j i = F x i j} :=
    isSemianalytic_setOf_forall fun i ↦ isSemianalytic_setOf_forall fun j ↦
      isSemianalytic_setOf_eq (hF j i) (hF i j)
  have hdet (k : n) : AnalyticOnNhd ℝ (fun x ↦ ((F x).leadingPrincipalSubmatrix k).det)
      univ := by
    simp only [Matrix.det_apply, Matrix.leadingPrincipalSubmatrix_apply]
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hF (σ i) i)
  have hminors : IsSemianalytic {x | ∀ k, 0 < ((F x).leadingPrincipalSubmatrix k).det} :=
    isSemianalytic_setOf_forall fun k ↦ isSemianalytic_setOf_lt analyticOnNhd_const (hdet k)
  convert hSymm.inter hminors using 1
  ext x
  change (F x).PosDef ↔ (∀ i j, F x j i = F x i j) ∧ _
  constructor
  · intro hx
    exact ⟨fun i j ↦ congrFun (congrFun hx.isHermitian.isSymm.eq i) j,
      hx.det_leadingPrincipalSubmatrix_pos⟩
  · rintro ⟨hsymm, hminors⟩
    have hs : (F x).IsSymm := Matrix.ext hsymm
    exact (Matrix.posDef_iff_forall_det_leadingPrincipalSubmatrix_pos
      (Matrix.isHermitian_iff_isSymm.mpr hs)).mpr hminors

private abbrev SDPTriple (m n : Type*) := Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem pspCentral_isSemianalytic (P : SemidefiniteProgram m n) :
    IsSemianalytic {q : ℝ × SDPTriple m n | IsPSPCentralPoint P q.1 q.2.1 q.2.2} := by
  let X (q : ℝ × SDPTriple m n) := q.2.1
  let y (q : ℝ × SDPTriple m n) := q.2.2.1
  let S (q : ℝ × SDPTriple m n) := q.2.2.2
  have hpair : AnalyticOnNhd ℝ (fun q : ℝ × SDPTriple m n ↦ q.2.2) univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hXa : AnalyticOnNhd ℝ X univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hya : AnalyticOnNhd ℝ y univ :=
    analyticOnNhd_fst.comp hpair (mapsTo_univ _ _)
  have hSa : AnalyticOnNhd ℝ S univ :=
    analyticOnNhd_snd.comp hpair (mapsTo_univ _ _)
  have hX (i j : n) : AnalyticOnNhd ℝ (fun q ↦ X q i j) univ :=
    analyticOnNhd_pi_iff.mp (analyticOnNhd_pi_iff.mp hXa i) j
  have hY (i : m) : AnalyticOnNhd ℝ (fun q ↦ y q i) univ :=
    analyticOnNhd_pi_iff.mp hya i
  have hS (i j : n) : AnalyticOnNhd ℝ (fun q ↦ S q i j) univ :=
    analyticOnNhd_pi_iff.mp (analyticOnNhd_pi_iff.mp hSa i) j
  have hXpos := isSemianalytic_posDef_of_analytic_entries hX
  have hSpos := isSemianalytic_posDef_of_analytic_entries hS
  have hprimal (k : m) :
      IsSemianalytic {q | matrixInner (P.A k) (X q) = P.b k} := by
    apply isSemianalytic_setOf_eq _ analyticOnNhd_const
    simp only [matrixInner, Matrix.trace, diag, Matrix.mul_apply, transpose_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun i _ ↦
      Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul (hX j i)
  have hdual (i j : n) :
      IsSemianalytic {q | (∑ k, y q k * P.A k i j) + S q i j = P.C i j} := by
    apply isSemianalytic_setOf_eq _ analyticOnNhd_const
    exact (Finset.analyticOnNhd_fun_sum _ fun k _ ↦ (hY k).mul analyticOnNhd_const).add (hS i j)
  have hpos : IsSemianalytic {q : ℝ × SDPTriple m n | 0 < q.1} :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst
  have hcent (i j : n) : IsSemianalytic {q | (X q * S q) i j = q.1 * (1 : Matrix n n ℝ) i j} := by
    apply isSemianalytic_setOf_eq _ (analyticOnNhd_fst.mul analyticOnNhd_const)
    simp only [Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦ (hX i k).mul (hS k j)
  have hD := isSemianalytic_setOf_forall fun i ↦ isSemianalytic_setOf_forall (hdual i)
  have hXS := isSemianalytic_setOf_forall fun i ↦ isSemianalytic_setOf_forall (hcent i)
  have hm := (hXpos.inter (isSemianalytic_setOf_forall hprimal)).inter
    ((hSpos.inter hD).inter (hpos.inter hXS))
  convert hm using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff]
  unfold IsPSPCentralPoint SemidefiniteProgram.primalInterior SemidefiniteProgram.dualInterior
  simp only [mem_ofPred_eq, X, y, S]
  constructor
  · rintro ⟨hx, ⟨hS', hD⟩, hμ, hXS⟩
    refine ⟨hx, ⟨hS', fun i j ↦ ?_⟩, hμ, fun i j ↦ ?_⟩
    · simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix n n ℝ ↦ M i j) hD
    · simpa only [Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix n n ℝ ↦ M i j) hXS
  · rintro ⟨hx, ⟨hS', hD⟩, hμ, hXS⟩
    refine ⟨hx, ⟨hS', Matrix.ext fun i j ↦ ?_⟩, hμ, Matrix.ext fun i j ↦ ?_⟩
    · simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hD i j
    · simpa only [Matrix.smul_apply, smul_eq_mul] using hXS i j

/-- **Corollary 2.20(iii)** of [ye1997interior]. Along the semidefinite central path,
the primal matrix and dual slack converge to optimal matrices of maximal rank.
For independent constraint matrices the dual multiplier converges as well. -/
theorem corollary_2_20_iii [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) {p : ℝ → Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (hp : ∀ μ > 0, IsPSPCentralPoint P μ (p μ).1 (p μ).2) :
    ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
      a.1 ∈ P.primalOptimal ∧ a.2 ∈ P.dualOptimal ∧
      (∀ Y ∈ P.primalOptimal, Y.rank ≤ a.1.rank) ∧
      ∀ zs ∈ P.dualOptimal, zs.2.rank ≤ a.2.2.rank := by
  have hc₁ := hp 1 zero_lt_one
  have hprimal : P.primalInterior.Nonempty := ⟨(p 1).1, hc₁.1⟩
  have hdual : P.dualInterior.Nonempty := ⟨(p 1).2, hc₁.2.1⟩
  have hgraph : IsSemianalytic ((Ioi (0 : ℝ)).graphOn p) := by
    convert pspCentral_isSemianalytic P using 1
    ext q
    rw [mem_graphOn]
    change (0 < q.1 ∧ p q.1 = q.2) ↔ IsPSPCentralPoint P q.1 q.2.1 q.2.2
    constructor
    · rintro ⟨hμ, he⟩
      rw [← he]
      exact hp q.1 hμ
    · intro hq
      have hμ := hq.2.2.1
      exact ⟨hμ, (corollary_2_20_existsUnique hA hprimal hdual hμ).unique (hp _ hμ) hq⟩
  obtain ⟨a, ha, hopt⟩ := pspCentralPath_exists_optimal_rank_cluster hA hp
  exact ⟨a, tendsto_of_semianalytic_graph_and_cluster hgraph ha, hopt⟩

end Ye
