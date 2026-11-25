/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinError
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1MeshDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity

/-!
# The fixed-Reynolds Q₂–P₋₁ error on enclosed rectangles

At a fixed nonsingular Reynolds parameter, the conforming Q₂–P₋₁ discrete
branch has quadratic approximation order. The discrete pressure is returned
from the assembled broken affine space in the physical mean-zero gauge.
The rate uses the physical $H^3$ velocity and $H^2$ pressure seminorms.
-/

open EuclideanSpace Filter MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal ContDiff Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
  (R : ∀ n, PoissonRectangleSideRefinement (M n))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Xh(" n ")" => stokesRectangleQ2ZeroBoundarySpace (M n)
local notation "Qh(" n ")" => stokesRectPhysicalPMinusOneMeanZero (M n)
local notation "Pair" => StokesDiscretePair Ω
local notation "uIncl(" n ")" => stokesRectangleQ2ZeroBoundarySpace_le (M n)
local notation "pIncl(" n ")" => (inf_le_right : Qh(n) ≤ Q)

set_option maxHeartbeats 4500000 in
-- Elaborate the gauged subtype distance and the physical volume errors.
/-- The physical mean-zero broken affine spaces approximate all mean-zero
pressures as the longest edge tends to zero. -/
theorem tendsto_stokesRectPhysicalPMinusOneMeanZero_infDist
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0)) (q : Q) :
    Tendsto (fun n => Metric.infDist q (range (Submodule.inclusion pIncl(n)))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hΩ : Bornology.IsBounded (Ω : Set V) := (M 0).triangulation.isBounded
  have hdense := Lp.dense_contDiff_tsupport_subset (F := ℝ) (μ := volume) (p := 2)
    Ω.isOpen ENNReal.ofNat_ne_top
  obtain ⟨y, hy, f, hyae, _, hfs, _⟩ := Metric.dense_iff.mp hdense (q : P) _ (half_pos hε)
  have hfs' : ContDiff ℝ 2 f := hfs.of_le (by simp)
  have hs : MemSobolev f 2 2 Ω volume := hfs'.memSobolev_of_isBounded hΩ 2
  obtain ⟨p, hp⟩ := (hs.memSobolevMultiIndex (b := basis)).exists_sobolevMultiIndex
  have h₀ : weakDeriv p 0 = y := Lp.ext (hp.trans hyae.symm)
  have hnear : ‖(q : P) - weakDeriv p 0‖ < ε / 2 := by
    rw [h₀, norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.mp hy
  obtain ⟨C, hC₀, hC⟩ := exists_stokesRectPhysicalPMinusOne_secondOrder_error_le
  let D := Real.sqrt (poissonHessianSq p)
  have hr : Tendsto (fun n => C * (M n).meshSize ^ 2 * D) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      ((hmesh.pow 2).const_mul C).mul_const D
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hC (M n) p
  obtain ⟨z, hz⟩ := exists_stokesRectPhysicalPMinusOneMeanZero_bestApproximation (M n) q
  have hI := Metric.infDist_le_dist_of_mem (x := q)
    (Set.mem_range_self (f := Submodule.inclusion pIncl(n)) z)
  rw [dist_eq_norm] at hI
  have hB : ‖weakDeriv p 0 - (v : P)‖ < ε / 2 := by
    have hN' := hN n hn
    have hnn : 0 ≤ C * (M n).meshSize ^ 2 * D :=
      mul_nonneg (mul_nonneg hC₀ (sq_nonneg _)) (Real.sqrt_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN'
    exact hv.trans_lt hN'
  have htri := norm_sub_le_norm_sub_add_norm_sub (q : P) (weakDeriv p 0) (v : P)
  have herror := hI.trans ((hz v).trans htri)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith only [herror, hnear, hB]

set_option synthInstance.maxHeartbeats 240000 in
-- The discrete family has dependent finite-dimensional velocity and pressure carriers.
set_option maxHeartbeats 11000000 in
-- The physical pressure normalization and the conforming pair use dependent Sobolev subtypes.
/-- **Theorem 8.5** of [elman2014finite] for the enclosed Q₂–P₋₁ pair at a
fixed nonsingular Reynolds parameter, with the approximation hypotheses
of the projected branch theorem. The error uses the physical pressure. -/
theorem theorem_8_5_fixed_reynolds_rectangular_q2_pminusone_of_density
    (E : NavierStokesL4Embedding Ω) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
    (hu : H3to1 (WithLp.toLp 2 u) ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr univ) 0 ν ℓ
      (H3to1 (WithLp.toLp 2 u)) (weakDeriv p 0))
    (hE : IsCompactOperator E.toL4)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (H3to1 (WithLp.toLp 2 u))).IsInvertible)
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    (hdu : ∀ x : X, Tendsto (fun n => Metric.infDist x (range (Submodule.inclusion uIncl(n))))
      atTop (𝓝 0))
    (hdp : ∀ q : Q, Tendsto (fun n => Metric.infDist q (range (Submodule.inclusion pIncl(n))))
      atTop (𝓝 0))
    {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hcoer : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hinf : ∀ n, ∀ q : Qh(n), β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (Xh(n)).subtypeL‖)
    (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (f : Fin 2 → V → ℝ)
    (hfu : ∀ a, fn (u a) =ᵐ[μ[Ω]] f a) (hfc : ∀ a, ContinuousOn (f a) (closure (Ω : Set V)))
    (hfz : ∀ a, EqOn (f a) 0 (frontier (Ω : Set V))) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ z : Pair (Xh(n)) (Qh(n)),
      IsDiscreteNavierStokes Ω E ℓ ν 0 z.fst (ν • z.snd) ∧
      stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (z.fst : U)) +
        ‖weakDeriv p 0 - ν • (z.snd : P)‖ ≤ C * (M n).meshSize ^ 2 *
          (Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) + Real.sqrt (poissonHessianSq p)) ∧
      ∃ ψ : ℝ → Pair (Xh(n)) (Qh(n)), ψ ν⁻¹ = z ∧ ContDiffAt ℝ 1 ψ ν⁻¹ ∧
        ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) ν⁻¹ ∧
        (∀ᶠ s in 𝓝 ν⁻¹,
          IsDiscreteNavierStokes Ω E ℓ s⁻¹ 0 (ψ s).fst (s⁻¹ • (ψ s).snd)) ∧
        ∀ᶠ q : ℝ × Pair (Xh(n)) (Qh(n)) in 𝓝 (ν⁻¹, z),
          IsDiscreteNavierStokes Ω E ℓ q.1⁻¹ 0 q.2.fst (q.1⁻¹ • q.2.snd) ↔
            ψ q.1 = q.2 := by
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  have hclosedQ : IsClosed (Q : Set P) := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker
  let : CompleteSpace Q := hclosedQ.completeSpace_coe
  let : ∀ n, FiniteDimensional ℝ (Qh(n)) := fun n =>
    finiteDimensional_stokesRectPhysicalPMinusOneMeanZero (M n)
  let u₁ := H3to1 (WithLp.toLp 2 u)
  let p₀ : Q := ⟨weakDeriv p 0, hp⟩
  let x : Pair X Q := WithLp.toLp 1 (⟨u₁, hu⟩, ν⁻¹ • p₀)
  have hxs : ν • x.snd = p₀ := by
    change ν • (ν⁻¹ • p₀) = p₀
    rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hxp : ν • (x.snd : P) = weakDeriv p 0 := congrArg Subtype.val hxs
  have he : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr univ) 0 ν ℓ
      (0 + (x.fst : U)) (ν • (x.snd : P)) := by
    rw [zero_add, hxp]
    exact hexact
  have hn : (scaledNavierStokesMixedJacobian Ω E X Q ν (0 + (x.fst : U))).IsInvertible := by
    rw [zero_add]
    exact hNewton
  obtain ⟨K, hK, hsolve⟩ := theorem_8_2_fixed_reynolds Ω E
    (stokesZeroBoundaryVelocity_le_ker_trace Ω tr univ) ℓ hν 0 x he hE hn
    (fun n => Xh(n)) (fun n => Qh(n)) (fun n => uIncl(n)) (fun n => pIncl(n))
    hdu hdp hα hβ hcoer hinf
  obtain ⟨A, hA, hvel⟩ := exists_stokesRectangleQ2Velocity_secondOrder_infDist_le
  obtain ⟨B, hB, hpress⟩ := exists_stokesRectPhysicalPMinusOneMeanZero_secondOrder_error_le
  let c := max (A * ρ / Real.sqrt α) B + 1
  have hc : 0 < c := by
    dsimp only [c]
    have hm := hB.trans (le_max_right (A * ρ / Real.sqrt α) B)
    linarith
  refine ⟨K * c, mul_pos hK hc, ?_⟩
  filter_upwards [hsolve] with n hn
  obtain ⟨z, hz, herror, hbranch⟩ := hn
  rw [hxs] at herror
  have hv := hvel (M n) (R n) (hcover n) hα hcoer u hu f hfu hfc hfz ρ hρ (ha n)
  obtain ⟨q, hq⟩ := hpress (M n) p hp
  have hpd := Metric.infDist_le_dist_of_mem (x := p₀)
    (Set.mem_range_self (f := Submodule.inclusion pIncl(n)) q)
  rw [dist_eq_norm] at hpd
  have hP := hpd.trans hq
  have h1 : A * ρ / Real.sqrt α ≤ c := (le_max_left _ _).trans
    (le_add_of_nonneg_right zero_le_one)
  have h2 : B ≤ c := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨z, hz, ?_, hbranch⟩
  have herr := herror.trans (mul_le_mul_of_nonneg_left (add_le_add hv hP) hK.le)
  change ‖u₁ - (z.fst : U)‖ + ‖weakDeriv p 0 - ν • (z.snd : P)‖ ≤ _ at herr
  calc
    _ ≤ ‖u₁ - (z.fst : U)‖ + ‖weakDeriv p 0 - ν • (z.snd : P)‖ :=
      add_le_add (stokesVelocityGradientNorm_le _) le_rfl
    _ ≤ K * ((A * ρ / Real.sqrt α) * (M n).meshSize ^ 2 *
          Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) +
        B * (M n).meshSize ^ 2 * Real.sqrt (poissonHessianSq p)) := herr
    _ ≤ K * (c * (M n).meshSize ^ 2 *
        (Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) + Real.sqrt (poissonHessianSq p))) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
          (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          (Real.sqrt_nonneg _))
    _ = _ := by ring


set_option synthInstance.maxHeartbeats 240000 in
-- The discrete family has dependent finite-dimensional velocity and pressure carriers.
set_option maxHeartbeats 11000000 in
-- The first fitted mesh supplies the trace and the higher-order representatives.
/-- **Theorem 8.5** of [elman2014finite], fixed-Reynolds enclosed Q₂–P₋₁
branch. On a refining family with uniform aspect and pressure inf–sup
bounds, the physical gradient and mean-zero pressure error is at most
a constant times the square of the longest edge times the $H^3$ velocity
and $H^2$ pressure seminorms. The nearby discrete branch is locally unique. -/
theorem theorem_8_5_fixed_reynolds_rectangular_q2_pminusone
    (E : NavierStokesL4Embedding Ω) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
    (hu : H3to1 (WithLp.toLp 2 u) ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr univ) 0 ν ℓ
      (H3to1 (WithLp.toLp 2 u)) (weakDeriv p 0))
    (hE : IsCompactOperator E.toL4)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (H3to1 (WithLp.toLp 2 u))).IsInvertible)
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    (hI : (M 0).triangulation.InteriorEdgesSubset) (hno : PoissonRectangleNoPinchedVertices (M 0))
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hinf : ∀ n, ∀ q : Qh(n), β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (Xh(n)).subtypeL‖)
    (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ z : Pair (Xh(n)) (Qh(n)),
      IsDiscreteNavierStokes Ω E ℓ ν 0 z.fst (ν • z.snd) ∧
      stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (z.fst : U)) +
        ‖weakDeriv p 0 - ν • (z.snd : P)‖ ≤ C * (M n).meshSize ^ 2 *
          (Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) + Real.sqrt (poissonHessianSq p)) ∧
      ∃ ψ : ℝ → Pair (Xh(n)) (Qh(n)), ψ ν⁻¹ = z ∧ ContDiffAt ℝ 1 ψ ν⁻¹ ∧
        ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) ν⁻¹ ∧
        (∀ᶠ s in 𝓝 ν⁻¹,
          IsDiscreteNavierStokes Ω E ℓ s⁻¹ 0 (ψ s).fst (s⁻¹ • (ψ s).snd)) ∧
        ∀ᶠ q : ℝ × Pair (Xh(n)) (Qh(n)) in 𝓝 (ν⁻¹, z),
          IsDiscreteNavierStokes Ω E ℓ q.1⁻¹ 0 q.2.fst (q.1⁻¹ • q.2.snd) ↔
            ψ q.1 = q.2 := by
  have hΩ : Bornology.IsBounded (Ω : Set V) := (M 0).triangulation.isBounded
  obtain ⟨r, hr, hball⟩ := hΩ.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hc⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  have hcoer (v : X) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v := hc v v.property
  have hdu := tendsto_stokesRectangleQ2ZeroBoundary_infDist M R hΩ hcover hα hρ hcoer ha hmesh
  have hdp := tendsto_stokesRectPhysicalPMinusOneMeanZero_infDist M hmesh
  let u₂ (a : Fin 2) : H[2,Ω] := toLowerOrderL ℝ basis 2 Ω volume (by decide : 2 ≤ 3) (u a)
  choose f hf hfc using fun a =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch (M 0) (R 0) hI hno (u₂ a)
  let u₁ := H3to1 (WithLp.toLp 2 u)
  have hfz (a : Fin 2) : EqOn (f a) 0 (frontier (Ω : Set V)) := by
    have h0 : u₁ a ∈ SobolevEuclideanZero 2 1 2 Ω := hu a
    have ht : poissonBoundaryTrace ((M 0).triangulation.traceFamily hI)
        ((M 0).essentialSides (poissonRectangleDirichletSides (M 0) (R 0))) (u₁ a) = 0 := by
      let tr₀ := (M 0).triangulation.traceFamily hI
      change Lp.monoMeasureL Measure.restrict_le_self (tr₀.traceL 2 ENNReal.ofNat_ne_top (u₁ a)) = 0
      rw [tr₀.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top h0, map_zero]
    exact poissonRectangle_eq_zero_on_frontier_of_trace (M 0) (R 0) hI (hcover 0)
      (u₁ a) (f a) (hf a) (hfc a) ht
  exact theorem_8_5_fixed_reynolds_rectangular_q2_pminusone_of_density M R E tr ℓ hν u p hu hp
    hexact hE hNewton hcover hdu hdp hα hβ hρ hcoer hinf ha f hf hfc hfz

end
end ElmanSilvesterWathen.Chapter08
