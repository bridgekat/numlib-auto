/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.UnivariateProjection
import Numlib.Analysis.Analytic.ScalarFiberArcLift

/-!
# Curve selection for prepared polynomial sign germs
-/

open Bornology Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a semianalytic germ is described by prepared signs and has a marked
distinguished equation, curve selection in the horizontal space lifts
to the germ. Univariate sign elimination gives the semianalytic horizontal projection. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_prepared_signs
    {S : Set (E × ℝ)} (hS : IsSemianalytic S)
    (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {ι : Type*} [Finite ι] (d : ι → ℕ) (a : ι → ℕ → E → ℝ)
    (ha : ∀ i j, j < d i → AnalyticAt ℝ (a i j) 0)
    (P : (ι → SignType) → Prop) (i₀ : ι) (hd₀ : 0 < d i₀)
    (ha₀ : ∀ j < d i₀, a i₀ j 0 = 0) (hP₀ : ∀ s, P s → s i₀ = 0)
    (hRep : ∀ᶠ z in 𝓝 ((0, 0) : E × ℝ), z ∈ S ↔
      P (fun i => sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)))
    (hbase : ∀ {A : Set E}, IsSemianalytic A → 0 ∈ closure A → 0 ∉ A →
      HasAnalyticArcWithinAt A 0) : HasAnalyticArcWithinAt S (0, 0) := by
  classical
  have hcoeff : ∀ᶠ x in 𝓝 (0 : E), ∀ i, ∀ j ∈ Finset.range (d i), AnalyticAt ℝ (a i j) x :=
    eventually_all.mpr fun i => (eventually_all_finset (Finset.range (d i))).mpr
      fun j hj => (ha i j (Finset.mem_range.mp hj)).eventually_analyticAt
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp hRep
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp hcoeff
  let r := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hr₁' : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr₂' : r < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
  let C := closedBall (0 : E) r
  let U := C ×ˢ Ioo (-r) r
  let B := S ∩ U
  have hCs : IsSemianalytic C := isSemianalytic_closedBall _ _
  have hI : IsSemianalytic (Ioo (-r) r) :=
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_lt analyticOnNhd_id analyticOnNhd_const)
  have hB : IsSemianalytic B := hS.inter (hCs.prod hI)
  have hBb : IsBounded B := (isBounded_closedBall.prod (isBounded_Ioo (a := -r) (b := r))).subset
    (show B ⊆ U from inter_subset_right)
  have hU : U ∈ 𝓝 ((0, 0) : E × ℝ) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (closedBall_mem_nhds _ hr)
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)
  have hBcl : (0, 0) ∈ closure B := by
    change (0, 0) ∈ closure (S ∩ U)
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hU)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hUsub : U ⊆ ball ((0, 0) : E × ℝ) r₁ := by
    intro z hz
    rcases z with ⟨x, y⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    have hx : dist x 0 ≤ r := hz.1
    have hy : |y| < r := abs_lt.mpr hz.2
    exact ⟨hx.trans_lt hr₁', (by simpa only [Real.dist_0_eq_abs] using hy.trans hr₁')⟩
  have hqAna (i : ι) (j : ℕ) (hj : j < d i) : AnalyticOnNhd ℝ (a i j) C :=
    fun x hx => hB₂ (closedBall_subset_ball hr₂' hx) i j (Finset.mem_range.mpr hj)
  let R := analyticOnNhdSubring C
  let Q (i : ι) : Polynomial R := monicWithLowerCoefficients (d i)
    (fun j => if hj : j < d i then ⟨a i j, hqAna i j hj⟩ else 0)
  have hQ (i : ι) (x : E) (y : ℝ) :
      (Q i).eval₂ (evalAnalyticOnNhdSubring C x) y =
        (monicWithLowerCoefficients (d i) (a i · x)).eval y := by
    rw [eval_monicWithLowerCoefficients]
    simp only [Q, monicWithLowerCoefficients, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum,
      eval₂_monomial]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [dite_eq_left (Finset.mem_range.mp hj), evalAnalyticOnNhdSubring, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk]
  let lo : R := ⟨fun _ => -r, analyticOnNhd_const⟩
  let hi : R := ⟨fun _ => r, analyticOnNhd_const⟩
  have hElim := isSemianalytic_bounded_polynomial_projection isClosed_closedBall hCs lo hi Q P
  have hProjEq : Prod.fst '' B =
      C ∩ {x | ∃ y ∈ Ioo (lo.val x) (hi.val x),
        P (fun i => sign ((Q i).eval₂ (evalAnalyticOnNhdSubring C x) y))} := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hSx, hUx⟩, rfl⟩
      refine ⟨hUx.1, y, hUx.2, ?_⟩
      simpa only [hQ] using (hB₁ (hUsub hUx)).mp hSx
    · rintro ⟨hx, y, hy, hSign⟩
      have hUxy : (x, y) ∈ U := ⟨hx, hy⟩
      refine ⟨(x, y), ⟨(hB₁ (hUsub hUxy)).mpr ?_, hUxy⟩, rfl⟩
      simpa only [hQ] using hSign
  have hProj : IsSemianalytic (Prod.fst '' B) := hProjEq.symm ▸ hElim
  have hProjcl : (0 : E) ∈ closure (Prod.fst '' B) :=
    mem_closure_image continuous_fst.continuousAt hBcl
  have hroot (z : E × ℝ) (hz : z ∈ B) :
      z.2 ^ d i₀ + ∑ j ∈ Finset.range (d i₀), a i₀ j z.1 * z.2 ^ j = 0 := by
    have hsign := (hB₁ (hUsub hz.2)).mp hz.1
    have he : sign ((monicWithLowerCoefficients (d i₀) (a i₀ · z.1)).eval z.2) = 0 :=
      hP₀ (fun i => sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)) hsign
    simpa only [eval_monicWithLowerCoefficients] using sign_eq_zero_iff.mp he
  have hProjmiss : (0 : E) ∉ Prod.fst '' B := by
    rintro ⟨⟨x, y⟩, hxy, rfl⟩
    have hy : y ^ d i₀ = 0 := by
      have he := hroot (0, y) hxy
      have hs : ∑ j ∈ Finset.range (d i₀), a i₀ j 0 * y ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ha₀ j (Finset.mem_range.mp hj), zero_mul]
      simpa only [Prod.fst, Prod.snd, hs, add_zero] using he
    exact hmiss (((pow_eq_zero_iff hd₀.ne').mp hy) ▸ hxy.1)
  have hArc := hbase hProj hProjcl hProjmiss
  have hLift := hB.hasAnalyticArcWithinAt_of_prepared_scalar_projection hBb hd₀
    (fun j hj => (ha i₀ j hj).continuousAt) ha₀ hroot hArc
  exact hLift.mapsTo analyticOnNhd_id inter_subset_left

end RealAnalyticGeometry
