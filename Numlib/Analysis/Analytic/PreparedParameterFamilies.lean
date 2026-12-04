/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedSignFamilies
import Numlib.Analysis.Analytic.ScalarParameterFactor
import Mathlib.Topology.Instances.Sign

/-!
# A common analytic preparation that keeps the scalar parameter fixed
-/

open Filter Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))

/-- Finitely many analytic germs admit simultaneous preparation in one
fiber coordinate, preserving the scalar parameter. A power of that
parameter accounts for germs that vanish on its central fiber. -/
theorem exists_prepared_sign_family_preserving_scalar {ι : Type*} [Finite ι]
    (f : ι → E × ℝ → ℝ) (x : E) (t₀ : ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) (x, t₀)) :
    ∃ (e : (H × ℝ) ≃L[ℝ] E) (d k : ι → ℕ)
      (a : ι → ℕ → H × ℝ → ℝ) (σ : ι → SignType),
      (∀ i j, AnalyticAt ℝ (a i j) (0, 0)) ∧
      ∀ᶠ z : (H × ℝ) × ℝ in 𝓝 0, ∀ i,
        sign (f i (x + e (z.1.1, z.2), t₀ + z.1.2)) =
          (sign z.1.2) ^ k i * σ i *
            sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2) := by
  classical
  let _ := Fintype.ofFinite ι
  let F (i : ι) (z : E × ℝ) := f i ((x, t₀) + z)
  have hF (i : ι) : AnalyticAt ℝ (F i) 0 :=
    (hf i).fun_comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  let J := Finset.univ.filter fun i => ¬ F i =ᶠ[𝓝 0] 0
  have hJ (i : ι) : i ∈ J ↔ ¬ F i =ᶠ[𝓝 0] 0 := by simp [J]
  have hfact (i : ι) : ∃ (k : ℕ) (g : E × ℝ → ℝ),
      AnalyticAt ℝ g 0 ∧ (i ∈ J → ¬ (fun x => g (x, 0)) =ᶠ[𝓝 0] 0) ∧
      (i ∉ J → g = 0) ∧ ∀ᶠ z in 𝓝 0, F i z = z.2 ^ k * g z := by
    by_cases hi : i ∈ J
    · obtain ⟨k, g, hg, hg₀, hp⟩ := (hF i).exists_scalar_parameter_factor ((hJ i).mp hi)
      exact ⟨k, g, hg, fun _ => hg₀, fun h => (h hi).elim, hp⟩
    · have h : F i =ᶠ[𝓝 0] 0 := Classical.byContradiction fun hn => hi ((hJ i).mpr hn)
      exact ⟨0, 0, analyticAt_const, fun h => (hi h).elim, fun _ => rfl,
        h.mono fun _ hz => by simpa using hz⟩
  choose k g hg hn hgzero hfactor using hfact
  have hhorizontal (i : ι) : AnalyticAt ℝ (fun y : E => g i (y, 0)) 0 :=
    (hg i).fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨e, he⟩ := AnalyticAt.exists_regular_vertical_chart
    (fun i (_ : i ∈ J) => hhorizontal i) hn
  let L (z : (H × ℝ) × ℝ) : E × ℝ := (e (z.1.1, z.2), z.1.2)
  have hLa : AnalyticAt ℝ L 0 := by
    change AnalyticAt ℝ (fun z : (H × ℝ) × ℝ => (e (z.1.1, z.2), z.1.2)) 0
    exact ((e.toContinuousLinearMap.analyticAt _).fun_comp
      ((analyticAt_fst.fun_comp analyticAt_fst).prod analyticAt_snd)).prod
        (analyticAt_snd.fun_comp analyticAt_fst)
  have hL₀ : L 0 = 0 := by change (e 0, 0) = 0; rw [map_zero]; rfl
  have hLt : Tendsto L (𝓝 0) (𝓝 0) := hL₀ ▸ hLa.continuousAt.tendsto
  have hp (i : ι) : ∃ (d : ℕ) (a : ℕ → H × ℝ → ℝ) (σ : SignType),
      (∀ j, AnalyticAt ℝ (a j) (0, 0)) ∧
      ∀ᶠ z : (H × ℝ) × ℝ in 𝓝 0, sign (g i (L z)) =
        σ * sign ((monicWithLowerCoefficients d (a · z.1)).eval z.2) := by
    by_cases hi : i ∈ J
    · have hgi : AnalyticAt ℝ (g i ∘ L) 0 := (hg i).comp_of_eq hLa hL₀
      have hfin : analyticOrderAt (fun t : ℝ => (g i ∘ L) (0, t)) 0 ≠ ⊤ := by
        simpa only [Function.comp_apply, L, Prod.fst_zero, Prod.snd_zero, zero_add] using he i hi
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
      obtain ⟨u, a, hu, hu₀, ha, _, hprep⟩ := hgi.exists_weierstrass_preparation_vertical hm.symm
      have hs : ∀ᶠ z in 𝓝 (0 : (H × ℝ) × ℝ), sign (u z) = sign (u 0) := by
        have h := (continuousAt_sign_of_ne_zero hu₀).tendsto.comp hu.continuousAt.tendsto
        rwa [nhds_discrete SignType, tendsto_pure] at h
      refine ⟨m, a, sign (u 0), ha, ?_⟩
      filter_upwards [hprep, hs] with z hz hsz
      rw [show g i (L z) = (g i ∘ L) z from rfl, hz,
        ← eval_monicWithLowerCoefficients, sign_mul, hsz]
    · exact ⟨0, fun _ _ => 0, 0, fun _ => analyticAt_const,
        Eventually.of_forall fun _ => by simp [hgzero i hi]⟩
  choose d a σ ha hs using hp
  refine ⟨e, d, k, a, σ, ha, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hLt.eventually (hfactor i)),
    eventually_all.mpr hs] with z hz hsz i
  change sign (F i (L z)) = _
  rw [hz i, sign_mul, sign_pow, hsz i, mul_assoc]

end RealAnalyticGeometry
