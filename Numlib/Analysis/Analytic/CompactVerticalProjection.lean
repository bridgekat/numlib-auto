/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.NativeVerticalPreparation
import Numlib.Analysis.Analytic.SemianalyticLevelGerm
import Numlib.Analysis.Analytic.UnivariateProjection
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Projection of compact scalar witnesses with finite vertical order
-/

open Filter Metric Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local analytic sign description whose defining functions have finite
order in the vertical variable at the given center, with zero germs also
allowed. The acceptance predicate can combine the signs arbitrarily. -/
def HasVerticalAnalyticSignGermAt (S : Set (E × ℝ)) (z : E × ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → E × ℝ → ℝ) (P : (Fin n → SignType) → Prop),
    (∀ i, AnalyticAt ℝ (f i) z) ∧
    (∀ i, f i =ᶠ[𝓝 z] 0 ∨ ∃ d : ℕ, analyticOrderAt (fun t : ℝ => f i (z.1, z.2 + t)) 0 = d) ∧
    ∀ᶠ w in 𝓝 z, w ∈ S ↔ P (fun i => sign (f i w))

variable [FiniteDimensional ℝ E]

private theorem exists_eventual_signed_monic_model {z : E × ℝ} {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f z)
    (hord : f =ᶠ[𝓝 z] 0 ∨ ∃ d : ℕ, analyticOrderAt (fun t : ℝ => f (z.1, z.2 + t)) 0 = d) :
    ∃ (s : SignType) (d : ℕ) (a : ℕ → E → ℝ), (∀ j, AnalyticAt ℝ (a j) z.1) ∧
      ∀ᶠ w in 𝓝 z, sign (f w) = s *
        sign ((w.2 - z.2) ^ d + ∑ j ∈ Finset.range d, a j w.1 * (w.2 - z.2) ^ j) := by
  rcases hord with hzero | ⟨d, hd⟩
  · exact ⟨0, 0, fun _ _ => 0, fun _ => analyticAt_const,
      hzero.mono fun w hw => by simp [show f w = 0 from hw]⟩
  let g := fun w : E × ℝ => f (z + w)
  have hg : AnalyticAt ℝ g (0, 0) :=
    hf.fun_comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hgd : analyticOrderAt (fun t : ℝ => g (0, t)) 0 = d := by
    have h (t : ℝ) : z + (0, t) = (z.1, z.2 + t) := Prod.ext (add_zero _) rfl
    simpa only [g, h] using hd
  obtain ⟨u, a, hu, hu₀, ha, _, he⟩ := hg.exists_weierstrass_preparation_vertical hgd
  have hconst : ∀ᶠ w in 𝓝 ((0, 0) : E × ℝ), sign (u w) = sign (u (0, 0)) := by
    have h := (continuousAt_sign_of_ne_zero hu₀).tendsto.comp hu.continuousAt.tendsto
    rwa [nhds_discrete SignType, tendsto_pure] at h
  have hshift : Tendsto (fun w : E × ℝ => w - z) (𝓝 z) (𝓝 ((0, 0) : E × ℝ)) := by
    have h := (continuousAt_id.sub continuousAt_const :
      ContinuousAt (fun w : E × ℝ => w - z) z).tendsto
    change Tendsto (fun w : E × ℝ => w - z) (𝓝 z) (𝓝 (z - z)) at h
    simpa only [sub_self, show (0 : E × ℝ) = (0, 0) from Prod.ext rfl rfl] using h
  refine ⟨sign (u (0, 0)), d, fun j x => a j (x - z.1), ?_, ?_⟩
  · intro j
    exact (ha j).fun_comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)
  · filter_upwards [hshift.eventually he, hshift.eventually hconst] with w hw hwu
    have htw : z + (w - z) = w := by abel
    change f (z + (w - z)) = u (w - z) * _ at hw
    simpa only [htw, Prod.snd_sub, Prod.fst_sub, sign_mul, hwu] using congrArg sign hw

/-- Around a point with a vertically regular analytic sign description,
one can choose a product neighborhood whose restricted first projection
is semianalytic. -/
theorem HasVerticalAnalyticSignGermAt.exists_projection_chart
    {S : Set (E × ℝ)} {z : E × ℝ} (hz : HasVerticalAnalyticSignGermAt S z) :
    ∃ (T : Set E) (r : ℝ), T ∈ 𝓝 z.1 ∧ IsClosed T ∧ IsSemianalytic T ∧ 0 < r ∧
      IsSemianalytic (Prod.fst '' (S ∩ (T ×ˢ Ioo (z.2 - r) (z.2 + r)))) := by
  classical
  obtain ⟨n, f, P, hf, horder, hP⟩ := hz
  choose σ d a ha he using fun i => exists_eventual_signed_monic_model (hf i) (horder i)
  have hs : ∀ᶠ w in 𝓝 z, w ∈ S ↔
      P (fun i => σ i * sign ((w.2 - z.2) ^ d i +
        ∑ j ∈ Finset.range (d i), a i j w.1 * (w.2 - z.2) ^ j)) := by
    filter_upwards [hP, eventually_all.mpr he] with w hw hsign
    rwa [show (fun i => sign (f i w)) = _ from funext hsign] at hw
  have hn : ∀ᶠ x in 𝓝 z.1, ∀ i (j : Fin (d i)), AnalyticAt ℝ (a i j) x := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (show {w | _} ∈ 𝓝 (z.1, z.2) from hs)
  obtain ⟨T, hT, hTU, hTc, hTs⟩ := exists_closed_semianalytic_nhds_subset (inter_mem hU hn)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let I := Ioo (z.2 - r) (z.2 + r)
  have hIV : I ⊆ V := by
    simpa only [I, Real.ball_eq_Ioo] using hrV
  let q (i : Fin n) : Polynomial (analyticOnNhdSubring T) :=
    Polynomial.X ^ d i + ∑ j : Fin (d i),
      Polynomial.C ⟨a i j, fun x hx => (hTU hx).2 i j⟩ * Polynomial.X ^ j.val
  have hq (i : Fin n) (x : E) (t : ℝ) :
      (q i).eval₂ (evalAnalyticOnNhdSubring T x) t =
        t ^ d i + ∑ j ∈ Finset.range (d i), a i j x * t ^ j := by
    simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change t ^ d i + (∑ j : Fin (d i), a i j x * t ^ j.val) = _
    exact congrArg (fun s : ℝ => t ^ d i + s)
      (Fin.sum_univ_eq_sum_range (fun j : ℕ => a i j x * t ^ j) (d i))
  let lower : analyticOnNhdSubring T := ⟨fun _ => -r, analyticOnNhd_const⟩
  let upper : analyticOnNhdSubring T := ⟨fun _ => r, analyticOnNhd_const⟩
  let P' (s : Fin n → SignType) := P (fun i => σ i * s i)
  have hp := isSemianalytic_bounded_polynomial_projection hTc hTs lower upper q P'
  refine ⟨T, r, hT, hTc, hTs, hr, ?_⟩
  convert hp using 1
  ext x
  change (∃ w ∈ S ∩ T ×ˢ I, w.1 = x) ↔
    x ∈ T ∧ ∃ t ∈ Ioo (-r) r, P' (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) t))
  simp only [P', hq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hS, hx, hy⟩, rfl⟩
    have hpred := (hUV ⟨(hTU hx).1, hIV hy⟩).mp hS
    exact ⟨hx, y - z.2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hpred⟩
  · rintro ⟨hx, t, ht, hP'⟩
    have hy : z.2 + t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpred := (hUV (show (x, z.2 + t) ∈ U ×ˢ V from ⟨(hTU hx).1, hIV hy⟩)).mpr
    refine ⟨(x, z.2 + t), ⟨hpred ?_, hx, hy⟩, rfl⟩
    change P (fun i => σ i * sign ((z.2 + t - z.2) ^ d i +
      ∑ j ∈ Finset.range (d i), a i j x * (z.2 + t - z.2) ^ j))
    simpa only [add_sub_cancel_left] using hP'

/-- The first image of a witness with compact closure is semianalytic
if the witness has a vertically regular analytic sign description at
each point of its closure. -/
theorem isSemianalytic_fst_image_of_vertical_analytic_sign_germs {S : Set (E × ℝ)}
    (hS : IsCompact (closure S)) (hg : ∀ z ∈ closure S, HasVerticalAnalyticSignGermAt S z) :
    IsSemianalytic (Prod.fst '' S) := by
  classical
  have hchart (z : E × ℝ) (hz : z ∈ closure S) :
      ∃ W ∈ 𝓝 z, IsSemianalytic (Prod.fst '' (S ∩ W)) := by
    obtain ⟨T, r, hT, _, _, hr, hSemi⟩ := (hg z hz).exists_projection_chart
    let I := Ioo (z.2 - r) (z.2 + r)
    have hI : I ∈ 𝓝 z.2 := Ioo_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)
    exact ⟨T ×ˢ I, mem_nhds_prod_iff.mpr ⟨T, hT, I, hI, subset_rfl⟩, hSemi⟩
  choose W hW hSemi using hchart
  obtain ⟨F, hF⟩ := hS.elim_nhds_subcover' W hW
  have he : Prod.fst '' S = ⋃ z ∈ F, Prod.fst '' (S ∩ W z z.property) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (hF (subset_closure hw))
      exact mem_iUnion₂.mpr ⟨z, hz, w, ⟨hw, hwz⟩, rfl⟩
    · intro hx
      obtain ⟨z, _, w, ⟨hw, _⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨w, hw, rfl⟩
  rw [he]
  exact IsSemianalytic.biUnion_finset (fun z _ => hSemi z z.property)

/-- A bounded scalar witness with a vertically regular analytic sign
description along its closure has a subanalytic projected complement. -/
theorem isSubanalytic_compl_fst_image_of_vertical_analytic_sign_germs {S : Set (E × ℝ)}
    (hS : IsCompact (closure S)) (hg : ∀ z ∈ closure S, HasVerticalAnalyticSignGermAt S z) :
    IsSubanalytic ((Prod.fst '' S)ᶜ) :=
  (isSemianalytic_fst_image_of_vertical_analytic_sign_germs hS hg).compl.isSubanalytic

end RealAnalyticGeometry
