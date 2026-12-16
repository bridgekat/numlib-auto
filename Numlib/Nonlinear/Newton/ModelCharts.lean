/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Model
import Numlib.Topology.BilipschitzPerturbation

/-!
# Stability of Newton model charts

Ordinary small perturbations preserve uniform inverse estimates. Translated
perturbations of a single base model preserve open charts after moving the
direction domain and controlling the resulting residual center.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {M B : E → F} {U : Set E} {V : Set F} {r s : ℝ} {L C : ℝ≥0}

/-- A bi-Lipschitz model inverse on prescribed direction and residual sets.
The two sets may have different inner radii. -/
structure ModelInverseOn (M : E → F) (U : Set E) (V : Set F) (r s : ℝ) (L : ℝ≥0) :
    Prop where
  /-- The direction set contains its specified inner ball. -/
  domain_ball : ball 0 r ⊆ U
  /-- The residual set contains its specified inner ball. -/
  image_ball : ball 0 s ⊆ V
  /-- The model is a bijection between the prescribed sets. -/
  bijOn : BijOn M U V
  /-- The forward model is Lipschitz on the direction set. -/
  lipschitz : ∃ C : ℝ≥0, LipschitzOnWith C M U
  /-- The inverse model has the specified Lipschitz modulus. -/
  antilipschitz : AntilipschitzWith L (fun d : U ↦ M d)

/-- From a bi-Lipschitz restriction with direction and residual inner balls, one obtains an open
chart by trimming the residual ball and taking its preimage in a small direction ball. -/
theorem HasModelChart.of_bilipschitzOn (hr : 0 < r)
    (hU : ball 0 r ⊆ U) (hV : ball 0 s ⊆ M '' U) (hM0 : M 0 = 0)
    (hLip : LipschitzOnWith C M U) (hAnti : AntilipschitzWith L (fun x : U ↦ M x)) :
    let t := min s (r / ((L : ℝ) + 1))
    HasModelChart M (min t (min r (t / ((C : ℝ) + 1)))) L := by
  let t := min s (r / ((L : ℝ) + 1))
  let ρ := min t (min r (t / ((C : ℝ) + 1)))
  let V' := ball (0 : F) t
  let U' := ball (0 : E) r ∩ M ⁻¹' V'
  have hUt : U' ⊆ U := inter_subset_left.trans hU
  have hU0 : (0 : E) ∈ U := hU (mem_ball_self hr)
  have hρt : ρ ≤ t := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρC : ρ ≤ t / ((C : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hU' : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hball : ball (0 : E) r ∈ 𝓝 x := isOpen_ball.mem_nhds hx.1
    have hcont := hLip.continuousOn.continuousAt (mem_of_superset hball hU)
    exact inter_mem hball (hcont (isOpen_ball.mem_nhds hx.2))
  have hdir : ball 0 ρ ⊆ U' := by
    intro x hx
    have hxr : x ∈ ball (0 : E) r := ball_subset_ball hρr hx
    have hd : ‖M x‖ ≤ (C : ℝ) * ‖x‖ := by
      simpa only [hM0, dist_zero_right] using hLip.dist_le_mul x (hU hxr) 0 hU0
    have hxt : ‖x‖ < t / ((C : ℝ) + 1) := (mem_ball_zero_iff.mp hx).trans_le hρC
    have hxt' := (lt_div_iff₀ (by positivity : 0 < (C : ℝ) + 1)).mp hxt
    have hlt : (C : ℝ) * ‖x‖ < t := by linarith [norm_nonneg x]
    refine ⟨hxr, ?_⟩
    show M x ∈ ball (0 : F) t
    exact mem_ball_zero_iff.mpr (hd.trans_lt hlt)
  have hsurj : SurjOn M U' V' := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hV (ball_subset_ball (min_le_left _ _) hy)
    have hd : ‖x‖ ≤ (L : ℝ) * ‖y‖ := by
      simpa only [Subtype.dist_eq, hM0, hxy, dist_zero_right] using
        hAnti.le_mul_dist ⟨x, hx⟩ ⟨0, hU0⟩
    have hyt : ‖y‖ < r / ((L : ℝ) + 1) :=
      (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
    have hyt' := (lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp hyt
    exact ⟨x, ⟨mem_ball_zero_iff.mpr (hd.trans_lt (by linarith [norm_nonneg y])),
      by simpa only [mem_preimage, hxy] using hy⟩, hxy⟩
  refine ⟨U', V', hU', isOpen_ball, hdir, ball_subset_ball hρt,
    ⟨fun _ hx ↦ hx.2, ?_, hsurj⟩, ⟨C, hLip.mono hUt⟩, ?_⟩
  · intro x hx y hy h
    exact congrArg Subtype.val
      (hAnti.injective (a₁ := ⟨x, hUt hx⟩) (a₂ := ⟨y, hUt hy⟩) h)
  · exact AntilipschitzWith.of_le_mul_dist fun x y ↦
      hAnti.le_mul_dist ⟨x, hUt x.2⟩ ⟨y, hUt y.2⟩

/-- Restrict the direction set to a smaller set containing an inner ball.
The inverse estimate ensures that a correspondingly smaller residual ball survives. -/
theorem ModelInverseOn.restrict (hM : ModelInverseOn M U V r s L) {W : Set E} {r' : ℝ}
    (hW : W ⊆ U) (hr' : 0 < r') (hball : ball 0 r' ⊆ W) (hM0 : M 0 = 0) :
    ModelInverseOn M W (M '' W) r' (min s (r' / ((L : ℝ) + 1))) L := by
  have h0U : (0 : E) ∈ U := hW (hball (mem_ball_self hr'))
  obtain ⟨C, hC⟩ := hM.lipschitz
  refine ⟨hball, ?_, ⟨mapsTo_image _ _, hM.bijOn.injOn.mono hW, surjOn_image _ _⟩,
    ⟨C, hC.mono hW⟩, AntilipschitzWith.of_le_mul_dist fun d e ↦
      hM.antilipschitz.le_mul_dist ⟨d, hW d.2⟩ ⟨e, hW e.2⟩⟩
  intro y hy
  obtain ⟨d, hd, hdy⟩ := hM.bijOn.surjOn
    (hM.image_ball (ball_subset_ball (min_le_left _ _) hy))
  have hdist : ‖d‖ ≤ (L : ℝ) * ‖y‖ := by
    simpa only [Subtype.dist_eq, hM0, hdy, dist_zero_right] using
      hM.antilipschitz.le_mul_dist ⟨d, hd⟩ ⟨0, h0U⟩
  have hy' := (lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp
    ((mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _))
  exact ⟨d, hball (mem_ball_zero_iff.mpr (hdist.trans_lt (by linarith [norm_nonneg y]))), hdy⟩

variable [CompleteSpace E]

private theorem uniform_local_perturbation (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) :
    ∃ t > 0, ∀ {M B : E → F} {U : Set E} {V : Set F} {C K : ℝ≥0},
      ModelInverseOn M U V r s L → M 0 = 0 → LipschitzOnWith C M U →
      LipschitzOnWith K (fun x ↦ B x - M x) U → L * K < 1 / 2 →
      LipschitzOnWith (C + K) B U ∧ AntilipschitzWith (L + L) (fun x : U ↦ B x) ∧
        ball (B 0) t ⊆ B '' U := by
  let δ := min (r / 2) ((L : ℝ) * s / 2)
  have hL0 : (0 : ℝ) < L := hL
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  refine ⟨δ / (2 * (L : ℝ)), by positivity, ?_⟩
  intro M B U V C K hM hM0 hC hK hsmall
  have hU : closedBall 0 δ ⊆ U :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hM.domain_ball
  have hδs : δ / (L : ℝ) < s := (div_lt_iff₀ hL0).mpr
    ((min_le_right _ _).trans_lt (by nlinarith [mul_pos hL0 hs]))
  have hV : closedBall (M 0) (δ / (L : ℝ)) ⊆ M '' U := by
    rw [hM0]
    exact (closedBall_subset_ball hδs).trans (hM.image_ball.trans hM.bijOn.surjOn)
  have hsmallR : (L : ℝ) * (K : ℝ) < 1 / 2 := by exact_mod_cast hsmall
  have hsmall1 : L * K < 1 := hsmall.trans (by norm_num)
  have hgap : (1 / 2 : ℝ) < 1 - (L : ℝ) * (K : ℝ) := by linarith
  obtain ⟨hB, hAnti, hBimage⟩ :=
    bilipschitz_perturbation hC hL hM.antilipschitz hK hsmall1 hδ hU hV
  have hKbound : (L : ℝ) / (1 - (L : ℝ) * (K : ℝ)) ≤ (L + L : ℝ≥0) := by
    rw [NNReal.coe_add, div_le_iff₀ (by linarith)]
    calc
      (L : ℝ) = ((L : ℝ) + (L : ℝ)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap.le (add_nonneg hL0.le hL0.le)
  refine ⟨hB, AntilipschitzWith.of_le_mul_dist (fun x y ↦ ?_), ?_⟩
  · exact (hAnti.le_mul_dist x y).trans
      (mul_le_mul_of_nonneg_right hKbound dist_nonneg)
  · refine (ball_subset_ball ?_).trans hBimage
    rw [show δ / (2 * (L : ℝ)) = (1 / 2) * δ / (L : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap.le hδ.le) hL0.le

/-- When the base chart has open source and target, the perturbed model maps the same
open direction set onto an open residual set. -/
theorem ModelInverseOn.isOpen_image_of_perturbation (hM : ModelInverseOn M U V r s L)
    (hU : IsOpen U) (hV : IsOpen V) (hL : 0 < L) {K : ℝ≥0}
    (hK : LipschitzOnWith K (fun d ↦ B d - M d) U) (hsmall : L * K < 1) :
    IsOpen (B '' U) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r', hr', hrball⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨s', hs', hsball⟩ := Metric.isOpen_iff.mp hV (M a) (hM.bijOn.mapsTo ha)
  obtain ⟨C, hC⟩ := hM.lipschitz
  let δ := min (r' / 2) ((L : ℝ) * s' / 2)
  have hL0 : (0 : ℝ) < L := hL
  have hδ : 0 < δ := lt_min (half_pos hr') (by positivity)
  have hU' : closedBall a δ ⊆ U :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr'))).trans hrball
  have hδs : δ / (L : ℝ) < s' := (div_lt_iff₀ hL0).mpr
    ((min_le_right _ _).trans_lt (by nlinarith [mul_pos hL0 hs']))
  have hV' : closedBall (M a) (δ / (L : ℝ)) ⊆ M '' U :=
    (closedBall_subset_ball hδs).trans (hsball.trans hM.bijOn.surjOn)
  have he := (bilipschitz_perturbation hC hL hM.antilipschitz hK hsmall hδ hU' hV').2.2
  have hgap : 0 < 1 - (L : ℝ) * (K : ℝ) := sub_pos.mpr hsmall
  exact ⟨_, by positivity, he⟩

variable {G : E → F} {A : E → Set (E → F)} {a : E}

omit [CompleteSpace E] in
private theorem eventually_small_model_perturbation {k : E → ℝ≥0}
    (hk : Tendsto k (𝓝 a) (𝓝 0)) :
    ∀ᶠ x in 𝓝 a, k x ≤ 1 ∧ L * k x < 1 / 2 := by
  have hlim := hk.const_mul L
  filter_upwards [hk.eventually (ge_mem_nhds (show (0 : ℝ≥0) < 1 by norm_num)),
    hlim.eventually (gt_mem_nhds (show L * (0 : ℝ≥0) < 1 / 2 by simp))] with x h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Uniform ordinary perturbations preserve the direction and residual inner balls
and the inverse Lipschitz bound on the original chart sets. -/
theorem eventually_modelInverseOn_of_ordinary_perturbation (hA : ApproximationAt G A a)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) {k : E → ℝ≥0} (hk : Tendsto k (𝓝 a) (𝓝 0))
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set F,
      ModelInverseOn M₀ U V r s L ∧ LipschitzOnWith (k x) (fun d ↦ M d - M₀ d) U) :
    ∃ t > 0, ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ U : Set E, ∃ V : Set F,
      ModelInverseOn M U V r t (L + L) := by
  obtain ⟨t, ht, hlocal⟩ := uniform_local_perturbation (E := E) (F := F) hr hs hL
  have hA0 := hA.eventually_small one_pos
  refine ⟨t, ht, ?_⟩
  filter_upwards [hA0, eventually_small_model_perturbation (L := L) hk, hpert] with x hx hkx hpx
  intro M hM
  obtain ⟨M₀, hM₀, U, V, hbase, hp⟩ := hpx M hM
  obtain ⟨C, hC⟩ := hbase.lipschitz
  have hM₀0 := (hA0.self_of_nhds.2 M₀ hM₀).1
  obtain ⟨hLip, hAnti, hImage⟩ := hlocal hbase hM₀0 hC hp hkx.2
  rw [(hx.2 M hM).1] at hImage
  refine ⟨U, M '' U, ⟨hbase.domain_ball, hImage, ⟨mapsTo_image _ _, ?_, surjOn_image _ _⟩,
    ⟨_, hLip⟩, hAnti⟩⟩
  intro d hd e he hde
  exact congrArg Subtype.val
    (hAnti.injective (a₁ := ⟨d, hd⟩) (a₂ := ⟨e, he⟩) hde)

/-- Ordinary small perturbations of open base charts give uniform open model charts. -/
theorem nonsingularAt_of_open_ordinary_perturbation (hA : ApproximationAt G A a)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) {k : E → ℝ≥0} (hk : Tendsto k (𝓝 a) (𝓝 0))
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set F,
      IsOpen U ∧ IsOpen V ∧ ModelInverseOn M₀ U V r s L ∧
        LipschitzOnWith (k x) (fun d ↦ M d - M₀ d) U) :
    ∃ ρ > 0, NonsingularAt A a ρ (L + L) := by
  obtain ⟨t, ht, hlocal⟩ := uniform_local_perturbation (E := E) (F := F) hr hs hL
  have hA0 := hA.eventually_small one_pos
  refine ⟨min r t, lt_min hr ht, ?_⟩
  filter_upwards [hA0, eventually_small_model_perturbation (L := L) hk, hpert] with x hx hkx hpx
  intro M hM
  obtain ⟨M₀, hM₀, U, V, hU, hV, hbase, hp⟩ := hpx M hM
  obtain ⟨C, hC⟩ := hbase.lipschitz
  have hM₀0 := (hA0.self_of_nhds.2 M₀ hM₀).1
  obtain ⟨hLip, hAnti, hImage⟩ := hlocal hbase hM₀0 hC hp hkx.2
  rw [(hx.2 M hM).1] at hImage
  have hV' : IsOpen (M '' U) :=
    hbase.isOpen_image_of_perturbation hU hV hL hp (hkx.2.trans (by norm_num))
  refine ⟨U, M '' U, hU, hV', (ball_subset_ball (min_le_left _ _)).trans hbase.domain_ball,
    (ball_subset_ball (min_le_right _ _)).trans hImage, ⟨mapsTo_image _ _, ?_, surjOn_image _ _⟩,
    ⟨_, hLip⟩, hAnti⟩
  intro d hd e he hde
  exact congrArg Subtype.val
    (hAnti.injective (a₁ := ⟨d, hd⟩) (a₂ := ⟨e, he⟩) hde)

/-- An open-image theorem for the ambient spaces turns the ordinary uniform inverse
estimates on arbitrary sets into open model charts. -/
theorem nonsingularAt_of_ordinary_perturbation_of_open_image
    (hopen : ∀ (M : E → F) (W : Set E), IsOpen W → ContinuousOn M W →
      InjOn M W → IsOpen (M '' W))
    (hA : ApproximationAt G A a)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) {k : E → ℝ≥0} (hk : Tendsto k (𝓝 a) (𝓝 0))
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set F,
      ModelInverseOn M₀ U V r s L ∧ LipschitzOnWith (k x) (fun d ↦ M d - M₀ d) U) :
    ∃ ρ > 0, NonsingularAt A a ρ (L + L) := by
  obtain ⟨t, ht, hmetric⟩ := eventually_modelInverseOn_of_ordinary_perturbation hA hr hs hL hk hpert
  let s' := min t (r / (((L + L : ℝ≥0) : ℝ) + 1))
  have hs' : 0 < s' := lt_min ht (by positivity)
  refine ⟨min r s', lt_min hr hs', ?_⟩
  filter_upwards [hA.eventually_small one_pos, hmetric] with x hx hmet
  intro M hM
  obtain ⟨U, V, hMchart⟩ := hmet M hM
  have hIntBall : ball 0 r ⊆ interior U := isOpen_ball.subset_interior_iff.mpr hMchart.domain_ball
  have hrest := hMchart.restrict interior_subset hr hIntBall (hx.2 M hM).1
  obtain ⟨C, hC⟩ := hrest.lipschitz
  exact ⟨interior U, M '' interior U, isOpen_interior,
    hopen M (interior U) isOpen_interior hC.continuousOn hrest.bijOn.injOn,
    (ball_subset_ball (min_le_left _ _)).trans hrest.domain_ball,
    (ball_subset_ball (min_le_right _ _)).trans hrest.image_ball, hrest.bijOn,
    ⟨C, hC⟩, hrest.antilipschitz⟩

/-- Small translated perturbations of a fixed base model give uniform open charts.
The sign of the translation is chosen so that the model is evaluated at the direction $a-x$. -/
theorem nonsingularAt_of_translated_perturbation (hA : ApproximationAt G A a)
    (hG : ContinuousAt G a) (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    {M₀ : E → F} (hM₀ : M₀ ∈ A a) (hbase : ModelInverseOn M₀ U V r s L)
    {k : E → ℝ≥0} (hk : Tendsto k (𝓝 a) (𝓝 0))
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x,
      LipschitzOnWith (k x) (fun d ↦ M (a - x + d) - M₀ d) U) :
    ∃ ρ > 0, NonsingularAt A a ρ (L + L) := by
  obtain ⟨t, ht, hlocal⟩ := uniform_local_perturbation (E := E) (F := F) hr hs hL
  obtain ⟨C, hC⟩ := hbase.lipschitz
  have hA0 := hA.eventually_small one_pos
  have hM₀0 := (hA0.self_of_nhds.2 M₀ hM₀).1
  have hdist : ∀ᶠ x in 𝓝 a, ‖x - a‖ < min (r / 2) (t / 4) :=
    (show ∀ᶠ x in 𝓝 a, x ∈ ball a (min (r / 2) (t / 4)) from
      ball_mem_nhds a (lt_min (half_pos hr) (by positivity : (0 : ℝ) < t / 4))).mono fun x hx ↦ by
        simpa only [mem_ball, dist_eq_norm] using hx
  have hGdist : ∀ᶠ x in 𝓝 a, ‖G x - G a‖ < t / 4 := by
    exact hG.tendsto.eventually
      ((show ∀ᶠ y in 𝓝 (G a), y ∈ ball (G a) (t / 4) from
        ball_mem_nhds (G a) (by positivity : (0 : ℝ) < t / 4)).mono fun y hy ↦ by
          simpa only [mem_ball, dist_eq_norm] using hy)
  let u := min (t / 2) ((r / 2) / (((L + L : ℝ≥0) : ℝ) + 1))
  let ρ := min u (min (r / 2) (u / (((C + 1 : ℝ≥0) : ℝ) + 1)))
  have hu : 0 < u := lt_min (half_pos ht) (by positivity)
  have hρ : 0 < ρ := lt_min hu (lt_min (half_pos hr) (by positivity))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hA0, hdist, hGdist, eventually_small_model_perturbation (L := L) hk, hpert]
    with x hx hxd hgd hkx hpx
  intro M hM
  let B (d : E) := M (a - x + d)
  let U' := (fun d : E ↦ d - (a - x)) ⁻¹' U
  have hBshift (d : E) : B (d - (a - x)) = M d := by
    dsimp [B]
    congr 1
    abel
  obtain ⟨hLip, hAnti, hImage⟩ := hlocal (B := B) hbase hM₀0 hC (hpx M hM) hkx.2
  have hB0 : ‖B 0‖ < t / 2 := by
    have happ := (hx.2 M hM).2
    rw [one_mul] at happ
    have ht1 : ‖M (a - x)‖ ≤ ‖G x + M (a - x) - G a‖ + ‖G x - G a‖ := by
      have hh := norm_sub_le (G x + M (a - x) - G a) (G x - G a)
      rwa [show G x + M (a - x) - G a - (G x - G a) = M (a - x) by abel] at hh
    simpa only [B, add_zero] using (ht1.trans (add_le_add_left happ _)).trans_lt
      (show ‖x - a‖ + ‖G x - G a‖ < t / 2 by
        have hxd' := hxd.trans_le (min_le_right _ _)
        linarith)
  have hDir : ball 0 (r / 2) ⊆ U' := by
    intro d hd
    have hd' := mem_ball_zero_iff.mp hd
    have hx' := hxd.trans_le (min_le_left _ _)
    have hb : ‖d - (a - x)‖ < r := by
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_sub_rev a x]
      linarith
    exact hbase.domain_ball (mem_ball_zero_iff.mpr hb)
  have hOutput : ball 0 (t / 2) ⊆ M '' U' := by
    intro y hy
    have hy' : y ∈ ball (B 0) t := by
      rw [mem_ball, dist_eq_norm]
      exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hy])
    obtain ⟨d, hd, hBd⟩ := hImage hy'
    exact ⟨a - x + d, by simpa only [U', mem_preimage, add_sub_cancel_left] using hd, hBd⟩
  have hshift_dist (d e : E) :
      dist (d - (a - x)) (e - (a - x)) = dist d e := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hLip' : LipschitzOnWith (C + 1) M U' := LipschitzOnWith.of_dist_le_mul fun d hd e he ↦ by
    have h := hLip.dist_le_mul (d - (a - x)) hd (e - (a - x)) he
    rw [hBshift, hBshift, hshift_dist] at h
    have hCast : ((C + k x : ℝ≥0) : ℝ) ≤ ((C + 1 : ℝ≥0) : ℝ) := by
      exact_mod_cast add_le_add_right hkx.1 C
    exact h.trans (mul_le_mul_of_nonneg_right hCast dist_nonneg)
  have hAnti' : AntilipschitzWith (L + L) (fun d : U' ↦ M d) :=
    AntilipschitzWith.of_le_mul_dist fun d e ↦ by
      have hh := hAnti.le_mul_dist ⟨d - (a - x), d.2⟩ ⟨e - (a - x), e.2⟩
      simpa only [Subtype.dist_eq, hBshift, hshift_dist] using hh
  exact HasModelChart.of_bilipschitzOn (half_pos hr) hDir hOutput
    (hx.2 M hM).1 hLip' hAnti'

end Newton
