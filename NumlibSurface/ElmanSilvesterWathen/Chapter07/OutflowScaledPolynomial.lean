/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Dilation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowPolynomialWind

/-!
# The polynomial outflow benchmark on translated, scaled rectangles

The physical width and height are $s/2$ and $s$. The wind keeps its speed scale
under the change of coordinates, so the reference diffusivity is $\epsilon/s$.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace Lp
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω
local notation "vol[" Ω "]" => volume.restrict ((Ω : Opens V) : Set V)
private abbrev planeBasis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
local notation "b" => planeBasis

private theorem width_pos : (0 : ℝ) < 1 / 2 := by norm_num

private abbrev dil {r : ℝ} (hr : 0 < r) : V ≃L[ℝ] V :=
  EuclideanSpace.dilationEquiv hr.ne'

private abbrev pre {r : ℝ} (hr : 0 < r) (d : V) (Ω : Opens V) : Opens V :=
  affinePreimage (dil hr) d Ω

private abbrev chart {r : ℝ} (hr : 0 < r) (d x : V) : V := dil hr x + d

private theorem chart_coord {r : ℝ} (hr : 0 < r) (d x : V) (i : Fin 2) :
    chart hr d x i = r * x i + d i := rfl

private theorem comp_ae {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V} {P : V → Prop}
    (h : ∀ᵐ x ∂vol[Ω], P x) : ∀ᵐ x ∂vol[pre hr d Ω], P (chart hr d x) :=
  (isDiffeoOnWithBoundedJacobian_affine (dil hr) d Ω).ae_comp_restrict h

private def pullH1 {r : ℝ} (hr : 0 < r) (d : V) (Ω : Opens V) :
    H[1,Ω] →L[ℝ] H[1,pre hr d Ω] :=
  SobolevEuclidean.compDiffeoL (isDiffeoOnWithBoundedJacobian_affine (dil hr) d Ω)

private theorem fn_pullH1 {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V} (u : H[1,Ω]) :
    fn (pullH1 hr d Ω u) =ᵐ[vol[pre hr d Ω]] fun x ↦ fn u (chart hr d x) :=
  fn_compDiffeoL (isDiffeoOnWithBoundedJacobian_affine (dil hr) d Ω) u

private theorem exists_pullH2 {r : ℝ} (hr : 0 < r) (d : V) (Ω : Opens V) :
    ∃ A : H[2,Ω] →L[ℝ] H[2,pre hr d Ω],
      ∀ u, fn (A u) =ᵐ[vol[pre hr d Ω]] fun x ↦ fn u (chart hr d x) := by
  have hfn (u : H[2,Ω]) :
      fn (pullH1 hr d Ω (poissonH2ToH1 u)) =ᵐ[vol[pre hr d Ω]] fun x ↦ fn u (chart hr d x) :=
    fn_pullH1 hr d (poissonH2ToH1 u)
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) (pullH1 hr d Ω)
    (fun u ↦ ((memSobolev_comp_affine (dil hr) d
      (memSobolevMultiIndex u).memSobolev).memSobolevMultiIndex).congr_ae (hfn u).symm)
  exact ⟨A, fun u ↦ (hA u).trans (hfn u)⟩

private def pullH2 {r : ℝ} (hr : 0 < r) (d : V) (Ω : Opens V) :
    H[2,Ω] →L[ℝ] H[2,pre hr d Ω] :=
  (exists_pullH2 hr d Ω).choose

private theorem fn_pullH2 {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V} (u : H[2,Ω]) :
    fn (pullH2 hr d Ω u) =ᵐ[vol[pre hr d Ω]] fun x ↦ fn u (chart hr d x) :=
  (exists_pullH2 hr d Ω).choose_spec u

private theorem lower_pullH2 {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V} (u : H[2,Ω]) :
    poissonH2ToH1 (pullH2 hr d Ω u) = pullH1 hr d Ω (poissonH2ToH1 u) :=
  ext_of_fn_ae_eq ((fn_pullH2 hr d u).trans (fn_pullH1 hr d (poissonH2ToH1 u)).symm)

set_option maxHeartbeats 800000 in
-- Match multilinear and coordinate weak derivatives under the affine chain rule.
private theorem weakDeriv_similarity {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V}
    {k : ℕ} (u : H[k,Ω]) (v : H[k,pre hr d Ω])
    (hv : fn v =ᵐ[vol[pre hr d Ω]] fun x ↦ fn u (chart hr d x))
    (α : MultiIndexLE (Fin 2) k) :
    (weakDeriv v α : V → ℝ) =ᵐ[vol[pre hr d Ω]]
      fun x ↦ r ^ (∑ i, α.1 i) * weakDeriv u α (chart hr d x) := by
  let z := multiIndexTuple (b : Fin 2 → V) α.1
  obtain ⟨G, hG, -⟩ :=
    (memSobolevMultiIndex u).memSobolev.2 (∑ i, α.1 i) (by exact_mod_cast α.2)
  have hU := hG.lineDeriv z
  have hw := (hasWeakIteratedLineDerivOn u α).ae_eq hU
  have hv' := (hasWeakIteratedLineDerivOn v α).congr_ae hv (EventuallyEq.refl _ _)
  have hg := (hG.comp_affineEquiv (dil hr) d).lineDeriv z
  have he := (ae_restrict_iff' (pre hr d Ω).isOpen.measurableSet).2 (hv'.ae_eq hg)
  have hcomp := comp_ae hr d ((ae_restrict_iff' Ω.isOpen.measurableSet).2 hw)
  filter_upwards [he, hcomp] with x hx hux
  change weakDeriv v α x = G (chart hr d x) (fun i ↦ r • z i) at hx
  change weakDeriv u α (chart hr d x) = G (chart hr d x) z at hux
  rw [hx, hux]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (G (chart hr d x)).map_smul_univ (fun _ ↦ r) z

private abbrev part {Ω : Opens V} (i : Fin 2) : H[2,Ω] →L[ℝ] H[1,Ω] :=
  partialDerivL ℝ b 2 Ω volume i

private theorem part_pullH2 {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V}
    (u : H[2,Ω]) (i : Fin 2) :
    part i (pullH2 hr d Ω u) = r • pullH1 hr d Ω (part i u) := by
  apply ext_of_fn_ae_eq
  have h := weakDeriv_similarity hr d u _ (fn_pullH2 hr d u) (MultiIndexLE.singleLE i)
  have hg := fn_pullH1 hr d (part i u)
  filter_upwards [h, hg, coeFn_smul r (fnL ℝ b 1 2 _ volume (pullH1 hr d Ω (part i u)))]
    with x hx h₁ h₂
  change fn (r • pullH1 hr d Ω (part i u)) x =
    r • fn (pullH1 hr d Ω (part i u)) x at h₂
  rw [h₂, h₁, smul_eq_mul]
  change fn (partialDeriv ℝ b 2 _ volume i (pullH2 hr d Ω u)) x =
    r * fn (partialDeriv ℝ b 2 Ω volume i u) (chart hr d x)
  rw [fn_partialDeriv, fn_partialDeriv]
  simpa only [MultiIndexLE.singleLE, Finset.sum_pi_single', Finset.mem_univ, ite_true, pow_one]
    using hx

private theorem integral_similarity {r : ℝ} (hr : 0 < r) (d : V) (Ω : Opens V) (g : V → ℝ) :
    (∫ x in (pre hr d Ω : Set V), g (chart hr d x)) =
      r⁻¹ ^ 2 * ∫ x in (Ω : Set V), g x := by
  have h := setIntegral_comp_affine (μ := (volume : Measure V)) (dil hr) d g (Ω : Set V)
  rw [EuclideanSpace.det_dilationEquiv, ← inv_pow, abs_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  exact h

private theorem norm_L2_similarity {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V}
    {f : poissonL2 Ω} {g : poissonL2 (pre hr d Ω)} {a : ℝ} (ha : 0 ≤ a)
    (hg : (g : V → ℝ) =ᵐ[vol[pre hr d Ω]] fun x ↦ a * f (chart hr d x)) :
    ‖g‖ = a * r⁻¹ * ‖f‖ := by
  have H : ‖g‖ ^ 2 = (a * r⁻¹ * ‖f‖) ^ 2 := calc
    _ = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = a ^ 2 * ∫ x in (pre hr d Ω : Set V), f (chart hr d x) * f (chart hr d x) := by
      rw [L2.inner_eq_integral_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
      ring
    _ = _ := by
      rw [integral_similarity hr d Ω (fun x ↦ f x * f x), ← L2.inner_eq_integral_mul,
        real_inner_self_eq_norm_sq]
      ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp H

private theorem hessian_pullH2 {r : ℝ} (hr : 0 < r) (d : V) {Ω : Opens V} (u : H[2,Ω]) :
    Real.sqrt (poissonHessianSq (pullH2 hr d Ω u)) = r * Real.sqrt (poissonHessianSq u) := by
  have he (α : MultiIndexEq (Fin 2) 2) :
      ‖topDeriv (pullH2 hr d Ω u) α‖ = r * ‖topDeriv u α‖ := by
    have hα : (∑ i, α.1.1 i) = 2 := α.2
    have h := weakDeriv_similarity hr d u _ (fn_pullH2 hr d u) α.1
    change (topDeriv (pullH2 hr d Ω u) α : V → ℝ) =ᵐ[vol[pre hr d Ω]]
      (fun x ↦ r ^ (∑ i, α.1.1 i) * topDeriv u α (chart hr d x)) at h
    rw [hα] at h
    rw [norm_L2_similarity hr d (sq_nonneg r) h, show r ^ 2 * r⁻¹ = r by field_simp]
  simp only [poissonHessianSq, he, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- The open physical rectangle with lower left corner `c`, width $s/2$ and height $s$. -/
def scaledOutflowDomain (c : V) {s : ℝ} (hs : 0 < s) : Opens V :=
  pre (inv_pos.mpr hs) (-(s⁻¹ • c)) D

local notation "P[" c "," hs "]" => scaledOutflowDomain c hs

private abbrev ref {s : ℝ} (hs : 0 < s) (c x : V) : V :=
  chart (inv_pos.mpr hs) (-(s⁻¹ • c)) x

private theorem ref_coord {s : ℝ} (hs : 0 < s) (c x : V) (i : Fin 2) :
    ref hs c x i = (x i - c i) / s := by
  rw [chart_coord]
  change s⁻¹ * x i + -(s⁻¹ * c i) = _
  rw [div_eq_mul_inv]
  ring

/-- The rectangle uses the physical Cartesian side coordinates and ordinary planar volume. -/
theorem mem_scaledOutflowDomain (c x : V) {s : ℝ} (hs : 0 < s) :
    x ∈ P[c,hs] ↔ x 0 ∈ Ioo (c 0) (c 0 + s / 2) ∧ x 1 ∈ Ioo (c 1) (c 1 + s) := by
  change ref hs c x 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ ref hs c x 1 ∈ Ioo (0 : ℝ) 1 ↔ _
  simp only [mem_Ioo, ref_coord, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> rintro ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The physical rectangle as a Chapter 1 fitted cell, centered at
$c+(s/4,s/2)$. -/
def scaledOutflowCell (c : V) {s : ℝ} (hs : 0 < s) : PoissonRectangle :=
  ⟨c + planeVector (s / 4) (s / 2), s / 2, s, half_pos hs, hs⟩

/-- The PDE domain is exactly the open cell used by the rectangular finite elements. -/
theorem scaledOutflowCell_eq (c : V) {s : ℝ} (hs : 0 < s) :
    (scaledOutflowCell c hs).cell = P[c,hs] := by
  ext x
  change x ∈ ((scaledOutflowCell c hs).cell : Set V) ↔ x ∈ P[c,hs]
  rw [mem_scaledOutflowDomain]
  simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect, mem_Ioo]
  have ex : (scaledOutflowCell c hs).center 0 = c 0 + s / 4 := by
    simp [scaledOutflowCell, planeVector_zero_coord]
  have ey : (scaledOutflowCell c hs).center 1 = c 1 + s / 2 := by
    simp [scaledOutflowCell, planeVector_one_coord]
  have hw : (scaledOutflowCell c hs).width = s / 2 := rfl
  have hh : (scaledOutflowCell c hs).height = s := rfl
  rw [ex, ey, hw, hh]
  have e₀ : c 0 + s / 4 - s / 2 / 2 = c 0 := by ring
  have e₁ : c 0 + s / 4 + s / 2 / 2 = c 0 + s / 2 := by ring
  have e₂ : c 1 + s / 2 - s / 2 = c 1 := by ring
  have e₃ : c 1 + s / 2 + s / 2 = c 1 + s := by ring
  rw [e₀, e₁, e₂, e₃]
  tauto

private theorem left_inverse_chart {s : ℝ} (hs : 0 < s) (c x : V) :
    ref hs c (chart hs c x) = x := by
  ext i
  rw [ref_coord, chart_coord]
  field_simp
  ring

private theorem right_inverse_chart {s : ℝ} (hs : 0 < s) (c x : V) :
    chart hs c (ref hs c x) = x := by
  ext i
  rw [chart_coord, ref_coord]
  field_simp
  ring

private theorem pre_physical {s : ℝ} (hs : 0 < s) (c : V) :
    pre hs c P[c,hs] = D := by
  ext x
  change ref hs c (chart hs c x) ∈ D ↔ x ∈ D
  rw [left_inverse_chart]

private theorem readMap {s : ℝ} (hs : 0 < s) (c : V) :
    IsDiffeoOnWithBoundedJacobian (chart hs c) (fun y ↦ (dil hs).symm (y - c))
      (D : Set V) P[c,hs]
      (max ‖(dil hs : V →L[ℝ] V)‖ ‖((dil hs).symm : V →L[ℝ] V)‖) := by
  rw [← Opens.coe_inj.mpr (pre_physical hs c)]
  exact isDiffeoOnWithBoundedJacobian_affine (dil hs) c P[c,hs]

private def push1 {s : ℝ} (hs : 0 < s) (c : V) : H[1,D] →L[ℝ] H[1,P[c,hs]] :=
  pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) D

private def push2 {s : ℝ} (hs : 0 < s) (c : V) : H[2,D] →L[ℝ] H[2,P[c,hs]] :=
  pullH2 (inv_pos.mpr hs) (-(s⁻¹ • c)) D

private def read1 {s : ℝ} (hs : 0 < s) (c : V) : H[1,P[c,hs]] →L[ℝ] H[1,D] :=
  SobolevEuclidean.compDiffeoL (readMap hs c)

private theorem fn_read1 {s : ℝ} (hs : 0 < s) (c : V) (u : H[1,P[c,hs]]) :
    fn (read1 hs c u) =ᵐ[vol[D]] fun x ↦ fn u (chart hs c x) :=
  fn_compDiffeoL (readMap hs c) u

private theorem read1_push1 {s : ℝ} (hs : 0 < s) (c : V) (u : H[1,D]) :
    read1 hs c (push1 hs c u) = u := by
  apply ext_of_fn_ae_eq
  apply (fn_read1 hs c _).trans
  have h := (readMap hs c).ae_comp_restrict (fn_pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) u)
  filter_upwards [h] with x hx
  exact hx.trans (congrArg (fn u) (left_inverse_chart hs c x))

private theorem push1_read1 {s : ℝ} (hs : 0 < s) (c : V) (u : H[1,P[c,hs]]) :
    push1 hs c (read1 hs c u) = u := by
  apply ext_of_fn_ae_eq
  apply (fn_pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) _).trans
  have h := comp_ae (inv_pos.mpr hs) (-(s⁻¹ • c)) (fn_read1 hs c u)
  filter_upwards [h] with x hx
  exact hx.trans (congrArg (fn u) (right_inverse_chart hs c x))

private theorem memLp_readL2 {s : ℝ} (hs : 0 < s) (c : V) (u : poissonL2 P[c,hs]) :
    MemLp (fun x ↦ u (chart hs c x)) 2 vol[D] := by
  have h := memLp_comp_affine (dil hs) c (P[c,hs]).isOpen.measurableSet (Lp.memLp u)
  change MemLp _ 2 vol[pre hs c P[c,hs]] at h
  rwa [pre_physical] at h

private def readL2 {s : ℝ} (hs : 0 < s) (c : V) (u : poissonL2 P[c,hs]) : poissonL2 D :=
  (memLp_readL2 hs c u).toLp (fun x ↦ u (chart hs c x))

private theorem fn_readL2 {s : ℝ} (hs : 0 < s) (c : V) (u : poissonL2 P[c,hs]) :
    (readL2 hs c u : V → ℝ) =ᵐ[vol[D]] fun x ↦ u (chart hs c x) :=
  MemLp.coeFn_toLp _

private theorem norm_readL2 {s : ℝ} (hs : 0 < s) (c : V) (u : poissonL2 P[c,hs]) :
    ‖readL2 hs c u‖ = s⁻¹ * ‖u‖ := by
  have h := integral_similarity hs c P[c,hs] (fun x ↦ u x * u x)
  rw [pre_physical] at h
  have hh : ‖readL2 hs c u‖ ^ 2 = (s⁻¹ * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in (D : Set V), u (chart hs c x) * u (chart hs c x) :=
        integral_congr_ae ((fn_readL2 hs c u).mono fun _ hx ↦ by rw [hx])
      _ = _ := by rw [h, ← L2.inner_eq_integral_mul, real_inner_self_eq_norm_sq, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hh

/-- The translated and scaled polynomial wind has unchanged velocity magnitude. -/
def scaledOutflowWind (c : V) {s : ℝ} (hs : 0 < s) (x : V) : V :=
  outflowPolynomialWind (ref hs c x)

/-- The physical variable outlet coefficient, expressed in the vertical coordinate. -/
def scaledOutflowRobin (c : V) (s : ℝ) (x : V) : ℝ :=
  3 / 2 + (x 1 - c 1) / s

/-- The physical open face named by its outward coordinate normal. -/
def scaledOutflowFace (c : V) {s : ℝ} (hs : 0 < s) (w : CavityWall) : Set V :=
  ref hs c ⁻¹' w.face (1 / 2) 1

/-- Each open face is the corresponding coordinate face of the physical rectangle. -/
theorem mem_scaledOutflowFace (c x : V) {s : ℝ} (hs : 0 < s) (wall : CavityWall) :
    x ∈ scaledOutflowFace c hs wall ↔
      match wall with
      | .left => x 0 = c 0 ∧ x 1 ∈ Ioo (c 1) (c 1 + s)
      | .right => x 0 = c 0 + s / 2 ∧ x 1 ∈ Ioo (c 1) (c 1 + s)
      | .bottom => x 1 = c 1 ∧ x 0 ∈ Ioo (c 0) (c 0 + s / 2)
      | .top => x 1 = c 1 + s ∧ x 0 ∈ Ioo (c 0) (c 0 + s / 2) := by
  cases wall <;> change (_ = _ ∧ _ ∈ Ioo _ _) ↔ _
  all_goals
    simp only [ref_coord, div_eq_iff hs.ne', zero_mul, one_mul, mem_Ioo,
      lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> rintro ⟨he, hl, hu⟩ <;>
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem continuous_chart {r : ℝ} (hr : 0 < r) (d : V) : Continuous (chart hr d) :=
  (dil hr).continuous.add continuous_const

/-- The scaled wind remains divergence-free in physical coordinates. -/
theorem scaledOutflowWind_div (c : V) {s : ℝ} (hs : 0 < s) (x : V) :
    EuclideanSpace.div (scaledOutflowWind c hs) x = 0 := by
  have h := (outflowPolynomialWind_smooth.differentiable (by norm_num) _).hasFDerivAt.comp x
    ((dil (inv_pos.mpr hs)).hasFDerivAt.add_const (-(s⁻¹ • c)))
  change HasFDerivAt (scaledOutflowWind c hs) _ x at h
  simp only [EuclideanSpace.div, h.fderiv, ContinuousLinearMap.comp_apply]
  have he (i : Fin 2) : (dil (inv_pos.mpr hs) : V →L[ℝ] V) (EuclideanSpace.single i 1) =
      s⁻¹ • (EuclideanSpace.single i 1 : V) := rfl
  simp only [he, map_smul, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← EuclideanSpace.div, outflowPolynomialWind_div, mul_zero]

/-- On the physical right face the outward speed is the Robin coefficient, between $3/2$ and $5/2$.
The inlet is strictly inward and the horizontal faces are impermeable. -/
theorem scaledOutflowWind_faces (c : V) {s : ℝ} (hs : 0 < s) :
    (∀ x ∈ scaledOutflowFace c hs .right,
      ⟪scaledOutflowWind c hs x, CavityWall.right.normal⟫_ℝ = scaledOutflowRobin c s x ∧
      3 / 2 ≤ scaledOutflowRobin c s x ∧ scaledOutflowRobin c s x ≤ 5 / 2) ∧
    (∀ x ∈ scaledOutflowFace c hs .left,
      ⟪scaledOutflowWind c hs x, CavityWall.left.normal⟫_ℝ < 0) ∧
    (∀ x ∈ scaledOutflowFace c hs .bottom,
      ⟪scaledOutflowWind c hs x, CavityWall.bottom.normal⟫_ℝ = 0) ∧
    (∀ x ∈ scaledOutflowFace c hs .top,
      ⟪scaledOutflowWind c hs x, CavityWall.top.normal⟫_ℝ = 0) := by
  have hn (w : CavityWall) {x : V} (hx : x ∈ scaledOutflowFace c hs w) :
      rectangularCavityNormal (1 / 2) 1 (ref hs c x) = w.normal :=
    rectangularCavityNormal_eq_wall width_pos zero_lt_one w hx
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hy := outflowPolynomialRobinProfile_bounds
      (Ioo_subset_Icc_self (show ref hs c x 1 ∈ Ioo (0 : ℝ) 1 from hx.2))
    have he : outflowPolynomialRobinProfile (ref hs c x 1) = scaledOutflowRobin c s x := by
      simp only [outflowPolynomialRobinProfile, ref_coord, scaledOutflowRobin]
    refine ⟨?_, he ▸ hy⟩
    rw [scaledOutflowWind, ← hn _ hx, ← he]
    exact outflowPolynomialWind_normal_right hx
  · rw [scaledOutflowWind, ← hn _ hx]
    exact outflowPolynomialWind_normal_sign.1 _ hx
  · rw [scaledOutflowWind, ← hn _ hx]
    exact outflowPolynomialWind_other_faces.2.1 _ hx
  · rw [scaledOutflowWind, ← hn _ hx]
    exact outflowPolynomialWind_other_faces.2.2 _ hx

/-- The speed bound is independent of size. The physical wind derivative scales as $1/s$. -/
theorem scaledOutflowWind_bounds (c : V) {s : ℝ} (hs : 0 < s) {x : V} (hx : x ∈ P[c,hs]) :
    ‖scaledOutflowWind c hs x‖ ≤ 4 ∧ ‖fderiv ℝ (scaledOutflowWind c hs) x‖ ≤ 4 / s := by
  have href : ref hs c x ∈ D := hx
  obtain ⟨hW, hDW⟩ := outflowPolynomialWind_norm_bounds href
  have h := (outflowPolynomialWind_smooth.differentiable (by norm_num) _).hasFDerivAt.comp x
    ((dil (inv_pos.mpr hs)).hasFDerivAt.add_const (-(s⁻¹ • c)))
  change HasFDerivAt (scaledOutflowWind c hs) _ x at h
  refine ⟨hW, ?_⟩
  rw [h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ outflowPolynomialWind (ref hs c x) (s⁻¹ • v)‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), div_eq_mul_inv]
  calc
    _ ≤ s⁻¹ * (‖fderiv ℝ outflowPolynomialWind (ref hs c x)‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr hs.le)
    _ ≤ s⁻¹ * (4 * ‖v‖) := by gcongr
    _ = _ := by ring

private theorem memLp_scaledWind (c : V) {s : ℝ} (hs : 0 < s) :
    MemLp (scaledOutflowWind c hs) ⊤ vol[P[c,hs]] := by
  have hW := outflowPolynomialWind_smooth.continuous.comp
    (continuous_chart (inv_pos.mpr hs) (-(s⁻¹ • c)))
  refine memLp_top_of_bound hW.aestronglyMeasurable 4
    ((ae_restrict_mem (P[c,hs]).isOpen.measurableSet).mono fun _ hx ↦ ?_)
  exact (outflowPolynomialWind_norm_bounds hx).1

/-- The volume representative of the actual polynomial wind in physical coordinates. -/
def scaledOutflowWindLp (c : V) {s : ℝ} (hs : 0 < s) : Lp V ⊤ vol[P[c,hs]] :=
  (memLp_scaledWind c hs).toLp (scaledOutflowWind c hs)

private theorem coe_scaledWind (c : V) {s : ℝ} (hs : 0 < s) :
    (scaledOutflowWindLp c hs : V → V) =ᵐ[vol[P[c,hs]]] scaledOutflowWind c hs :=
  MemLp.coeFn_toLp _

local notation "B" => rectangularCavityBoundaryData width_pos zero_lt_one
local notation "T" => rectangularCavity_traceFamily width_pos zero_lt_one
local notation "K" => rectangularOutflowSpace width_pos zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "N" => CavityWall.right.face (1 / 2) 1
local notation "w" => closureWindLp B outflowPolynomialWind_smooth.continuous.continuousOn
local notation "A[" ε "]" => convectionDiffusionForm D ε w

private theorem weakDeriv_push1 {s : ℝ} (hs : 0 < s) (c : V) (u : H[1,D]) (i : Fin 2) :
    (weakDeriv (push1 hs c u) (MultiIndexLE.single i) : V → ℝ) =ᵐ[vol[P[c,hs]]]
      fun x ↦ s⁻¹ * weakDeriv u (MultiIndexLE.single i) (ref hs c x) := by
  have he : (∑ j, (MultiIndexLE.single i).1 j) = 1 := by simp [MultiIndexLE.single]
  have h := weakDeriv_similarity (inv_pos.mpr hs) (-(s⁻¹ • c)) u _
    (fn_pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) u) (MultiIndexLE.single i)
  rw [he, pow_one] at h
  exact h

set_option maxHeartbeats 850000 in
-- Rewrite the physical weak derivatives before changing volume variables.
private theorem dirichlet_push {s : ℝ} (hs : 0 < s) (c : V) (u v : H[1,D]) :
    Elliptic.dirichletForm P[c,hs] (push1 hs c u) (push1 hs c v) =
      Elliptic.dirichletForm D u v := by
  rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
  let g (x : V) := ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x *
    weakDeriv v (MultiIndexLE.single i) x
  calc
    _ = s⁻¹ ^ 2 * ∫ x in (P[c,hs] : Set V), g (ref hs c x) := by
      rw [← integral_const_mul]
      have hU := ae_all_iff.2 (weakDeriv_push1 hs c u)
      have hV := ae_all_iff.2 (weakDeriv_push1 hs c v)
      apply integral_congr_ae
      filter_upwards [hU, hV] with x hx hy
      simp only [g, hx, hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by
      have he := integral_similarity (inv_pos.mpr hs) (-(s⁻¹ • c)) D g
      change (∫ x in (P[c,hs] : Set V), g (ref hs c x)) = (s⁻¹)⁻¹ ^ 2 *
        ∫ x in (D : Set V), g x at he
      rw [he, inv_inv]
      field_simp
      rfl

set_option maxHeartbeats 850000 in
-- Rewrite the physical weak derivatives before changing volume variables.
private theorem convection_push {s : ℝ} (hs : 0 < s) (c : V) (u v : H[1,D]) :
    convectionForm P[c,hs] (scaledOutflowWindLp c hs) (push1 hs c u) (push1 hs c v) =
      s * convectionForm D w u v := by
  have hgrad : gradFn (push1 hs c u) =ᵐ[vol[P[c,hs]]]
      fun x ↦ s⁻¹ • gradFn u (ref hs c x) := by
    filter_upwards [ae_all_iff.2 (weakDeriv_push1 hs c u)] with x hx
    ext i
    exact hx i
  let g (x : V) := ⟪w x, gradFn u x⟫_ℝ * fn v x
  have hwn := comp_ae (inv_pos.mpr hs) (-(s⁻¹ • c))
    (coeFn_closureWindLp B outflowPolynomialWind_smooth.continuous.continuousOn)
  rw [convectionForm_apply, convectionForm_apply]
  calc
    _ = s⁻¹ * ∫ x in (P[c,hs] : Set V), g (ref hs c x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [coe_scaledWind c hs, hwn, hgrad,
        fn_pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) v] with x hx hy hg hv
      change ⟪scaledOutflowWindLp c hs x, gradFn (push1 hs c u) x⟫_ℝ * fn (push1 hs c v) x =
        s⁻¹ * g (ref hs c x)
      change fn (push1 hs c v) x = fn v (ref hs c x) at hv
      change w (ref hs c x) = scaledOutflowWind c hs x at hy
      rw [hx, hg, hv, real_inner_smul_right, ← hy]
      simp only [g, mul_assoc]
    _ = _ := by
      have he := integral_similarity (inv_pos.mpr hs) (-(s⁻¹ • c)) D g
      change (∫ x in (P[c,hs] : Set V), g (ref hs c x)) = (s⁻¹)⁻¹ ^ 2 *
        ∫ x in (D : Set V), g x at he
      rw [he, inv_inv]
      field_simp
      rfl

private theorem form_push {s : ℝ} (hs : 0 < s) (c : V) (ε : ℝ) (u v : H[1,D]) :
    convectionDiffusionForm P[c,hs] ε (scaledOutflowWindLp c hs) (push1 hs c u) (push1 hs c v) =
      s * A[ε / s] u v := by
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply, dirichlet_push, convection_push]
  field_simp

private theorem load_push {s : ℝ} (hs : 0 < s) (c : V) (f : poissonL2 P[c,hs]) (v : H[1,D]) :
    ⟪f, poissonVolumeValue (push1 hs c v)⟫_ℝ =
      s * ⟪s • readL2 hs c f, poissonVolumeValue v⟫_ℝ := by
  rw [real_inner_smul_left, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  have hg := integral_similarity hs c P[c,hs] (fun x ↦ f x * fn (push1 hs c v) x)
  rw [pre_physical] at hg
  have hV := (readMap hs c).ae_comp_restrict (fn_pullH1 (inv_pos.mpr hs) (-(s⁻¹ • c)) v)
  have h : (∫ x in (D : Set V), readL2 hs c f x * fn v x) =
      s⁻¹ ^ 2 * ∫ x in (P[c,hs] : Set V), f x * fn (push1 hs c v) x := by
    rw [← hg]
    apply integral_congr_ae
    filter_upwards [fn_readL2 hs c f, hV] with x hx hv
    rw [hx, show fn (push1 hs c v) (chart hs c x) = fn v x from
      hv.trans (congrArg (fn v) (left_inverse_chart hs c x))]
  change _ = s * (s * ∫ x in (D : Set V), readL2 hs c f x * fn v x)
  rw [h]
  change (∫ x in (P[c,hs] : Set V), f x * fn (push1 hs c v) x) = _
  field_simp

/-- The arclength under a physical similarity is the pushforward times the positive scale. -/
def scaledOutflowArclength (c : V) {s : ℝ} (hs : 0 < s) (S : Set V) : Measure V :=
  ENNReal.ofReal s • ((B).σ.restrict S).map (chart hs c)

private theorem measure_backward {s : ℝ} (hs : 0 < s) (c : V) (μ : Measure V) :
    MeasurePreserving (ref hs c) (μ.map (chart hs c)) μ := by
  have hm := (continuous_chart (inv_pos.mpr hs) (-(s⁻¹ • c))).measurable
  refine ⟨hm, ?_⟩
  rw [Measure.map_map hm (continuous_chart hs c).measurable,
    show ref hs c ∘ chart hs c = id from funext (left_inverse_chart hs c), Measure.map_id]

private theorem ae_surface_push {s : ℝ} (hs : 0 < s) (c : V) {S : Set V} {Q : V → Prop}
    (h : ∀ᵐ x ∂(B).σ.restrict S, Q x) :
    ∀ᵐ y ∂scaledOutflowArclength c hs S, Q (ref hs c y) :=
  (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.2 hs)).2
    ((measure_backward hs c ((B).σ.restrict S)).quasiMeasurePreserving.ae h)

private theorem map_wallParameter {s : ℝ} (hs : 0 < s) (c : V) (wall : CavityWall) :
    chart hs c ∘ wall.param (1 / 2) 1 =
      (fun t ↦ wall.param (s / 2) s t + c) ∘ (s * ·) := by
  funext t
  have h (i : Fin 2) : chart hs c (wall.param (1 / 2) 1 t) i =
      (wall.param (s / 2) s (s * t) + c) i := by
    rw [chart_coord]
    cases wall <;> fin_cases i <;>
      simp [CavityWall.param, planeVector_zero_coord, planeVector_one_coord]; ring
  exact WithLp.ofLp_injective 2 (funext h)

/-- On each open physical face the measure is Lebesgue measure in its unit-speed coordinate. -/
theorem scaledOutflowArclength_face (c : V) {s : ℝ} (hs : 0 < s) (wall : CavityWall) :
    scaledOutflowArclength c hs (wall.face (1 / 2) 1) =
      (volume.restrict (Ioo 0 (wall.length (s / 2) s))).map
        (fun t ↦ wall.param (s / 2) s t + c) := by
  have hμ : (B).σ.restrict (wall.face (1 / 2) 1) = wall.arclength (1 / 2) 1 :=
    rectangularCavityArclength_restrict_face width_pos zero_lt_one wall
  have hm := (wall.isometry_param (1 / 2) 1).continuous.measurable
  have hm' : Measurable (fun t ↦ wall.param (s / 2) s t + c) :=
    ((wall.isometry_param (s / 2) s).continuous.add continuous_const).measurable
  have hSmul : Measurable (s * ·) := measurable_const_mul s
  have hset : (s * ·) ⁻¹' Ioo 0 (wall.length (s / 2) s) = Ioo 0 (wall.length (1 / 2) 1) := by
    have hlen : wall.length (s / 2) s = s * wall.length (1 / 2) 1 := by
      cases wall <;> simp [CavityWall.length, div_eq_mul_inv]
    ext x
    change 0 < s * x ∧ s * x < wall.length (s / 2) s ↔ _
    rw [hlen, mul_pos_iff_of_pos_left hs, mul_lt_mul_iff_right₀ hs]
    rfl
  have hscale : ENNReal.ofReal s •
      (volume.restrict (Ioo 0 (wall.length (1 / 2) 1))).map (s * ·) =
      volume.restrict (Ioo 0 (wall.length (s / 2) s)) := by
    have hrest := Measure.restrict_map (μ := volume) hSmul
      (s := Ioo 0 (wall.length (s / 2) s)) measurableSet_Ioo
    rw [hset] at hrest
    rw [← hrest, ← Measure.restrict_smul]
    have hv := Real.smul_map_volume_mul_left hs.ne'
    rw [abs_of_pos hs] at hv
    rw [hv]
  unfold scaledOutflowArclength
  rw [hμ, CavityWall.arclength, Measure.map_map (continuous_chart hs c).measurable hm,
    map_wallParameter, ← Measure.map_map hm' hSmul,
    ← Measure.map_smul _ hm'.aemeasurable, hscale]

private def surfacePushFun {s : ℝ} (hs : 0 < s) (c : V) (S : Set V)
    (f : Lp ℝ 2 ((B).σ.restrict S)) : Lp ℝ 2 (scaledOutflowArclength c hs S) :=
  ((Lp.memLp f).comp_measurePreserving (measure_backward hs c _)).smul_measure
    ENNReal.ofReal_ne_top |>.toLp (fun y ↦ f (ref hs c y))

private theorem coe_surfacePushFun {s : ℝ} (hs : 0 < s) (c : V) (S : Set V)
    (f : Lp ℝ 2 ((B).σ.restrict S)) :
    (surfacePushFun hs c S f : V → ℝ) =ᵐ[scaledOutflowArclength c hs S]
      fun y ↦ f (ref hs c y) :=
  MemLp.coeFn_toLp _

private def surfacePushLinear {s : ℝ} (hs : 0 < s) (c : V) (S : Set V) :
    Lp ℝ 2 ((B).σ.restrict S) →ₗ[ℝ] Lp ℝ 2 (scaledOutflowArclength c hs S) where
  toFun := surfacePushFun hs c S
  map_add' f g := Lp.ext (by
    filter_upwards [coe_surfacePushFun hs c S (f + g), coe_surfacePushFun hs c S f,
      coe_surfacePushFun hs c S g, coeFn_add (surfacePushFun hs c S f) (surfacePushFun hs c S g),
      ae_surface_push hs c (coeFn_add f g)] with x hfg hf hg hadd h
    change surfacePushFun hs c S (f + g) x = (surfacePushFun hs c S f + surfacePushFun hs c S g) x
    simp only [hfg, h, hadd, Pi.add_apply, hf, hg])
  map_smul' a f := Lp.ext (by
    filter_upwards [coe_surfacePushFun hs c S (a • f), coe_surfacePushFun hs c S f,
      coeFn_smul a (surfacePushFun hs c S f), ae_surface_push hs c (coeFn_smul a f)]
      with x haf hf hsmul h
    change surfacePushFun hs c S (a • f) x = (a • surfacePushFun hs c S f) x
    simp only [haf, h, hsmul, Pi.smul_apply, hf])

private theorem norm_surfacePushFun {s : ℝ} (hs : 0 < s) (c : V) (S : Set V)
    (f : Lp ℝ 2 ((B).σ.restrict S)) :
    ‖surfacePushFun hs c S f‖ = Real.sqrt s * ‖f‖ := by
  have he : ‖surfacePushFun hs c S f‖ ^ 2 = s * ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    have h := integral_congr_ae ((coe_surfacePushFun hs c S f).mono fun _ hx ↦
      congrArg (fun y : ℝ ↦ y * y) hx)
    change _ = ∫ y, f (ref hs c y) * f (ref hs c y) ∂scaledOutflowArclength c hs S at h
    let g : V → ℝ := fun x ↦ f x * f x
    have hg := (measure_backward hs c ((B).σ.restrict S)).integral_comp
      (measurableEmbedding_affine (dil (inv_pos.mpr hs)) (-(s⁻¹ • c))) g
    rw [h, scaledOutflowArclength, integral_smul_measure, ENNReal.toReal_ofReal hs.le, smul_eq_mul]
    change s * (∫ x, g (ref hs c x) ∂((B).σ.restrict S).map (chart hs c)) = _
    rw [hg]
    change s * (∫ x, f x * f x ∂(B).σ.restrict S) = _
    rw [← L2.inner_eq_integral_mul, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    (he.trans (by rw [mul_pow, Real.sq_sqrt hs.le]))

private def surfacePush {s : ℝ} (hs : 0 < s) (c : V) (S : Set V) :
    Lp ℝ 2 ((B).σ.restrict S) →L[ℝ] Lp ℝ 2 (scaledOutflowArclength c hs S) :=
  (surfacePushLinear hs c S).mkContinuous (Real.sqrt s) fun f ↦ (norm_surfacePushFun hs c S f).le

/-- The physical $H^1$ trace on the transported portion of the boundary. -/
def scaledOutflowTrace (c : V) {s : ℝ} (hs : 0 < s) (S : Set V) :
    H[1,P[c,hs]] →L[ℝ] Lp ℝ 2 (scaledOutflowArclength c hs S) :=
  (surfacePush hs c S).comp ((poissonBoundaryTrace T S).comp (read1 hs c))

private theorem trace_push {s : ℝ} (hs : 0 < s) (c : V) (S : Set V) (u : H[1,D]) :
    scaledOutflowTrace c hs S (push1 hs c u) = surfacePush hs c S (poissonBoundaryTrace T S u) := by
  simp only [scaledOutflowTrace, ContinuousLinearMap.comp_apply, read1_push1]

/-- On a continuous representative the transported trace agrees with its actual boundary values. -/
theorem scaledOutflowTrace_ae_eq (c : V) {s : ℝ} (hs : 0 < s) (S : Set V)
    (u : H[1,P[c,hs]]) {g : V → ℝ} (h : fn u =ᵐ[vol[P[c,hs]]] g)
    (hg : ContinuousOn g (closure (P[c,hs] : Set V))) :
    (scaledOutflowTrace c hs S u : V → ℝ) =ᵐ[scaledOutflowArclength c hs S] g := by
  have hfn := (fn_read1 hs c u).trans ((readMap hs c).ae_comp_restrict h)
  have hcont : ContinuousOn (g ∘ chart hs c) (closure (D : Set V)) := by
    have h' := hg.comp_affine_closure (dil hs) c
    change ContinuousOn (g ∘ chart hs c) (closure (pre hs c P[c,hs] : Set V)) at h'
    rwa [pre_physical hs c] at h'
  have ht := (poissonBoundaryTrace_ae_eq T S (read1 hs c u)).trans
    (ae_mono Measure.restrict_le_self ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hfn hcont))
  refine (coe_surfacePushFun hs c S _).trans ?_
  filter_upwards [ae_surface_push hs c ht] with y hy
  change poissonBoundaryTrace T S (read1 hs c u) (ref hs c y) = g y
  exact hy.trans (congrArg g (right_inverse_chart hs c y))

/-- Zero trace on the three physical essential walls defines the homogeneous space. -/
def scaledOutflowSpace (c : V) {s : ℝ} (hs : 0 < s) : Submodule ℝ H[1,P[c,hs]] :=
  (scaledOutflowTrace c hs Γ).ker

private theorem push_mem_iff {s : ℝ} (hs : 0 < s) (c : V) (u : H[1,D]) :
    push1 hs c u ∈ scaledOutflowSpace c hs ↔ u ∈ K := by
  change scaledOutflowTrace c hs Γ (push1 hs c u) = 0 ↔ poissonBoundaryTrace T Γ u = 0
  rw [trace_push]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hn := norm_surfacePushFun hs c Γ (poissonBoundaryTrace T Γ u)
  change ‖surfacePush hs c Γ (poissonBoundaryTrace T Γ u)‖ = _ at hn
  rw [h, _root_.norm_zero, eq_comm, mul_eq_zero] at hn
  exact norm_eq_zero.mp (hn.resolve_left (Real.sqrt_pos.2 hs).ne')

/-- The physical outlet derivative is the trace of the first physical weak derivative. -/
def scaledOutflowDerivative (c : V) {s : ℝ} (hs : 0 < s) :
    H[2,P[c,hs]] →L[ℝ] Lp ℝ 2 (scaledOutflowArclength c hs N) :=
  (scaledOutflowTrace c hs N).comp (part 0)

private theorem derivative_push {s : ℝ} (hs : 0 < s) (c : V) (u : H[2,D]) :
    scaledOutflowDerivative c hs (push2 hs c u) =
      s⁻¹ • surfacePush hs c N (rectangularOutletDerivative width_pos zero_lt_one u) := by
  change scaledOutflowTrace c hs N (part 0 (push2 hs c u)) = _
  rw [show part 0 (push2 hs c u) = s⁻¹ • push1 hs c (part 0 u) from
    part_pullH2 (inv_pos.mpr hs) (-(s⁻¹ • c)) u 0, map_smul, trace_push]
  rfl

private theorem norm_referenceLoad {s : ℝ} (hs : 0 < s) (c : V) (f : poissonL2 P[c,hs]) :
    ‖s • readL2 hs c f‖ = ‖f‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_readL2, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

/-- The dimensional primal Hessian constant for the rectangle of height `s`. -/
def scaledOutflowPrimalBound (ε s : ℝ) : ℝ :=
  s⁻¹ * outflowRobinPrimalHessianBound (ε / s) (ε / s / 2) 4

/-- In physical dimensions the primal bound is proportional to
$\epsilon^{-1}(1 + 8s/\epsilon)$. -/
theorem scaledOutflowPrimalBound_eq {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    scaledOutflowPrimalBound ε s =
      (2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))) *
        (ε⁻¹ * (1 + 8 * s / ε)) := by
  unfold scaledOutflowPrimalBound outflowRobinPrimalHessianBound
  field_simp
  ring

/-- The dimensional adjoint Hessian constant with the same physical wind speed scale. -/
def scaledOutflowAdjointBound (ε s : ℝ) : ℝ :=
  s⁻¹ * outflowRobinAdjointProfileHessianBound (ε / s) (ε / s / 2) 4 4 (5 / 2)

private theorem energy_push2 {s : ℝ} (hs : 0 < s) (c : V) (u : H[2,D]) :
    poissonH2ToH1 (push2 hs c u) = push1 hs c (poissonH2ToH1 u) :=
  lower_pullH2 (inv_pos.mpr hs) (-(s⁻¹ • c)) u

private theorem hessian_push2 {s : ℝ} (hs : 0 < s) (c : V) (u : H[2,D]) :
    Real.sqrt (poissonHessianSq (push2 hs c u)) = s⁻¹ * Real.sqrt (poissonHessianSq u) :=
  hessian_pullH2 (inv_pos.mpr hs) (-(s⁻¹ • c)) u

local notation "AP[" c "," hs "," ε "]" =>
  convectionDiffusionForm (scaledOutflowDomain c hs) ε (scaledOutflowWindLp c hs)

/-- The physical energy still controls the unscaled physical gradient with coefficient
$\epsilon$. The convection term adds nonnegative flux through the outlet. -/
theorem scaledOutflowPolynomial_coercive (c : V) {s : ℝ} (hs : 0 < s) (ε : ℝ)
    (u : H[1,P[c,hs]]) (hu : u ∈ scaledOutflowSpace c hs) :
    ε * gradNorm u ^ 2 ≤ AP[c,hs,ε] u u := by
  let v := read1 hs c u
  have hTransport : push1 hs c v = u := push1_read1 hs c u
  have hv : v ∈ K := (push_mem_iff hs c v).1 (hTransport.symm ▸ hu)
  have hgrad := dirichlet_push hs c v v
  rw [hTransport, Elliptic.dirichletForm_self_eq_gradNorm_sq,
    Elliptic.dirichletForm_self_eq_gradNorm_sq] at hgrad
  rw [hgrad, ← hTransport, form_push]
  calc
    _ = s * ((ε / s) * gradNorm v ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (outflowPolynomialWind_grad_coercive (ε / s) v hv) hs.le

set_option maxHeartbeats 850000 in
-- Transport both the natural trace and the weak equation with the physical load.
/-- Physical primal regularity with zero normal derivative on the open right outlet. -/
theorem scaledOutflowPolynomial_primal (c : V) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (f : poissonL2 P[c,hs]) :
    ∃ u : H[2,P[c,hs]], poissonH2ToH1 u ∈ scaledOutflowSpace c hs ∧
      scaledOutflowDerivative c hs u = 0 ∧
      (∀ v ∈ scaledOutflowSpace c hs, AP[c,hs,ε] (poissonH2ToH1 u) v =
        ⟪f, poissonVolumeValue v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq u) ≤ scaledOutflowPrimalBound ε s * ‖f‖ := by
  obtain ⟨u, hu, huN, hweak, hbound⟩ :=
    outflowPolynomialWind_primal_neumann (div_pos hε hs) (s • readL2 hs c f)
  refine ⟨push2 hs c u, ?_, ?_, ?_, ?_⟩
  · rw [energy_push2, push_mem_iff]
    exact hu
  · rw [derivative_push, huN, map_zero, smul_zero]
  · intro v hv
    have hv' : read1 hs c v ∈ K :=
      (push_mem_iff hs c _).1 ((push1_read1 hs c v).symm ▸ hv)
    calc
      _ = s * A[ε / s] (poissonH2ToH1 u) (read1 hs c v) := by
        rw [energy_push2, ← push1_read1 hs c v, form_push, read1_push1]
      _ = _ := by
        rw [hweak _ hv', ← load_push, push1_read1]
  · rw [hessian_push2, scaledOutflowPrimalBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_referenceLoad hs c f) ▸ hbound) (inv_nonneg.mpr hs.le)

private theorem robin_trace_push {s ε : ℝ} (hs : 0 < s) (c : V) (u : H[2,D])
    (h : ∀ᵐ x ∂(B).σ.restrict N,
      (ε / s) * rectangularOutletDerivative width_pos zero_lt_one u x +
      outflowPolynomialRobinProfile (x 1) *
        rectangularOutletTrace width_pos zero_lt_one (poissonH2ToH1 u) x = 0) :
    ∀ᵐ x ∂scaledOutflowArclength c hs N,
      ε * scaledOutflowDerivative c hs (push2 hs c u) x +
        scaledOutflowRobin c s x *
          scaledOutflowTrace c hs N (poissonH2ToH1 (push2 hs c u)) x = 0 := by
  rw [derivative_push, energy_push2, trace_push]
  filter_upwards [ae_surface_push hs c h,
    coe_surfacePushFun hs c N (rectangularOutletDerivative width_pos zero_lt_one u),
    coe_surfacePushFun hs c N (rectangularOutletTrace width_pos zero_lt_one (poissonH2ToH1 u)),
    coeFn_smul s⁻¹ (surfacePush hs c N (rectangularOutletDerivative width_pos zero_lt_one u))]
    with x hx hd ht hsm
  change surfacePush hs c N (rectangularOutletDerivative width_pos zero_lt_one u) x = _ at hd
  change surfacePush hs c N (rectangularOutletTrace width_pos zero_lt_one
    (poissonH2ToH1 u)) x = _ at ht
  have hp : outflowPolynomialRobinProfile (ref hs c x 1) = scaledOutflowRobin c s x := by
    rw [outflowPolynomialRobinProfile, ref_coord, scaledOutflowRobin]
  rw [hsm, Pi.smul_apply, smul_eq_mul, hd, ht]
  rw [← hp, ← mul_assoc, ← div_eq_mul_inv]
  exact hx

set_option maxHeartbeats 850000 in
-- Transport the transposed form and keep the physical Robin coefficient in the trace.
/-- Physical adjoint regularity with the variable Robin condition on the right outlet. -/
theorem scaledOutflowPolynomial_adjoint (c : V) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (f : poissonL2 P[c,hs]) :
    ∃ u : H[2,P[c,hs]], poissonH2ToH1 u ∈ scaledOutflowSpace c hs ∧
      (∀ v ∈ scaledOutflowSpace c hs, AP[c,hs,ε] v (poissonH2ToH1 u) =
        ⟪f, poissonVolumeValue v⟫_ℝ) ∧
      (∀ᵐ x ∂scaledOutflowArclength c hs N, ε * scaledOutflowDerivative c hs u x +
        scaledOutflowRobin c s x * scaledOutflowTrace c hs N (poissonH2ToH1 u) x = 0) ∧
      Real.sqrt (poissonHessianSq u) ≤ scaledOutflowAdjointBound ε s * ‖f‖ := by
  obtain ⟨m, a, hm, ha, hpos, hnormal, hsolve⟩ :=
    outflowPolynomialWind_adjoint_lift (div_pos hε hs)
  obtain ⟨z, hz, hzN, hu, hweak, hrobin, hbound⟩ := hsolve (s • readL2 hs c f)
  let u := mulConstOffCompactL hm z
  refine ⟨push2 hs c u, ?_, ?_, robin_trace_push hs c u hrobin, ?_⟩
  · rw [energy_push2, push_mem_iff]
    exact hu
  · intro v hv
    have hv' : read1 hs c v ∈ K :=
      (push_mem_iff hs c _).1 ((push1_read1 hs c v).symm ▸ hv)
    calc
      _ = s * A[ε / s] (read1 hs c v) (poissonH2ToH1 u) := by
        rw [energy_push2, ← push1_read1 hs c v, form_push, read1_push1]
      _ = _ := by
        rw [hweak _ hv', ← load_push, push1_read1]
  · rw [hessian_push2, scaledOutflowAdjointBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_referenceLoad hs c f) ▸ hbound) (inv_nonneg.mpr hs.le)

/-- The scalar physical convection–diffusion form has primal and adjoint Hessian
regularity on every translated member of this rectangle family. -/
theorem scaledOutflowPolynomial_hessian (c : V) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    GalerkinHessianRegularity (ContinuousLinearMap.toLinearMap₁₂ (AP[c,hs,ε]))
      (scaledOutflowSpace c hs) (scaledOutflowPrimalBound ε s)
      (scaledOutflowAdjointBound ε s) where
  primal f := by
    obtain ⟨u, hu, _, hweak, hb⟩ := scaledOutflowPolynomial_primal c hs hε f
    exact ⟨u, hu, hweak, hb⟩
  adjoint f := by
    obtain ⟨u, hu, hweak, _, hb⟩ := scaledOutflowPolynomial_adjoint c hs hε f
    exact ⟨u, hu, hweak, hb⟩

end

end ElmanSilvesterWathen.Chapter07
