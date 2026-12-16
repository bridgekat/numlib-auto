/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.StabilityDegree
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.CoerciveProjection

/-!
# Direction-dependent critical-cone metrics
-/

open ConvexAnalysis Metric Set Topology

namespace AffineVI

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : PointedCone ℝ E} {A : E →ₗ[ℝ] E} {P : E → E} {G : ι → E →ₗ[ℝ] E}

/-- The normal-map directional model assembled from a field derivative and
a directional projection. -/
def directionalNormalModel (A : E →ₗ[ℝ] E) (P : E → E) (v : E) : E :=
  A (P v) + v - P v

omit [FiniteDimensional ℝ E] in
private theorem isVariationalInequalitySolution_zero_iff
    {F : E → E} {x d : E} {K : Set E} :
    IsVariationalInequalitySolution F 0 d K x ↔
      x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (F x - d) (y - x) := by
  simp only [IsVariationalInequalitySolution, Pi.zero_apply, add_zero, sub_zero,
    inner_sub_left, sub_nonneg]

omit [FiniteDimensional ℝ E] in
private theorem hom_vi_eq_zero_of_isRZero (hcl : IsClosed (C : Set E))
    {B : E →ₗ[ℝ] E} (hR : IsRZero (C : Set E) B) {x : E}
    (hx : IsVariationalInequalitySolution B 0 0 (C : Set E) x) : x = 0 := by
  have hx' : x ∈ kernel (C : Set E) B := by
    simpa only [kernel, rayDirections_coe_pointedCone C hcl, mem_ofPred_eq] using hx
  rw [hR] at hx'
  exact mem_singleton_iff.mp hx'

/-- A weighted projection yields the factorization of the directional
normal map through the change of normal coordinates for its metric.
The relation between Hessian corrections is `B = A + G - I`. -/
theorem directionalNormalModel_eq_normalMap_comp (hcl : IsClosed (C : Set E))
    {M : E →ₗ[ℝ] E} {v : E} (hP : IsVariationalInequalitySolution M 0 v (C : Set E) (P v)) :
    directionalNormalModel A P v =
      variationalInequalityNormalMap (C : Set E)
        ((A + M - 1 : E →ₗ[ℝ] E) : E → E) (P v - M (P v) + v) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let w := P v - M (P v) + v
  have hpK := hP.1
  have hp : bestApprox (C : Set E) w = P v := by
    apply (bestApprox_eq_iff ⟨0, C.zero_mem⟩ hcl (C : ConvexCone ℝ E).convex).mpr
    refine ⟨hpK, fun y hy => ?_⟩
    have h := (isVariationalInequalitySolution_zero_iff.mp hP).2 y hy
    have he : w - P v = -(M (P v) - v) := by dsimp only [w]; abel
    rw [he, inner_neg_left]
    exact neg_nonpos.mpr h
  change _ = (A + M - 1) (bestApprox (C : Set E) w) + w - bestApprox (C : Set E) w
  rw [hp]
  simp only [directionalNormalModel, w, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply]
  abel

omit [FiniteDimensional ℝ E] in
private theorem weighted_normal_homotopy_zero (hcl : IsClosed (C : Set E))
    {M : E →ₗ[ℝ] E} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) {v : E}
    (hP : IsVariationalInequalitySolution M 0 v (C : Set E) (P v))
    (hR : IsRZero (C : Set E) (A + M - 1 + (t / s) • M))
    (he : s • directionalNormalModel A P v + t • v = 0) : v = 0 := by
  let u := P v
  let B := A + M - 1 + (t / s) • M
  have hPu := isVariationalInequalitySolution_zero_iff.mp hP
  have hc : s • B u = (s + t) • (M u - v) := by
    have hdiv : s * (t / s) = t := mul_div_cancel₀ _ hs.ne'
    simp only [B, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hdiv, add_smul]
    change s • (A u + v - u) + t • v = 0 at he
    have hcancel : s • A u - s • u = -(s • v + t • v) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = s • (A u + v - u) + t • v := by simp only [smul_add, smul_sub]; abel
        _ = 0 := he
    calc
      _ = (s • A u - s • u) + (s • M u + t • M u) := by abel
      _ = _ := by rw [hcancel]; abel
  have hstu : 0 ≤ s + t := add_nonneg hs.le ht
  have hvI : IsVariationalInequalitySolution B 0 0 (C : Set E) u := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hPu.1, fun y hy => ?_⟩
    have h := congrArg (fun w : E => inner ℝ w (y - u)) hc
    simp only [real_inner_smul_left] at h
    exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg hstu (hPu.2 y hy)) hs
  have hu : u = 0 := hom_vi_eq_zero_of_isRZero hcl hR hvI
  have hzero : (s + t) • v = 0 := by
    change s • (A u + v - u) + t • v = 0 at he
    simpa only [hu, map_zero, zero_add, sub_zero, add_smul] using he
  exact (smul_eq_zero.mp hzero).resolve_left (add_pos_of_pos_of_nonneg hs ht).ne'

omit [FiniteDimensional ℝ E] in
/-- The homotopy from the directional normal model to identity has trivial
kernel if each direction admits a loaded metric with the needed regularization. -/
theorem directionalNormalModel_homotopy_zero_iff (hcl : IsClosed (C : Set E))
    (hp0 : P 0 = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hpos : 0 < s + t)
    (hRep : ∀ v, ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
      IsRZero (C : Set E) (A + G i - 1 + (t / s) • G i)) (v : E) :
    s • directionalNormalModel A P v + t • v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    rcases hs.eq_or_lt with he | hp
    · subst s
      simp only [zero_add] at hpos
      simp only [zero_smul, zero_add] at hv
      exact (smul_eq_zero.mp hv).resolve_left hpos.ne'
    · obtain ⟨i, hP, hR⟩ := hRep v
      exact weighted_normal_homotopy_zero hcl hp ht hP hR hv
  · rintro rfl
    simp [directionalNormalModel, hp0]

/-- If a direction-dependent loaded metric with trivial regularized kernel
exists at each homotopy parameter, the translated directional model has
a unique zero and index one. -/
theorem directionalNormalModel_index_eq_one (d : BrouwerDegree E) (hcl : IsClosed (C : Set E))
    (hp0 : P 0 = 0) (hPc : Continuous P)
    (hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ i,
      IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
      IsRZero (C : Set E) (A + G i - 1 + τ • G i)) (a : E) :
    (∀ v, directionalNormalModel A P v = 0 ↔ v = 0) ∧
      d.index (fun y => directionalNormalModel A P (y - a)) a = 1 := by
  let Γ := directionalNormalModel A P
  have hΓ : Continuous Γ :=
    ((A.continuous_of_finiteDimensional.comp hPc).add continuous_id).sub hPc
  let H (p : ℝ × E) := p.1 • Γ (p.2 - a) + (1 - p.1) • (p.2 - a)
  have hz : Continuous (fun p : ℝ × E => p.2 - a) := continuous_snd.sub continuous_const
  have hH : Continuous H :=
    (continuous_fst.smul (hΓ.comp hz)).add ((continuous_const.sub continuous_fst).smul hz)
  have h (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : E) : H (s, y) = 0 ↔ y = a := by
    have ht : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hpos : 0 < s + (1 - s) := by linarith
    rw [show H (s, y) = s • Γ (y - a) + (1 - s) • (y - a) from rfl]
    rw [directionalNormalModel_homotopy_zero_iff hcl hp0 hs.1 ht hpos
      (hRep _ (div_nonneg ht hs.1)), sub_eq_zero]
  have hI := (d.isolatingNeighborhood_and_index_eq_one_of_homotopy (U := ball a 1)
    isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hH.continuousOn
    (fun s hs y _ => h s hs y) (fun y => by simp [H])).2
  refine ⟨fun v => ?_, by simpa [H, Γ] using hI⟩
  have he := h 1 (by simp) (v + a)
  simpa [H, Γ] using he

omit [FiniteDimensional ℝ E] in
/-- A strictly positive radial form on a cone has trivial affine VI kernel. -/
theorem isRZero_of_inner_apply_pos (hcl : IsClosed (C : Set E)) {B : E →ₗ[ℝ] E}
    (hpos : ∀ v ∈ (C : Set E), v ≠ 0 → 0 < inner ℝ (B v) v) :
    IsRZero (C : Set E) B := by
  ext v
  simp only [kernel, rayDirections_coe_pointedCone C hcl, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨hvC, hv⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hv
    have hh := hv 0 C.zero_mem
    simp only [zero_sub, inner_neg_right, neg_nonneg] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (hpos v hvC hn)
  · rintro rfl
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨C.zero_mem, fun y _ => by simp⟩

omit [FiniteDimensional ℝ E] in
/-- Adding a positive multiple of a coercive metric to a copositive map
gives a conic affine VI with trivial kernel. -/
theorem isRZero_add_pos_smul_of_isCopositiveOn (hcl : IsClosed (C : Set E))
    {B M : E →ₗ[ℝ] E} (hB : B.IsCopositiveOn (C : Set E)) (hM : M.IsCoercive)
    {t : ℝ} (ht : 0 < t) : IsRZero (C : Set E) (B + t • M) := by
  apply isRZero_of_inner_apply_pos hcl
  intro v hv hn
  have hMv : 0 < inner ℝ (M v) v := hM.inner_self_pos hn
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left] using
    add_pos_of_nonneg_of_pos (hB v hv) (mul_pos ht hMv)

omit [FiniteDimensional ℝ E] in
/-- For copositive critical maps, translated identity is a nonvanishing
companion for the translated directional normal model. -/
theorem directionalNormalModel_hasNonvanishingAt (d : BrouwerDegree E)
    (hcl : IsClosed (C : Set E)) (hp0 : P 0 = 0)
    (hRep : ∀ v, ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v))
    (hG : ∀ i, (G i).IsCoercive) (hcop : ∀ i, (A + G i - 1).IsCopositiveOn (C : Set E))
    (a : E) : d.HasNonvanishingAt univ (fun y => directionalNormalModel A P (y - a)) a := by
  have hI : d.index (fun y => y - a) a = 1 := by
    exact (d.isolatingNeighborhood_and_index_eq_one_of_homotopy (U := ball a 1)
      isOpen_ball isBounded_ball (mem_ball_self zero_lt_one)
      ((continuous_snd.sub continuous_const).continuousOn :
        ContinuousOn (fun p : ℝ × E => p.2 - a) (Icc 0 1 ×ˢ closure (ball a 1)))
      (fun _ _ _ _ => sub_eq_zero) (fun _ => rfl)).2
  refine ⟨fun y => y - a, (continuous_id.sub continuous_const).continuousOn,
    by rw [hI]; exact one_ne_zero, fun t ht y _ => ?_⟩
  rcases ht.eq_or_lt with he | ht'
  · subst t
    simp only [zero_smul, add_zero, sub_eq_zero]
  · have h (v : E) : ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
        IsRZero (C : Set E) (A + G i - 1 + (1 / t) • G i) := by
      obtain ⟨i, hi⟩ := hRep v
      exact ⟨i, hi, isRZero_add_pos_smul_of_isCopositiveOn hcl (hcop i) (hG i)
        (one_div_pos.mpr ht')⟩
    simpa only [one_smul, add_comm (y - a), sub_eq_zero] using
      directionalNormalModel_homotopy_zero_iff hcl hp0 ht zero_le_one (by positivity) h (y - a)

omit [FiniteDimensional ℝ E] in
/-- If every metric represents the loaded projection in every direction,
the model has trivial kernel exactly when each critical map is an $R_0$ pair. -/
theorem directionalNormalModel_zero_iff_isRZero [Nonempty ι]
    (hcl : IsClosed (C : Set E)) (hp0 : P 0 = 0)
    (hG : ∀ i, (G i).IsCoercive)
    (hRep : ∀ i v, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v)) :
    (∀ v, directionalNormalModel A P v = 0 ↔ v = 0) ↔
      ∀ i, IsRZero (C : Set E) (A + G i - 1) := by
  constructor
  · intro h i
    ext u
    simp only [kernel, rayDirections_coe_pointedCone C hcl, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hu
      let v := u - A u
      obtain ⟨huC, hus⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
      have hL : IsVariationalInequalitySolution (G i) 0 v (C : Set E) u := by
        apply isVariationalInequalitySolution_zero_iff.mpr
        refine ⟨huC, fun y hy => ?_⟩
        have he : G i u - v = (A + G i - 1) u := by
          simp only [v, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply]
          abel
        rw [he]
        exact hus y hy
      obtain ⟨c, hc, hAc⟩ := hG i
      have hPv := IsVariationalInequalitySolution.unique hc hAc.isStronglyMonotoneWith
        (hRep i v) hL
      have hv : directionalNormalModel A P v = 0 := by
        rw [directionalNormalModel, hPv]
        dsimp only [v]
        abel
      exact hPv.symm.trans (((h v).mp hv) ▸ hp0)
    · rintro rfl
      exact isVariationalInequalitySolution_zero_zero_iff.mpr
        ⟨C.zero_mem, fun y _ => by simp⟩
  · intro h v
    have hL (w : E) : ∃ i, IsVariationalInequalitySolution (G i) 0 w (C : Set E) (P w) ∧
        IsRZero (C : Set E) (A + G i - 1 + (0 / 1 : ℝ) • G i) := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i, hRep i w, by simpa using h i⟩
    simpa only [one_smul, zero_smul, add_zero] using
      directionalNormalModel_homotopy_zero_iff hcl hp0 zero_le_one le_rfl (by norm_num) hL v

end AffineVI
