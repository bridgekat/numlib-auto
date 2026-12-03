/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.Potential
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic potentials on an orthant times a Hilbert space
-/

open Set Bornology Metric Filter InnerProductSpace Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace Topology

namespace InteriorPoint

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => WithLp 2 (V × W)

/-- The closed target for a logarithmic potential with a constrained block
and a free block. -/
def orthantLogTarget (ι W : Type*) : Set (WithLp 2 (EuclideanSpace ℝ ι × W)) :=
  {u | ∀ i, 0 ≤ u.fst i}

local notation "S" => orthantLogTarget ι W

omit [Fintype ι] [InnerProductSpace ℝ W] in
/-- The logarithmic potential target is closed. -/
theorem isClosed_orthantLogTarget [Finite ι] : IsClosed S := by
  let := Fintype.ofFinite ι
  change IsClosed (WithLp.fst ⁻¹' nonnegOrthant ι : Set E)
  exact isClosed_nonnegOrthant.preimage (WithLp.continuous_fst 2 V W)

omit [Fintype ι] [InnerProductSpace ℝ W] in
/-- The constrained coordinates are positive precisely in the target interior. -/
theorem mem_interior_orthantLogTarget_iff [Finite ι] {u : E} :
    u ∈ interior S ↔ ∀ i, 0 < u.fst i := by
  let := Fintype.ofFinite ι
  let e := WithLp.homeomorphProd 2 V W
  have hS : S = e ⁻¹' target ι W := by
    ext p
    change (∀ i, 0 ≤ p.fst i) ↔ p.fst ∈ nonnegOrthant ι ∧ p.snd ∈ univ
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [hS, ← e.preimage_interior]
  exact mem_interior_target_iff

/-- The logarithmic potential with norm coefficient `ζ`. -/
noncomputable def orthantLogPotential (ζ : ℝ) (u : E) : ℝ :=
  ζ * Real.log (‖u‖ ^ 2) - ∑ i, Real.log (u.fst i)

/-- The standard centering direction of the logarithmic potential. -/
noncomputable def orthantCenter (ι W : Type*) [Zero W] : WithLp 2 (EuclideanSpace ℝ ι × W) :=
  WithLp.toLp 2 (WithLp.toLp 2 fun _ => 1, 0)

private noncomputable def orthantCoordinate (i : ι) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (WithLp.fstL 2 ℝ V W)

omit [Fintype ι] [InnerProductSpace ℝ W] in
private theorem ne_zero_of_mem_interior_orthantLogTarget [Finite ι] [Nonempty ι] {u : E}
    (hu : u ∈ interior S) : u ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro he
  have hi := mem_interior_orthantLogTarget_iff.mp hu i
  rw [he] at hi
  exact lt_irrefl 0 hi

/-- The product-domain logarithmic potential is continuously differentiable
where its constrained coordinates are positive. -/
theorem contDiffOn_orthantLogPotential [Nonempty ι] (ζ : ℝ) :
    ContDiffOn ℝ 1 (orthantLogPotential (ι := ι) (W := W) ζ) (interior S) := by
  have hf : ContDiff ℝ 1 (fun u : E => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  have hz (u : E) (hu : u ∈ interior S) : ‖u‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (ne_zero_of_mem_interior_orthantLogTarget hu))
  refine (contDiffOn_const.mul (hf.contDiffOn.log hz)).sub (ContDiffOn.sum fun i _ => ?_)
  exact (orthantCoordinate (W := W) i).contDiff.contDiffOn.log
    (fun u hu => (mem_interior_orthantLogTarget_iff.mp hu i).ne')

/-- The derivative of the potential in an arbitrary direction. -/
theorem fderiv_orthantLogPotential_apply [Nonempty ι] (ζ : ℝ) {u : E}
    (hu : u ∈ interior S) (d : E) :
    fderiv ℝ (orthantLogPotential ζ) u d =
      (2 * ζ / ‖u‖ ^ 2) * ⟪u, d⟫ - ∑ i, d.fst i / u.fst i := by
  have hne : ‖u‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (ne_zero_of_mem_interior_orthantLogTarget hu))
  have hd := (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.log hne).const_mul ζ).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((orthantCoordinate (W := W) i).hasFDerivAt (x := u)).log
        (show (orthantCoordinate i) u ≠ 0 from (mem_interior_orthantLogTarget_iff.mp hu i).ne'))
  change HasFDerivAt (orthantLogPotential ζ) _ u at hd
  rw [hd.fderiv]
  simp only [sub_apply, smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    change (u.fst i)⁻¹ * d.fst i = d.fst i / u.fst i
    rw [div_eq_mul_inv, mul_comm]

/-- The radial derivative is constant throughout the target interior. -/
theorem fderiv_orthantLogPotential_radial [Nonempty ι] (ζ : ℝ) {u : E}
    (hu : u ∈ interior S) :
    fderiv ℝ (orthantLogPotential ζ) u u = 2 * ζ - Fintype.card ι := by
  rw [fderiv_orthantLogPotential_apply ζ hu, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (ne_zero_of_mem_interior_orthantLogTarget hu)))]
  congr 1
  simp only [div_self (mem_interior_orthantLogTarget_iff.mp hu _).ne',
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem orthantCenter_pairing (u : E) :
    ⟪orthantCenter ι W, u⟫ = ∑ i, u.fst i := by
  rw [WithLp.prod_inner_apply]
  change ⟪(WithLp.toLp 2 (fun _ : ι => 1) : V), u.fst⟫ + ⟪(0 : W), u.snd⟫ = _
  rw [inner_zero_left, add_zero, inner_eq_sum_coordProduct]
  exact Finset.sum_congr rfl fun i _ => one_mul _

/-- The standard centering direction satisfies the potential descent
condition with maximal centering parameter one. -/
theorem orthantLogPotential_centering_bound [Nonempty ι] {ζ : ℝ} (hζ : 0 ≤ ζ)
    {u : E} (hu : u ∈ interior S) :
    ⟪orthantCenter ι W, u⟫ * fderiv ℝ (orthantLogPotential ζ) u (orthantCenter ι W) ≤
      ‖orthantCenter ι W‖ ^ 2 * fderiv ℝ (orthantLogPotential ζ) u u := by
  let n : ℝ := Fintype.card ι
  let s := ∑ i, u.fst i
  let t := ∑ i, 1 / u.fst i
  have hp := mem_interior_orthantLogTarget_iff.mp hu
  have hs : 0 < s := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (ne_zero_of_mem_interior_orthantLogTarget hu))
  have hnorm : ‖orthantCenter ι W‖ ^ 2 = n := by
    rw [← real_inner_self_eq_norm_sq, orthantCenter_pairing]
    simp [n, orthantCenter]
  have hs2 : s ^ 2 ≤ n * ‖u‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => u.fst i)
    have hnorm' : ∑ i, u.fst i ^ 2 = ‖u.fst‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_coordProduct]
      simp only [pow_two]
    have hcs' : s ^ 2 ≤ n * ‖u.fst‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hnorm', s, n] using hcs
    exact hcs'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ u) 2) (Nat.cast_nonneg _))
  have ht : n ^ 2 ≤ s * t := by
    have hh := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i _ => hp i)
    apply (div_le_iff₀ hs).mp at hh
    simpa only [s, t, n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      one_pow, mul_comm] using hh
  rw [fderiv_orthantLogPotential_apply ζ hu, fderiv_orthantLogPotential_radial ζ hu,
    orthantCenter_pairing, hnorm, real_inner_comm (orthantCenter ι W) u, orthantCenter_pairing]
  change s * ((2 * ζ / ‖u‖ ^ 2) * s - t) ≤ n * (2 * ζ - n)
  have hscaled := mul_le_mul_of_nonneg_right hs2 (div_nonneg (by positivity) hu2.le :
    0 ≤ 2 * ζ / ‖u‖ ^ 2)
  have hreduce : n * ‖u‖ ^ 2 * (2 * ζ / ‖u‖ ^ 2) = n * (2 * ζ) := by
    field_simp [(norm_pos_iff.mpr (ne_zero_of_mem_interior_orthantLogTarget hu)).ne']
  rw [hreduce] at hscaled
  linarith only [hscaled, ht]

omit [InnerProductSpace ℝ W] in
private theorem norm_le_of_mem_clipped_orthantLogPotential [Nonempty ι]
    {ζ : ℝ} (hζ : (Fintype.card ι : ℝ) < 2 * ζ) {ε γ : ℝ} {u : E}
    (hu : u ∈ clippedPotentialSublevel S (orthantLogPotential ζ) ε γ) :
    ‖u‖ ≤ Real.exp (γ / (2 * ζ - Fintype.card ι)) := by
  have hp := mem_interior_orthantLogTarget_iff.mp hu.1
  have hlog (i : ι) : Real.log (u.fst i) ≤ Real.log ‖u‖ :=
    Real.log_le_log (hp i)
      ((le_abs_self _).trans ((PiLp.norm_apply_le _ i).trans (WithLp.norm_fst_le _ u)))
  have hsum : ∑ i, Real.log (u.fst i) ≤ (Fintype.card ι : ℝ) * Real.log ‖u‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr
    (ne_zero_of_mem_interior_orthantLogTarget hu.1))).mp
  apply (le_div_iff₀ (sub_pos.mpr hζ)).mpr
  have hpot := hu.2.1
  simp only [orthantLogPotential, Real.log_pow, Nat.cast_ofNat] at hpot
  linarith only [hsum, hpot]

omit [InnerProductSpace ℝ W] in
/-- Every norm-clipped sublevel bounds the constrained coordinates
uniformly away from zero. -/
theorem exists_pos_lower_coordinate_clipped_orthantLogPotential [Nonempty ι]
    {ζ : ℝ} (hζ : (Fintype.card ι : ℝ) < 2 * ζ) {ε : ℝ} (hε : 0 < ε) (γ : ℝ) :
    ∃ m > (0 : ℝ), ∀ u ∈ clippedPotentialSublevel S (orthantLogPotential ζ) ε γ,
      ∀ i, m ≤ u.fst i := by
  classical
  let B := max 1 (Real.exp (γ / (2 * ζ - Fintype.card ι)))
  let k := 2 * ζ * Real.log ε - γ - (Fintype.card ι : ℝ) * Real.log B
  refine ⟨Real.exp k, Real.exp_pos _, fun u hu i => ?_⟩
  have hp := mem_interior_orthantLogTarget_iff.mp hu.1
  apply (Real.le_log_iff_exp_le (hp i)).mp
  have hB : 0 ≤ Real.log B := Real.log_nonneg (le_max_left _ _)
  have hζ' : 0 ≤ 2 * ζ := (Nat.cast_nonneg (n := Fintype.card ι)).trans hζ.le
  have hlog (j : ι) : Real.log (u.fst j) ≤ Real.log B :=
    Real.log_le_log (hp j) ((le_abs_self _).trans
      ((PiLp.norm_apply_le _ j).trans ((WithLp.norm_fst_le _ u).trans
        ((norm_le_of_mem_clipped_orthantLogPotential hζ hu).trans (le_max_right _ _)))))
  have hsum : ∑ j ∈ Finset.univ.erase i, Real.log (u.fst j) ≤
      (Fintype.card ι : ℝ) * Real.log B := by
    refine (Finset.sum_le_sum fun j _ => hlog j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hB
  have he := Finset.sum_erase_add (s := Finset.univ) (fun j => Real.log (u.fst j))
    (Finset.mem_univ i)
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_log hε hu.2.2) hζ'
  have hpot := hu.2.1
  simp only [orthantLogPotential, Real.log_pow, Nat.cast_ofNat] at hpot
  dsimp [k]
  linarith only [hsum, he, hh, hpot]

/-- The logarithmic potential diverges at infinity and at each nonzero
boundary limit if its norm coefficient exceeds half the number of
constrained coordinates. -/
theorem potentialCoerciveAwayFromZero_orthantLogPotential [Nonempty ι] [FiniteDimensional ℝ W]
    {ζ : ℝ} (hζ : (Fintype.card ι : ℝ) < 2 * ζ) :
    PotentialCoerciveAwayFromZero S (orthantLogPotential ζ) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℝ (V × W)).toLinearMap (WithLp.linearEquiv 2 ℝ (V × W)).injective
  apply (potentialCoerciveAwayFromZero_iff_isCompact_clippedPotentialSublevel
    isClosed_orthantLogTarget (contDiffOn_orthantLogPotential ζ).continuousOn).mpr
  intro γ ε hε
  refine isCompact_iff_isClosed_bounded.mpr ⟨?_,
    isBounded_iff_forall_norm_le.mpr
      ⟨_, fun u hu => norm_le_of_mem_clipped_orthantLogPotential hζ hu⟩⟩
  obtain ⟨m, hm, hlower⟩ := exists_pos_lower_coordinate_clipped_orthantLogPotential
    (W := W) hζ hε γ
  rw [← isSeqClosed_iff_isClosed]
  intro u v hu ht
  have hvpos (i : ι) : 0 < v.fst i := hm.trans_le
    (ge_of_tendsto' (((orthantCoordinate (W := W) i).continuous.tendsto v).comp ht)
      (fun j => hlower _ (hu j) i))
  have hv := mem_interior_orthantLogTarget_iff.mpr hvpos
  have hp := (((contDiffOn_orthantLogPotential ζ).continuousOn v hv).continuousAt
    (isOpen_interior.mem_nhds hv)).tendsto.comp ht
  exact ⟨hv, le_of_tendsto' hp (fun k => (hu k).2.1),
    ge_of_tendsto' ht.norm (fun k => (hu k).2.2)⟩

end InteriorPoint
