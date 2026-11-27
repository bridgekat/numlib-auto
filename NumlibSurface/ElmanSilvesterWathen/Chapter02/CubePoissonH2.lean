/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubePoissonSineBasis

/-! # Full Dirichlet Poisson regularity on the physical unit cube -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Chapter01 Chapter07 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Topology

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "J" => (Fin 3 → ℕ)
local notation "H₂" => SobolevEuclidean 3 2 2 unitCube
local notation "H₁" => SobolevEuclidean 3 1 2 unitCube
local notation "μU" => volume.restrict (unitCube : Set V)
local notation "L₂" => poissonL2 unitCube
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)
local notation "energy" => toLowerOrderL ℝ B 2 unitCube volume (by decide : 1 ≤ 2)

private def flipped (a : Fin 3 → Bool) (d : Fin 3) : Fin 3 → Bool :=
  fun i => if i = d then !a i else a i

private theorem flipped_twice (a : Fin 3 → Bool) (d : Fin 3) :
    flipped (flipped a d) d = a := by
  funext i
  by_cases h : i = d <;> simp [flipped, h]

private def coefficient (a : Fin 3 → Bool) (d : Fin 3) (j : J) : ℝ :=
  axisModeDerivativeCoefficient (a d) (j d)

private theorem abs_coefficient (a : Fin 3 → Bool) (d : Fin 3) (j : J) :
    |coefficient a d j| = poissonSquareFrequency (j d) := by
  have h := zero_le_one.trans (poissonSquareFrequency_one_le (j d))
  cases he : a d <;> simp [coefficient, axisModeDerivativeCoefficient, he, abs_of_nonneg h]

private theorem coefficient_mul_flipped (a : Fin 3 → Bool) (d : Fin 3) (j : J) :
    coefficient a d j * coefficient (flipped a d) d j = -poissonSquareFrequency (j d) ^ 2 := by
  cases he : a d <;> simp [coefficient, flipped, axisModeDerivativeCoefficient, he, pow_two]

set_option maxHeartbeats 1300000 in
-- Evaluate the derivative of the tensor product in a Euclidean coordinate direction.
private theorem cubeMode_fderiv_single (a : Fin 3 → Bool) (j : J) (d : Fin 3) (x : V) :
    fderiv ℝ (cubeMode a j) x (EuclideanSpace.single d 1) =
      coefficient a d j * cubeMode (flipped a d) j x := by
  let f (i : Fin 3) (y : V) := poissonSquareAxisMode (a i) (j i) (y i)
  let g (i : Fin 3) := coefficient a i j * poissonSquareAxisMode (!a i) (j i) (x i)
  let D (i : Fin 3) : V →L[ℝ] ℝ := g i • EuclideanSpace.proj i
  have hd (i : Fin 3) : HasFDerivAt (f i) (D i) x := by
    have h := (poissonSquareAxisMode_hasDerivAt (a i) (j i) (x i)).hasFDerivAt.comp x
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt
    convert h using 1
    · rfl
    · ext v
      change g i * v i = v i * g i
      exact mul_comm _ _
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hd i)
  let e := EuclideanSpace.single d (1 : ℝ)
  have hD (i : Fin 3) : D i e = if i = d then g i else 0 := by
    change g i * e i = _
    by_cases h : i = d
    · subst i
      simp [e, EuclideanSpace.single]
    · simp [e, EuclideanSpace.single, h]
  have hf : cubeMode (flipped a d) j x = (∏ i ∈ Finset.univ.erase d, f i x) *
      poissonSquareAxisMode (!a d) (j d) (x d) := by
    unfold cubeMode
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ d)]
    have he : poissonSquareAxisMode (flipped a d d) (j d) (x d) =
        poissonSquareAxisMode (!a d) (j d) (x d) := by simp [flipped]
    rw [he]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [f, flipped, (Finset.mem_erase.1 hi).1]
  change fderiv ℝ (fun y => ∏ i, f i y) x e = _
  rw [h.fderiv, sum_apply, Finset.sum_eq_single d]
  · rw [smul_apply, hD, ite_eq_left rfl, hf]
    dsimp [g]
    ring
  · intro i _ hi
    rw [smul_apply, hD, ite_eq_right hi, smul_zero]
  · simp

private theorem cubeMode_hasWeakSingle (a : Fin 3 → Bool) (j : J) (d : Fin 3) :
    HasWeakIteratedLineDerivOn ![EuclideanSpace.single d (1 : ℝ)] (cubeMode a j)
      (coefficient a d j • cubeMode (flipped a d) j) unitCube volume := by
  have hf : ContDiffOn ℝ 1 (cubeMode a j) (unitCube : Set V) :=
    (cubeMode_contDiff (q := 1) a j).contDiffOn
  refine (hf.hasWeakIteratedLineDerivOn_single unitCube d).congr_ae
    (EventuallyEq.refl _ _) (Eventually.of_forall fun x => ?_)
  exact cubeMode_fderiv_single a j d x

private theorem sine_existsH2 (j : J) : ∃ u : H₂, fn u =ᵐ[μU] cubeMode (fun _ => false) j := by
  have hc : ContDiffOnClosure ℝ 2 (cubeMode (fun _ => false) j) (unitCube : Set V) :=
    (cubeMode_contDiff (q := 2) _ j).contDiffOn.contDiffOnClosure unitCube.isOpen
  exact (hc.memSobolevMultiIndex_of_isBounded_of_le unitCube (axisBox_isBounded _ _) 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex

private def sineH2 (j : J) : H₂ := (sine_existsH2 j).choose

private theorem sineH2_ae (j : J) : fn (sineH2 j) =ᵐ[μU] cubeMode (fun _ => false) j :=
  (sine_existsH2 j).choose_spec

private theorem cubeModeLp_smul_ae (a : Fin 3 → Bool) (j : J) (c : ℝ) :
    (⇑(c • cubeModeLp a j) : V → ℝ) =ᵐ[μU] c • cubeMode a j := by
  filter_upwards [Lp.coeFn_smul c (cubeModeLp a j), cubeModeLp_ae_eq a j] with x hc hx
  simp only [hc, Pi.smul_apply, hx]

private theorem sineH2_weakDeriv_second (α : MultiIndexLE (Fin 3) 2) (d e : Fin 3)
    (hα : α.val = Pi.single e 1 + Pi.single d 1) (j : J) :
    weakDeriv (sineH2 j) α =
      (coefficient (fun _ => false) e j * coefficient (flipped (fun _ => false) e) d j) •
        cubeModeLp (flipped (flipped (fun _ => false) e) d) j := by
  let a : Fin 3 → Bool := fun _ => false
  let b := flipped a e
  let c := coefficient a e j * coefficient b d j
  apply SobolevMultiIndex.weakDeriv_eq_of_hasWeakIteratedLineDerivOn _
    (sineH2_ae j)
  have h1 := cubeMode_hasWeakSingle a j e
  have h2 := (cubeMode_hasWeakSingle b j d).const_smul (coefficient a e j)
  simp only [smul_smul] at h2
  change HasWeakIteratedLineDerivOn ![EuclideanSpace.single d (1 : ℝ)]
    (coefficient a e j • cubeMode b j) (c • cubeMode (flipped b d) j) unitCube volume at h2
  have h3 := h1.cons h2
  have h4 := h3.of_perm (show
      (List.ofFn (Fin.cons (EuclideanSpace.single d (1 : ℝ))
        ![EuclideanSpace.single e 1])).Perm (List.ofFn (multiIndexTuple (B : Fin 3 → V) α.1)) by
    have ht : Fin.cons (EuclideanSpace.single d (1 : ℝ)) ![EuclideanSpace.single e 1] =
        ![EuclideanSpace.single d 1, EuclideanSpace.single e 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hα, ht]
    simpa only [EuclideanSpace.basisFun_toBasis_apply] using
      (multiIndexTuple_single_add_single_perm (B : Fin 3 → V) d e).symm)
  exact h4.congr_ae (EventuallyEq.refl _ _) (cubeModeLp_smul_ae _ _ _).symm

private theorem sineH2_weakDeriv_first (α : MultiIndexLE (Fin 3) 2) (d : Fin 3)
    (hα : α.val = Pi.single d 1) (j : J) :
    weakDeriv (sineH2 j) α =
      coefficient (fun _ => false) d j • cubeModeLp (flipped (fun _ => false) d) j := by
  apply SobolevMultiIndex.weakDeriv_eq_of_hasWeakIteratedLineDerivOn _ (sineH2_ae j)
  have h := (cubeMode_hasWeakSingle (fun _ => false) j d).of_perm (show
      (List.ofFn ![EuclideanSpace.single d (1 : ℝ)]).Perm
        (List.ofFn (multiIndexTuple (B : Fin 3 → V) α.1)) by
    rw [hα]
    simpa only [EuclideanSpace.basisFun_toBasis_apply] using
      (multiIndexTuple_single_perm (B : Fin 3 → V) d).symm)
  exact h.congr_ae (EventuallyEq.refl _ _) (cubeModeLp_smul_ae _ _ _).symm


/-- Dirichlet eigenvalue of a normalized cube sine mode. -/
def cubeEigenvalue (j : J) : ℝ := ∑ d, poissonSquareFrequency (j d) ^ 2

private theorem frequency_sq_le_eigenvalue (j : J) (d : Fin 3) :
    poissonSquareFrequency (j d) ^ 2 ≤ cubeEigenvalue j :=
  Finset.single_le_sum (fun i _ => sq_nonneg (poissonSquareFrequency (j i))) (Finset.mem_univ d)

private theorem cubeEigenvalue_one_le (j : J) : 1 ≤ cubeEigenvalue j := by
  have h := pow_le_pow_left₀ zero_le_one (poissonSquareFrequency_one_le (j 0)) 2
  exact (by simpa only [one_pow] using h : 1 ≤ poissonSquareFrequency (j 0) ^ 2).trans
    (frequency_sq_le_eigenvalue j 0)

private theorem abs_coefficient_le (a : Fin 3 → Bool) (d : Fin 3) (j : J) :
    |coefficient a d j| ≤ cubeEigenvalue j := by
  rw [abs_coefficient]
  have hf := poissonSquareFrequency_one_le (j d)
  have hsq : poissonSquareFrequency (j d) ≤ poissonSquareFrequency (j d) ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hf) (sub_nonneg.2 hf)]
  exact hsq.trans (frequency_sq_le_eigenvalue j d)

private theorem abs_coefficient_mul_le (a b : Fin 3 → Bool) (d e : Fin 3) (j : J) :
    |coefficient a d j * coefficient b e j| ≤ cubeEigenvalue j := by
  rw [abs_mul, abs_coefficient, abs_coefficient]
  nlinarith [frequency_sq_le_eigenvalue j d, frequency_sq_le_eigenvalue j e,
    sq_nonneg (poissonSquareFrequency (j d) - poissonSquareFrequency (j e))]

private theorem sineH2_weakDeriv (α : MultiIndexLE (Fin 3) 2) :
    ∃ a : Fin 3 → Bool, ∃ c : J → ℝ, (∀ j, |c j| ≤ cubeEigenvalue j) ∧
      ∀ j, weakDeriv (sineH2 j) α = c j • cubeModeLp a j := by
  by_cases hα : ∑ i, α.1 i = 2
  · obtain ⟨d, e, hdir⟩ := exists_eq_single_add_single_of_sum_eq_two hα
    exact ⟨flipped (flipped (fun _ => false) e) d,
      fun j => coefficient (fun _ => false) e j * coefficient (flipped (fun _ => false) e) d j,
      fun j => abs_coefficient_mul_le _ _ _ _ j, sineH2_weakDeriv_second α d e hdir⟩
  · have hle : ∑ i, α.1 i ≤ 1 := by have := α.property; omega
    let β : MultiIndexLE (Fin 3) 1 := ⟨α.1, hle⟩
    rcases MultiIndexLE.eq_zero_or_exists_eq_single β with h0 | ⟨d, hd⟩
    · have hα0 : α = 0 := Subtype.ext (congrArg (fun z : MultiIndexLE (Fin 3) 1 => z.val) h0)
      subst α
      refine ⟨fun _ => false, fun _ => 1, fun j => ?_, fun j => ?_⟩
      · simpa only [abs_one] using cubeEigenvalue_one_le j
      · rw [one_smul]
        apply Lp.ext
        exact (sineH2_ae j).trans (cubeModeLp_ae_eq (fun _ => false) j).symm
    · exact ⟨flipped (fun _ => false) d, coefficient (fun _ => false) d,
        fun j => abs_coefficient_le _ _ j,
        sineH2_weakDeriv_first α d (congrArg Subtype.val hd)⟩

private theorem inverse_derivative_hasSum (f : L₂) (α : MultiIndexLE (Fin 3) 2) :
    ∃ z : L₂, ‖z‖ ≤ ‖f‖ ∧
      HasSum (fun j => (cubeSineBasis.repr f j / cubeEigenvalue j) • weakDeriv (sineH2 j) α) z := by
  obtain ⟨a, k, hk, hd⟩ := sineH2_weakDeriv α
  let c := cubeSineBasis.repr f
  let e (j : J) := c j / cubeEigenvalue j * k j
  have he (j : J) : ‖e j‖ ≤ ‖c j‖ := by
    have hp : 0 < cubeEigenvalue j := zero_lt_one.trans_le (cubeEigenvalue_one_le j)
    change ‖c j / cubeEigenvalue j * k j‖ ≤ ‖c j‖
    rw [norm_mul, norm_div, Real.norm_eq_abs (k j), Real.norm_eq_abs (cubeEigenvalue j),
      abs_of_pos hp, div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (hk j) (norm_nonneg _)
  have hm : Memℓp e 2 := by
    apply memℓp_gen
    exact Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (norm_nonneg _) _)
      (fun j => Real.rpow_le_rpow (norm_nonneg _) (he j) ENNReal.toReal_nonneg)
      ((lp.memℓp c).summable (by norm_num))
  let d : lp (fun _ : J => ℝ) 2 := ⟨e, hm⟩
  let F := (orthonormal_cubeModeLp a).orthogonalFamily
  refine ⟨F.linearIsometry d, ?_, ?_⟩
  · rw [LinearIsometry.norm_map, ← cubeSineBasis.repr.norm_map f]
    exact lp.norm_mono (x := d) (y := c) (by norm_num) he
  · convert F.hasSum_linearIsometry d using 1
    funext j
    rw [hd, smul_smul]
    rfl

private theorem sineSeries_hasSum (f : L₂) :
    ∃ u : H₂, HasSum (fun j => (cubeSineBasis.repr f j / cubeEigenvalue j) • sineH2 j) u ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 3) 2)) * ‖f‖ := by
  classical
  let v (j : J) := (cubeSineBasis.repr f j / cubeEigenvalue j) • sineH2 j
  choose z hnorm hz using inverse_derivative_hasSum f
  let T := SobolevMultiIndexTuple ℝ (Fin 3) 2 2 unitCube volume
  have hcoord (α : MultiIndexLE (Fin 3) 2) : HasSum (fun j => weakDeriv (v j) α) (z α) := by
    simpa only [v, ← weakDerivL_apply, map_smul] using hz α
  have hprod : Tendsto (fun s : Finset J => fun α => weakDeriv (∑ j ∈ s, v j) α)
      atTop (𝓝 z) := by
    apply tendsto_pi_nhds.2
    intro α
    have hs := hcoord α
    change Tendsto (fun s : Finset J => ∑ j ∈ s, weakDeriv (v j) α)
      atTop (𝓝 (z α)) at hs
    convert hs using 1
    funext s
    exact map_sum (weakDerivL ℝ B 2 2 unitCube volume α) v s
  let w : T := WithLp.toLp 2 z
  have hw : Tendsto (fun s : Finset J => (∑ j ∈ s, v j).val) atTop (𝓝 w) :=
    (PiLp.continuous_toLp 2
      (fun _ : MultiIndexLE (Fin 3) 2 => L₂)).continuousAt.tendsto.comp hprod
  have hmem : w ∈ SobolevMultiIndex ℝ B 2 2 unitCube volume :=
    SobolevMultiIndex.isClosed.mem_of_tendsto hw (Eventually.of_forall fun s => (∑ j ∈ s, v j).prop)
  let u : H₂ := ⟨w, hmem⟩
  exact ⟨u, tendsto_subtype_rng.2 hw, norm_le_sqrt_card_mul_of_forall_norm_weakDeriv_le u hnorm⟩

private theorem sineH2_neg_laplacian (j : J) :
    -sobolevLaplacianL unitCube (sineH2 j) = cubeEigenvalue j • cubeSineBasis j := by
  have hd (i : Fin 3) : weakDeriv (sineH2 j) (MultiIndexLE.addSingle i (MultiIndexLE.single i)) =
      (-poissonSquareFrequency (j i) ^ 2) • cubeSineBasis j := by
    have h := sineH2_weakDeriv_second (MultiIndexLE.addSingle i (MultiIndexLE.single i)) i i rfl j
    rwa [flipped_twice, coefficient_mul_flipped, ← cubeSineBasis_apply] at h
  simp only [sobolevLaplacianL_apply, hd, ← Finset.sum_smul, ← Finset.sum_neg_distrib,
    neg_smul, neg_neg, cubeEigenvalue]

private theorem sine_zero_frontier (j : J) :
    EqOn (cubeMode (fun _ => false) j) 0 (frontier (unitCube : Set V)) := by
  intro x hx
  rw [frontier, unitCube.isOpen.interior_eq] at hx
  have hh : ¬ ∀ k : Fin 3, 0 < x k ∧ x k < 1 := fun h => hx.2 (mem_axisBox.2 h)
  obtain ⟨k, hk⟩ := not_forall.mp hh
  have hi := closure_axisBox_subset (fun _ => 0) (fun _ => 1) hx.1 k
  have he : x k = 0 ∨ x k = 1 := by
    rcases eq_or_lt_of_le hi.1 with hz | hz
    · exact Or.inl hz.symm
    · exact Or.inr (le_antisymm hi.2 (not_lt.1 (fun h => hk ⟨hz, h⟩)))
  unfold cubeMode
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  change poissonSquareAxisMode false (j k) (x k) = 0
  rw [poissonSquareAxisMode, ite_eq_right Bool.false_ne_true, sinUnitFun]
  rcases he with h0 | h1
  · rw [h0, mul_zero, Real.sin_zero, mul_zero]
  · rw [h1, mul_one, ← Nat.cast_one, ← Nat.cast_add, Real.sin_nat_mul_pi, mul_zero]

private theorem sineH2_trace (j : J) : cubeTraceD (energy (sineH2 j)) = 0 := by
  have h := SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top (energy (sineH2 j)) (sineH2_ae j)
    (cubeMode_contDiff (q := 0) _ j).continuous.continuousOn (sine_zero_frontier j)
  have hm : energy (sineH2 j) ∈ cubeTraceD.ker := cubeTraceD_ker.symm ▸ h
  exact hm

/-- Homogeneous physical Dirichlet Poisson on the unit cube satisfies
ESW Definition 1.9 for every physical $L^2$ source. -/
theorem cube_dirichletH2 : definition_1_9 cubeTraceD cubeTraceN := by
  let C := Real.sqrt (Fintype.card (MultiIndexLE (Fin 3) 2))
  have hC : 0 < C := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨u, hu, hbound⟩ := sineSeries_hasSum f
  have hΔ : -sobolevLaplacianL unitCube u = f := by
    apply HasSum.unique (hu.mapL (-sobolevLaplacianL unitCube))
    have ht (j : J) : (-sobolevLaplacianL unitCube)
        ((cubeSineBasis.repr f j / cubeEigenvalue j) • sineH2 j) =
        cubeSineBasis.repr f j • cubeSineBasis j := by
      rw [map_smul, neg_apply, sineH2_neg_laplacian, smul_smul,
        div_mul_cancel₀]
      exact (zero_lt_one.trans_le (cubeEigenvalue_one_le j)).ne'
    simpa only [ht] using cubeSineBasis.hasSum_repr f
  let tr := cubeTraceD.comp energy
  have htr : tr u = 0 := by
    apply HasSum.unique (hu.mapL tr)
    have ht (j : J) : tr ((cubeSineBasis.repr f j / cubeEigenvalue j) • sineH2 j) = 0 := by
      rw [map_smul]
      change _ • cubeTraceD (energy (sineH2 j)) = _
      rw [sineH2_trace, smul_zero]
    simpa only [ht] using (hasSum_zero : HasSum (fun _ : J => (0 : Lp ℝ 2 cubeBoundaryData.σ)) 0)
  refine ⟨u, ⟨htr, fun v => ?_⟩, hbound⟩
  have hv : v.val ∈ SobolevEuclideanZero 3 1 2 unitCube := cubeTraceD_ker ▸ v.property
  rw [poissonWeakLoad_apply, inner_zero_left, add_zero]
  rw [Elliptic.dirichletForm_eq_load_neg_sobolevLaplacianL u (EventuallyEq.refl _ _) _ hv, hΔ]

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
