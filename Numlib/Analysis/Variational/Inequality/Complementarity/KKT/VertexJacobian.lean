/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeister
import Numlib.Analysis.Calculus.Deriv.Slope

/-!
# Vertex Jacobians of the Fischer–Burmeister KKT reformulation
-/

open Filter Numlib.Optimization Set Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

variable {G : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ κ}
  {H : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ (κ ⊕ ι)}

/-- Assemble the free rows and the weighted multiplier and slack derivative rows. -/
noncomputable def weightedJacobian (G : X → U) (H : X → V) (x : X) (w : ι → ℝ × ℝ) :
    X →L[ℝ] X :=
  Newton.assembleLinearRows (Sum.elim
    (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i => (fischerBurmeisterLinear (w i)).comp
      ((EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H x)))))

/-- At each vanishing pair choose one of the two endpoint derivative rows. -/
noncomputable def selectWeights (H : X → V) (x : X) (S : Set ι) (i : ι) : ℝ × ℝ := by
  classical
  exact if mixedResidualCoordinate H i x = 0 then
    if i ∈ S then (0, -1) else (-1, 0)
  else fischerBurmeisterWeights (mixedResidualCoordinate H i x)

/-- Change only the constrained multiplier coordinates. -/
noncomputable def replaceMultipliers (x : X) (l : ι → ℝ) : X :=
  WithLp.toLp 2 (Sum.elim (fun i => x (Sum.inl i)) l)

private theorem weightedJacobian_continuous (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    Continuous (fun z : X × (ι → ℝ × ℝ) => weightedJacobian G H z.1 z.2) := by
  let L : ((κ ⊕ ι) → X →L[ℝ] ℝ) →ₗ[ℝ] (X →L[ℝ] X) :=
    { toFun := Newton.assembleLinearRows
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro v
        ext i
        rfl
      map_smul' := fun t A => by
        apply ContinuousLinearMap.ext
        intro v
        ext i
        rfl }
  rcases (show Continuous L from L.continuous_of_finiteDimensional) with hL
  apply hL.comp
  apply continuous_pi
  rintro (i | i)
  · exact continuous_const.clm_comp ((hG.continuous_fderiv one_ne_zero).comp continuous_fst)
  · have hw : Continuous fun z : X × (ι → ℝ × ℝ) => z.2 i :=
      (continuous_apply i).comp continuous_snd
    have hF : Continuous fischerBurmeisterLinear := by
      unfold fischerBurmeisterLinear
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    let M : ((X →L[ℝ] ℝ) × (X →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] (X →L[ℝ] (ℝ × ℝ)) :=
      ContinuousLinearMap.prodₗᵢ ℝ
    have hPair : Continuous fun z : X × (ι → ℝ × ℝ) =>
        (EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H z.1)) :=
      M.continuous.comp (continuous_const.prodMk
        (continuous_const.clm_comp ((hH.continuous_fderiv one_ne_zero).comp continuous_fst)))
    exact (hF.comp hw).clm_comp hPair

private theorem fderiv_eq_weightedJacobian (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (h : ∀ i, mixedResidualCoordinate H i x ≠ 0) :
    HasFDerivAt (mixedFischerBurmeisterResidual G H)
      (weightedJacobian G H x (fun i => fischerBurmeisterWeights (mixedResidualCoordinate H i x)))
      x := by
  let p : (κ ⊕ ι → ℝ) ≃L[ℝ] X := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ ι => ℝ)).symm
  let A : (κ ⊕ ι) → (X →L[ℝ] ℝ) := Sum.elim
    (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i =>
      (fischerBurmeisterLinear (fischerBurmeisterWeights (mixedResidualCoordinate H i x))).comp
        ((EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H x))))
  have hrows (j : κ ⊕ ι) :
      HasFDerivAt (fun z => mixedFischerBurmeisterResidual G H z j) (A j) x := by
    rcases j with i | i
    · exact (EuclideanSpace.proj i).hasFDerivAt.comp x (hG.differentiable one_ne_zero x).hasFDerivAt
    · exact (hasFDerivAt_fischerBurmeister (h i)).comp x
        (hasFDerivAt_mixedResidualCoordinate (hH.differentiable one_ne_zero x) i)
  have hd := hasFDerivAt_pi.mpr hrows
  exact p.toContinuousLinearMap.hasFDerivAt.comp x hd

private theorem selectedWeight_limiting_of_seq (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    {q : ℕ → X} (hq : Tendsto q atTop (𝓝 x)) {w : ι → ℝ × ℝ}
    (hn : ∀ᶠ n in atTop, ∀ i, mixedResidualCoordinate H i (q n) ≠ 0)
    (hw : ∀ i, Tendsto (fun n => fischerBurmeisterWeights (mixedResidualCoordinate H i (q n)))
      atTop (𝓝 (w i))) :
    weightedJacobian G H x w ∈
      limitingJacobianWithin (mixedFischerBurmeisterResidual G H) univ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  let r (n : ℕ) := q (n + N)
  have hr := hq.comp (tendsto_add_atTop_nat N)
  have hd (n : ℕ) := fderiv_eq_weightedJacobian (x := r n) hG hH
    (hN (n + N) (Nat.le_add_left _ _))
  refine ⟨r, fun n => ⟨mem_univ _, (hd n).differentiableAt⟩, hr, ?_⟩
  have hw' : Tendsto (fun n i => fischerBurmeisterWeights (mixedResidualCoordinate H i (r n)))
      atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i => (hw i).comp (tendsto_add_atTop_nat N)
  have hweighted := (weightedJacobian_continuous hG hH).continuousAt.tendsto.comp
    (hr.prodMk_nhds hw')
  exact hweighted.congr fun n => (hd n).fderiv.symm

omit [Fintype κ] [Fintype ι] in
private theorem tendsto_replaceMultipliers {y : ℕ → X} {l : ℕ → ι → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hl : ∀ i, Tendsto (fun n => l n i) atTop (𝓝 (x (Sum.inr i)))) :
    Tendsto (fun n => replaceMultipliers (y n) (l n)) atTop (𝓝 x) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ ι => ℝ)).symm.toContinuousLinearMap
  have h : Tendsto (fun n => Sum.elim (fun i => y n (Sum.inl i)) (l n)) atTop
      (𝓝 (WithLp.ofLp x)) := by
    apply tendsto_pi_nhds.mpr
    rintro (i | i)
    · exact ((EuclideanSpace.proj (Sum.inl i)).continuous.continuousAt.tendsto).comp hy
    · exact hl i
  exact L.continuous.continuousAt.tendsto.comp h

private theorem weight_scale (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    fischerBurmeisterWeights (t • q) = fischerBurmeisterWeights q := by
  have he : (t * q.1)^2 + (t * q.2)^2 = t^2 * (q.1^2 + q.2^2) := by ring
  simp only [fischerBurmeisterWeights, fischerBurmeisterRadius, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, he, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, mul_div_mul_left _ _ ht.ne']

/-- Perturbing only the zero multipliers gives the endpoint with every
vanishing pair selecting the slack row. -/
theorem allSlack_mem_limitingJacobian (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hfree : ∀ z l, H (replaceMultipliers z l) = H z) :
    weightedJacobian G H x (selectWeights H x univ) ∈
      limitingJacobianWithin (mixedFischerBurmeisterResidual G H) univ x := by
  classical
  let t (n : ℕ) := (1 / 2 : ℝ)^n
  let l (n : ℕ) (i : ι) :=
    if mixedResidualCoordinate H i x = 0 then t n else x (Sum.inr i)
  let q (n : ℕ) := replaceMultipliers x (l n)
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hq : Tendsto q atTop (𝓝 x) := tendsto_replaceMultipliers tendsto_const_nhds fun i => by
    by_cases h : mixedResidualCoordinate H i x = 0
    · have he := congrArg Prod.fst h
      change x (Sum.inr i) = 0 at he
      simpa [l, h, he] using ht
    · simp [l, h]
  have hpair (n : ℕ) (i : ι) :
      mixedResidualCoordinate H i (q n) = (l n i, H x i) := by
    change (l n i, H (replaceMultipliers x (l n)) i) = _
    rw [hfree]
  apply selectedWeight_limiting_of_seq hG hH hq
  · exact Eventually.of_forall fun n i => by
      rw [hpair]
      by_cases h : mixedResidualCoordinate H i x = 0
      · simp [l, h, (htpos n).ne']
      · simp only [l, ite_eq_right h]
        exact h
  · intro i
    by_cases h : mixedResidualCoordinate H i x = 0
    · have he := congrArg Prod.snd h
      change H x i = 0 at he
      have hh (n : ℕ) : fischerBurmeisterWeights (mixedResidualCoordinate H i (q n)) = (0, -1) := by
        rw [hpair, he]
        change fischerBurmeisterWeights (l n i, 0) = _
        simp only [l, ite_eq_left h]
        rw [show (t n, 0) = t n • ((1, 0) : ℝ × ℝ) by ext <;> simp, weight_scale _ (htpos n)]
        norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius]
      simp [hh, selectWeights, h]
    · have hh (n : ℕ) : mixedResidualCoordinate H i (q n) = mixedResidualCoordinate H i x := by
        rw [hpair]
        simp only [l, ite_eq_right h]
        rfl
      simp [hh, selectWeights, h]


/-- If every initially vanishing pair has a direction of positive slack, each
endpoint matrix occurs as a limiting Jacobian. The multiplier approaches zero
as the square root of the slack on the selected rows and as its square elsewhere. -/
theorem selectWeights_mem_limitingJacobian (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hfree : ∀ z l, H (replaceMultipliers z l) = H z)
    (v : X) (hv : ∀ i, mixedResidualCoordinate H i x = 0 → 0 < fderiv ℝ H x v i)
    (S : Set ι) :
    weightedJacobian G H x (selectWeights H x S) ∈
      limitingJacobianWithin (mixedFischerBurmeisterResidual G H) univ x := by
  classical
  let t (n : ℕ) := (1 / 2 : ℝ)^n
  let y (n : ℕ) := x + t n • v
  let l (n : ℕ) (i : ι) :=
    if mixedResidualCoordinate H i x = 0 then
      if i ∈ S then Real.sqrt (H (y n) i) else (H (y n) i)^2
    else x (Sum.inr i)
  let q (n : ℕ) := replaceMultipliers (y n) (l n)
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htr : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall htpos⟩
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa only [y, zero_smul, add_zero] using (ht.smul_const v).const_add x
  have hslack (i : ι) : Tendsto (fun n => H (y n) i) atTop (𝓝 (H x i)) := by
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    exact ((L.continuous.comp hH.continuous).continuousAt.tendsto.comp hy)
  have hq : Tendsto q atTop (𝓝 x) := tendsto_replaceMultipliers hy fun i => by
    by_cases h : mixedResidualCoordinate H i x = 0
    · have he₁ := congrArg Prod.fst h
      have he₂ := congrArg Prod.snd h
      change x (Sum.inr i) = 0 at he₁
      change H x i = 0 at he₂
      have hlim := hslack i
      rw [he₂] at hlim
      by_cases hi : i ∈ S
      · simpa [l, h, hi, he₁, Function.comp_def] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hlim
      · simpa [l, h, hi, he₁] using hlim.pow 2
    · simp [l, h]
  have hpair (n : ℕ) (i : ι) :
      mixedResidualCoordinate H i (q n) = (l n i, H (y n) i) := by
    change (l n i, H (replaceMultipliers (y n) (l n)) i) = _
    rw [hfree]
  have hnear (i : ι) :
      Tendsto (fun n => mixedResidualCoordinate H i (q n)) atTop
        (𝓝 (mixedResidualCoordinate H i x)) := by
    let P : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous (mixedResidualCoordinate H i) :=
      P.continuous.prodMk (L.continuous.comp hH.continuous)
    exact hc.continuousAt.tendsto.comp hq
  have hpos (i : ι) (hi : mixedResidualCoordinate H i x = 0) :
      ∀ᶠ n in atTop, 0 < H (y n) i := by
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hD := (L.hasFDerivAt.comp x (hH.differentiable one_ne_zero x).hasFDerivAt)
    have hlim := (hasRightLineDerivAt_iff_tendsto.mp (hD.hasRightLineDerivAt v)).comp htr
    filter_upwards [hlim.eventually_const_lt (hv i hi)] with n hn
    have he := congrArg Prod.snd hi
    change H x i = 0 at he
    change 0 < (t n)⁻¹ * (H (y n) i - H x i) at hn
    rw [he, sub_zero] at hn
    exact pos_of_mul_pos_right hn (inv_nonneg.mpr (htpos n).le)
  apply selectedWeight_limiting_of_seq hG hH hq
  · apply Filter.eventually_all.mpr
    intro i
    by_cases hi : mixedResidualCoordinate H i x = 0
    · filter_upwards [hpos i hi] with n hn
      rw [hpair]
      intro hz
      exact hn.ne' (congrArg Prod.snd hz)
    · exact (hnear i).eventually (isOpen_ne.mem_nhds hi)
  · intro i
    by_cases hz : mixedResidualCoordinate H i x = 0
    · have hzero := congrArg Prod.snd hz
      change H x i = 0 at hzero
      have hSl := hslack i
      rw [hzero] at hSl
      by_cases hi : i ∈ S
      · have ht₁ : Tendsto (fun n => ((1 : ℝ), Real.sqrt (H (y n) i))) atTop (𝓝 (1, 0)) :=
          tendsto_const_nhds.prodMk_nhds (by
            simpa only [Real.sqrt_zero, Function.comp_def] using
              Real.continuous_sqrt.continuousAt.tendsto.comp hSl)
        have he := (continuousAt_fischerBurmeisterWeights
          (show ((1, 0) : ℝ × ℝ) ≠ 0 by norm_num)).tendsto.comp ht₁
        have hw := he.congr' (f₂ := fun n =>
          fischerBurmeisterWeights (mixedResidualCoordinate H i (q n))) ?_
        · simpa [selectWeights, hz, hi, fischerBurmeisterWeights, fischerBurmeisterRadius] using hw
        · filter_upwards [hpos i hz] with n hn
          change fischerBurmeisterWeights (1, Real.sqrt (H (y n) i)) = _
          rw [hpair]
          simp only [l, ite_eq_left hz, ite_eq_left hi]
          rw [show (Real.sqrt (H (y n) i), H (y n) i) =
              Real.sqrt (H (y n) i) • ((1 : ℝ), Real.sqrt (H (y n) i)) by
            apply Prod.ext
            · simp
            · simpa only [pow_two, Prod.smul_snd, smul_eq_mul] using (Real.sq_sqrt hn.le).symm,
            weight_scale _ (Real.sqrt_pos.mpr hn)]
      · have ht₀ : Tendsto (fun n => (H (y n) i, (1 : ℝ))) atTop (𝓝 (0, 1)) :=
          hSl.prodMk_nhds tendsto_const_nhds
        have he := (continuousAt_fischerBurmeisterWeights
          (show ((0, 1) : ℝ × ℝ) ≠ 0 by norm_num)).tendsto.comp ht₀
        have hw := he.congr' (f₂ := fun n =>
          fischerBurmeisterWeights (mixedResidualCoordinate H i (q n))) ?_
        · simpa [selectWeights, hz, hi, fischerBurmeisterWeights, fischerBurmeisterRadius] using hw
        · filter_upwards [hpos i hz] with n hn
          change fischerBurmeisterWeights (H (y n) i, 1) = _
          rw [hpair]
          simp only [l, ite_eq_left hz, ite_eq_right hi]
          rw [show ((H (y n) i)^2, H (y n) i) = H (y n) i • (H (y n) i, (1 : ℝ)) by
            ext <;> simp [pow_two, smul_eq_mul], weight_scale _ hn]
    · simpa only [selectWeights, ite_eq_right hz, Function.comp_def] using
        (continuousAt_fischerBurmeisterWeights hz).tendsto.comp (hnear i)

end Complementarity.KKT
