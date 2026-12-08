import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real


/-!
# Gamma, beta, and squared Gaussian laws

The sum and the normalized first component of two independent gamma
variables of a common rate have gamma and beta laws respectively. In
particular, the normalized mass of one block of independent normal squares
has shape parameters equal to half the two block dimensions.
-/

open Matrix MeasureTheory Real Set
open scoped ENNReal Matrix

namespace ProbabilityTheory

private def splitMass (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * z.2, (1 - z.1) * z.2)

private noncomputable def massRatio (z : ℝ × ℝ) : ℝ := z.1 / (z.1 + z.2)

/-- The normalized first mass and the total mass of a pair. -/
noncomputable def normalizedMassAndTotal (z : ℝ × ℝ) : ℝ × ℝ :=
  (massRatio z, z.1 + z.2)

/-- The ratio and sum depend measurably on the two masses. -/
theorem measurable_normalizedMassAndTotal : Measurable normalizedMassAndTotal := by
  unfold normalizedMassAndTotal massRatio
  fun_prop

private noncomputable def splitMassDeriv (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![z.2, z.1; -z.2, 1 - z.1]).toContinuousLinearMap

private theorem hasFDerivAt_splitMass (z : ℝ × ℝ) :
    HasFDerivAt splitMass (splitMassDeriv z) z := by
  unfold splitMass splitMassDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h₃ := (hasFDerivAt_const (1 : ℝ) z).sub h₁
  have h := (h₁.mul h₂).prodMk (h₃.mul h₂)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext <;> simp [sub_eq_add_neg, add_comm]

private theorem splitMassDeriv_det (z : ℝ × ℝ) : (splitMassDeriv z).det = z.2 := by
  simp only [splitMassDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

private theorem splitMass_sum (z : ℝ × ℝ) : (splitMass z).1 + (splitMass z).2 = z.2 := by
  unfold splitMass
  ring

private theorem splitMass_ratio {z : ℝ × ℝ} (hz : z.2 ≠ 0) : massRatio (splitMass z) = z.1 := by
  rw [massRatio, splitMass_sum]
  exact mul_div_cancel_right₀ _ hz

private theorem splitMass_injOn (s : Set ℝ) : InjOn splitMass (s ×ˢ Ioi 0) := by
  intro x hx y hy hab
  have hxs : 0 < x.2 := hx.2
  have hys : 0 < y.2 := hy.2
  exact Prod.ext (by rw [← splitMass_ratio hxs.ne', hab, splitMass_ratio hys.ne'])
    (by rw [← splitMass_sum x, hab, splitMass_sum])

private theorem splitMass_image (s : Set (ℝ × ℝ)) :
    splitMass '' (s ∩ (Ioo 0 1 ×ˢ Ioi 0)) =
      normalizedMassAndTotal ⁻¹' s ∩ (Ioi 0 ×ˢ Ioi 0) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hs, h01, hr⟩ := hw
    change 0 < w.2 at hr
    refine ⟨?_, mul_pos h01.1 hr, mul_pos (sub_pos.mpr h01.2) hr⟩
    change normalizedMassAndTotal (splitMass w) ∈ s
    simpa [normalizedMassAndTotal, splitMass_ratio hr.ne', splitMass_sum] using hs
  · rintro ⟨hs, hx, hy⟩
    change 0 < z.1 at hx
    change 0 < z.2 at hy
    have hsum := add_pos hx hy
    refine ⟨normalizedMassAndTotal z, ⟨hs, ?_⟩, ?_⟩
    · exact ⟨⟨div_pos hx hsum, (div_lt_one hsum).2 (by linarith)⟩, hsum⟩
    · apply Prod.ext <;> dsimp [splitMass, normalizedMassAndTotal, massRatio] <;> field_simp
      ring

private theorem gammaPDF_splitMass {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    {z : ℝ × ℝ} (hu : z.1 ∈ Ioo 0 1) (ht : 0 < z.2) :
    ENNReal.ofReal z.2 * (gammaPDF a r (splitMass z).1 * gammaPDF b r (splitMass z).2) =
      betaPDF a b z.1 * gammaPDF (a + b) r z.2 := by
  have hu' : 0 < 1 - z.1 := sub_pos.mpr hu.2
  have hxa : 0 < z.1 * z.2 := mul_pos hu.1 ht
  have hxb : 0 < (1 - z.1) * z.2 := mul_pos hu' ht
  have hΓa := Gamma_pos_of_pos ha
  have hΓb := Gamma_pos_of_pos hb
  have hΓab := Gamma_pos_of_pos (add_pos ha hb)
  rw [betaPDF_of_pos_lt_one hu.1 hu.2, gammaPDF_of_nonneg ht.le]
  change ENNReal.ofReal z.2 * (gammaPDF a r (z.1 * z.2) *
    gammaPDF b r ((1-z.1) * z.2)) = _
  have hu₀ : 0 < z.1 := hu.1
  have hβ := beta_pos ha hb
  rw [gammaPDF_of_nonneg hxa.le, gammaPDF_of_nonneg hxb.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_rpow hu.1.le ht.le, mul_rpow hu'.le ht.le,
    rpow_add hr, show a+b-1 = (a-1)+(b-1)+1 by ring,
    rpow_add ht, rpow_add ht, rpow_one]
  have he : rexp (-(r * (z.1 * z.2))) * rexp (-(r * ((1-z.1) * z.2))) =
      rexp (-(r*z.2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← he]
  unfold beta
  field_simp

private theorem gammaMeasure_restrict_pos (a r : ℝ) :
    gammaMeasure a r = (volume.restrict (Ioi 0)).withDensity (gammaPDF a r) := by
  rw [gammaMeasure, ← restrict_withDensity measurableSet_Ioi,
    restrict_Ioi_eq_restrict_Ici]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  rw [show {x : ℝ | x ∉ Ici 0} = Iio 0 from compl_Ici]
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem betaMeasure_restrict (a b : ℝ) :
    betaMeasure a b = (volume.restrict (Ioo 0 1)).withDensity (betaPDF a b) := by
  rw [betaMeasure, ← restrict_withDensity measurableSet_Ioo]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change volume.withDensity (betaPDF a b) (Ioo 0 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx ↦ ?_
  change ¬(0 < x ∧ x < 1) at hx
  by_cases hx₀ : x ≤ 0
  · exact betaPDF_eq_zero_of_nonpos hx₀
  · exact betaPDF_eq_zero_of_one_le (le_of_not_gt fun h ↦ hx ⟨lt_of_not_ge hx₀, h⟩)

/-- For two independent gamma variables with the same rate, the ratio of
the first variable to their sum is beta distributed and independent of the sum.
The sum has gamma shape equal to the sum of the two shapes. -/
theorem gammaProduct_map_normalizedMassAndTotal {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map normalizedMassAndTotal =
      (betaMeasure a b).prod (gammaMeasure (a + b) r) := by
  have hg (c : ℝ) : Measurable (gammaPDF c r) := by unfold gammaPDF; fun_prop
  have hb' : Measurable (betaPDF a b) := by unfold betaPDF; fun_prop
  ext s hs
  have hm := measurable_normalizedMassAndTotal
  rw [Measure.map_apply hm hs, gammaMeasure_restrict_pos a, gammaMeasure_restrict_pos b,
    prod_withDensity (hg a) (hg b), Measure.prod_restrict,
    withDensity_apply _ (hm hs), Measure.restrict_restrict (hm hs)]
  change (∫⁻ z in normalizedMassAndTotal ⁻¹' s ∩ (Ioi 0 ×ˢ Ioi 0),
    gammaPDF a r z.1 * gammaPDF b r z.2) = _
  have hinj : InjOn splitMass (s ∩ (Ioo 0 1 ×ˢ Ioi 0)) := by
    apply (splitMass_injOn (univ : Set ℝ)).mono
    intro z hz
    exact ⟨mem_univ _, hz.2.2⟩
  rw [← splitMass_image s, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (hs.inter (measurableSet_Ioo.prod measurableSet_Ioi))
    (fun z _ ↦ (hasFDerivAt_splitMass z).hasFDerivWithinAt)
    hinj]
  rw [setLIntegral_congr_fun (hs.inter (measurableSet_Ioo.prod measurableSet_Ioi))
    (g := fun z ↦ betaPDF a b z.1 * gammaPDF (a + b) r z.2)]
  · rw [betaMeasure_restrict, gammaMeasure_restrict_pos (a + b),
      prod_withDensity hb' (hg _), Measure.prod_restrict,
      withDensity_apply _ hs, Measure.restrict_restrict hs]
    rfl
  · intro z hz
    dsimp only
    rw [splitMassDeriv_det, abs_of_pos hz.2.2]
    exact gammaPDF_splitMass ha hb hr hz.2.1 hz.2.2

/-- The sum of independent gamma variables with a common rate is gamma distributed. -/
theorem gammaProduct_map_sum {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun x ↦ x.1 + x.2) =
      gammaMeasure (a + b) r := by
  have := isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
  change ((gammaMeasure a r).prod (gammaMeasure b r)).map (Prod.snd ∘ normalizedMassAndTotal) = _
  rw [← Measure.map_map measurable_snd measurable_normalizedMassAndTotal,
    gammaProduct_map_normalizedMassAndTotal ha hb hr, Measure.map_snd_prod,
    (isProbabilityMeasureBeta ha hb).measure_univ, one_smul]

/-- The ratio of one gamma variable to the sum of two independent gamma
variables with the same rate has the beta law. -/
theorem gammaProduct_map_massRatio {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun x ↦ x.1 / (x.1 + x.2)) =
      betaMeasure a b := by
  have := isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
  change ((gammaMeasure a r).prod (gammaMeasure b r)).map (Prod.fst ∘ normalizedMassAndTotal) = _
  rw [← Measure.map_map measurable_fst measurable_normalizedMassAndTotal,
    gammaProduct_map_normalizedMassAndTotal ha hb hr, Measure.map_fst_prod,
    (isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr).measure_univ, one_smul]

private theorem sq_image_pos (s : Set ℝ) :
    (fun x : ℝ ↦ x ^ 2) '' ((fun x : ℝ ↦ x ^ 2) ⁻¹' s ∩ Ioi 0) = s ∩ Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, show 0 < y^2 from sq_pos_of_pos (show 0 < y from hy.2)⟩
  · rintro ⟨hx, hx₀⟩
    have h := Real.sq_sqrt (le_of_lt hx₀)
    exact ⟨Real.sqrt x, ⟨show (Real.sqrt x)^2 ∈ s by rwa [h], Real.sqrt_pos.2 hx₀⟩, h⟩

private theorem sq_gammaPDF_mul_deriv {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (2*x) * gammaPDF (1/2) (1/2) (x^2) = 2 * gaussianPDF 0 1 x := by
  rw [gammaPDF_of_nonneg (sq_nonneg _), gaussianPDF, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [gaussianPDFReal]
  norm_num [Gamma_one_half_eq]
  rw [rpow_neg (sq_nonneg x), show (x^2) ^ (1/2 : ℝ) = x by
    rw [← sqrt_eq_rpow, sqrt_sq hx.le], ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one]
  ring_nf
  field_simp

/-- The square of a standard normal draw has gamma shape and rate one half. -/
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2) = gammaMeasure (1/2) (1/2) := by
  ext s hs
  let A : Set ℝ := (fun x : ℝ ↦ x ^ 2) ⁻¹' s
  let μ := gaussianReal 0 1
  have hA : MeasurableSet A := (show Measurable (fun x : ℝ ↦ x ^ 2) by fun_prop) hs
  have hpos : MeasurableSet (A ∩ Ioi 0) := hA.inter measurableSet_Ioi
  rw [Measure.map_apply (by fun_prop) hs, gammaMeasure_restrict_pos,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  change μ A = ∫⁻ x in s ∩ Ioi 0, gammaPDF (1/2) (1/2) x
  rw [← sq_image_pos s, lintegral_image_eq_lintegral_abs_deriv_mul hpos
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (by
      intro x hx y hy h
      exact (sq_eq_sq₀ (le_of_lt hx.2) (le_of_lt hy.2)).1 h)]
  rw [setLIntegral_congr_fun hpos (g := fun x ↦ 2 * gaussianPDF 0 1 x)]
  · rw [lintegral_const_mul (2 : ℝ≥0∞) (by unfold gaussianPDF; fun_prop),
      ← gaussianReal_apply 0 (by norm_num)]
    have hneg : μ (A ∩ Iio 0) = μ (A ∩ Ioi 0) := by
      have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by simp [μ, gaussianReal_map_neg]
      calc
        μ (A ∩ Iio 0) = μ ((fun x : ℝ ↦ -x) ⁻¹' (A ∩ Iio 0)) := by
          rw [← Measure.map_apply (by fun_prop) (hA.inter measurableSet_Iio), hmap]
        _ = μ (A ∩ Ioi 0) := by
          congr 1
          ext x
          change ((-x)^2 ∈ s ∧ -x < 0) ↔ (x^2 ∈ s ∧ 0 < x)
          rw [neg_sq, neg_lt_zero]
    have hz : μ (A ∩ {0}) = 0 :=
      measure_mono_null inter_subset_right <|
        (gaussianReal_absolutelyContinuous 0 (v := 1) (by norm_num)) (by simp)
    have he : A = ((A ∩ Iio 0) ∪ (A ∩ Ioi 0)) ∪ (A ∩ {0}) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_trichotomy x 0 with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inr ⟨hx, h⟩)
      · rintro ((h | h) | h) <;> exact h.1
    have hd : Disjoint (A ∩ Iio 0) (A ∩ Ioi 0) :=
      Set.disjoint_left.2 fun x hx hy ↦ (not_lt_of_gt (show 0 < x from hy.2)) hx.2
    have hd₀ : Disjoint ((A ∩ Iio 0) ∪ (A ∩ Ioi 0)) (A ∩ {0}) := by
      apply Set.disjoint_left.2
      rintro x (hx | hx) hz'
      · exact (ne_of_lt hx.2) hz'.2
      · exact (ne_of_gt hx.2) hz'.2
    conv_lhs => rw [he]
    rw [measure_union hd₀ (hA.inter (measurableSet_singleton _)), measure_union hd hpos, hz,
      hneg, add_zero, two_mul]
  · intro x hx
    dsimp only
    rw [abs_of_nonneg (show 0 ≤ 2*x by exact mul_nonneg (by norm_num) (le_of_lt hx.2))]
    exact sq_gammaPDF_mul_deriv hx.2

private noncomputable def gaussianCoordinates (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

private instance gaussianCoordinates_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussianCoordinates n) := by
  unfold gaussianCoordinates
  infer_instance

private noncomputable def sumSquares {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem measurable_sumSquares {n : ℕ} : Measurable (@sumSquares n) := by
  unfold sumSquares
  fun_prop

private theorem gaussianCoordinates_map_sumSquares {n : ℕ} (hn : 0 < n) :
    (gaussianCoordinates n).map sumSquares = gammaMeasure (n / 2) (1 / 2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 0 < n
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let f : ℝ × (Fin n → ℝ) → ℝ × ℝ := Prod.map (fun x : ℝ ↦ x^2) sumSquares
      let s : ℝ × ℝ → ℝ := fun z ↦ z.1 + z.2
      have he : MeasurePreserving e (gaussianCoordinates (n + 1))
          ((gaussianReal 0 1).prod (gaussianCoordinates n)) :=
        measurePreserving_piFinSuccAbove (fun _ ↦ gaussianReal 0 1) 0
      have hf : Measurable f := (show Measurable (fun x : ℝ ↦ x^2) by fun_prop).prodMap
        measurable_sumSquares
      have hs : Measurable s := by dsimp [s]; fun_prop
      have hcomp : @sumSquares (n + 1) = (s ∘ f) ∘ e := by
        funext x
        rw [sumSquares, Fin.sum_univ_succ]
        rfl
      have hg : ((gaussianReal 0 1).prod (gaussianCoordinates n)).map f =
          (gammaMeasure (1/2) (1/2)).prod (gammaMeasure (n/2) (1/2)) := by
        change ((gaussianReal 0 1).prod (gaussianCoordinates n)).map
          (Prod.map (fun x : ℝ ↦ x^2) sumSquares) = _
        rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_sumSquares,
          gaussianReal_map_sq, ih hn']
      rw [hcomp, ← Measure.map_map (hs.comp hf) he.measurable, he.map_eq,
        ← Measure.map_map hs hf, hg,
        gammaProduct_map_sum (by norm_num) (by positivity) (by norm_num)]
      congr 1
      push_cast
      ring
    · have hz : n = 0 := Nat.eq_zero_of_not_pos hn'
      subst n
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
      have he : MeasurePreserving e (gaussianCoordinates 1) (gaussianReal 0 1) :=
        measurePreserving_piUnique (fun _ ↦ gaussianReal 0 1)
      have hsq : @sumSquares 1 = (fun x : ℝ ↦ x^2) ∘ e := by
        funext x
        simp [sumSquares, e]
      rw [hsq, ← Measure.map_map (by fun_prop) he.measurable, he.map_eq, gaussianReal_map_sq]
      norm_num

/-- A sum of `n` independent standard normal squares has gamma shape `n/2`
and rate one half. -/
theorem gaussianReal_pi_map_sumSquares {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map (fun x ↦ ∑ i, x i ^ 2) =
      gammaMeasure (n / 2) (1 / 2) :=
  gaussianCoordinates_map_sumSquares hn

private def splitCoordinates {d m : ℕ} (x : Fin (d + m) → ℝ) :
    (Fin d → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ x (Fin.castAdd m i), fun i ↦ x (Fin.natAdd d i))

private theorem measurePreserving_splitCoordinates (d m : ℕ) :
    MeasurePreserving (@splitCoordinates d m) (gaussianCoordinates (d + m))
      ((gaussianCoordinates d).prod (gaussianCoordinates m)) := by
  let e : Fin (d + m) ≃ Fin d ⊕ Fin m := finSumFinEquiv.symm
  have h₁ := measurePreserving_piCongrLeft (fun _ : Fin d ⊕ Fin m ↦ gaussianReal 0 1) e
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin m ↦ gaussianReal 0 1)
  change MeasurePreserving _ (Measure.pi fun _ : Fin (d + m) ↦ gaussianReal 0 1)
    ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
  convert h₂.comp h₁ using 1
  funext x
  ext i <;> simp [splitCoordinates, e, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- The sum of the first `d` standard normal squares divided by the sum
of all `d+m` squares has beta shape parameters `d/2` and `m/2`. -/
theorem gaussianReal_pi_map_splitSquareRatio {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (Measure.pi (fun _ : Fin (d + m) ↦ gaussianReal 0 1)).map
      (fun x ↦ (∑ i : Fin d, x (Fin.castAdd m i) ^ 2) / (∑ i, x i ^ 2)) =
        betaMeasure (d / 2) (m / 2) := by
  let f : (Fin d → ℝ) × (Fin m → ℝ) → ℝ × ℝ := Prod.map sumSquares sumSquares
  have hf : Measurable f := measurable_sumSquares.prodMap measurable_sumSquares
  have hr : Measurable massRatio := by unfold massRatio; fun_prop
  have he := measurePreserving_splitCoordinates d m
  have hcomp :
      (fun x : Fin (d + m) → ℝ ↦ (∑ i : Fin d, x (Fin.castAdd m i) ^ 2) / (∑ i, x i ^ 2)) =
      (massRatio ∘ f) ∘ splitCoordinates := by
    funext x
    rw [Fin.sum_univ_add]
    rfl
  rw [hcomp, ← Measure.map_map (hr.comp hf) he.measurable]
  change ((gaussianCoordinates (d + m)).map splitCoordinates).map (massRatio ∘ f) = _
  rw [he.map_eq, ← Measure.map_map hr hf]
  change (((gaussianCoordinates d).prod (gaussianCoordinates m)).map
    (Prod.map (@sumSquares d) (@sumSquares m))).map massRatio = _
  rw [← Measure.map_prod_map _ _ measurable_sumSquares measurable_sumSquares,
    gaussianCoordinates_map_sumSquares hd, gaussianCoordinates_map_sumSquares hm]
  exact gammaProduct_map_massRatio (by positivity) (by positivity) (by norm_num)

end ProbabilityTheory
