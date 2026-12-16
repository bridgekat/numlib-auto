/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import NumlibSurface.Texts.Ye.Chapter02.Section04.LCPPotentialInterior

/-!
# Ye, Section 2.4: Relative interiors of linear-programming potential levels

Theorem 2.13(ii) of [ye1997interior] characterizes the relative interior
by a strict potential inequality on the positive feasible domain.
An affine feasible line on which every coordinate product has the same
first-order relative increase gives a positive potential derivative.
-/

open Matrix Set Filter Topology
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private def lpAffineFeasibleSpace (P : LinearProgram m n) :
    AffineSubspace ℝ ((n → ℝ) × ((m → ℝ) × (n → ℝ))) where
  carrier := {p | P.A *ᵥ p.1 = P.b ∧ P.Aᵀ *ᵥ p.2.1 + p.2.2 = P.c}
  smul_vsub_vadd_mem' := by
    intro t a b c ha hb hc
    change P.A *ᵥ a.1 = P.b ∧ P.Aᵀ *ᵥ a.2.1 + a.2.2 = P.c at ha
    change P.A *ᵥ b.1 = P.b ∧ P.Aᵀ *ᵥ b.2.1 + b.2.2 = P.c at hb
    change P.A *ᵥ c.1 = P.b ∧ P.Aᵀ *ᵥ c.2.1 + c.2.2 = P.c at hc
    constructor
    · change P.A *ᵥ (t • (a.1 - b.1) + c.1) = P.b
      simp [mulVec_add, mulVec_smul, mulVec_sub, ha.1, hb.1, hc.1]
    · change P.Aᵀ *ᵥ (t • (a.2.1 - b.2.1) + c.2.1) + (t • (a.2.2 - b.2.2) + c.2.2) = P.c
      rw [mulVec_add, mulVec_smul, mulVec_sub, ← hc.2]
      have he : P.Aᵀ *ᵥ a.2.1 + a.2.2 = P.Aᵀ *ᵥ b.2.1 + b.2.2 := ha.2.trans hb.2.symm
      calc
        _ = t • ((P.Aᵀ *ᵥ a.2.1 + a.2.2) - (P.Aᵀ *ᵥ b.2.1 + b.2.2)) +
            (P.Aᵀ *ᵥ c.2.1 + c.2.2) := by module
        _ = _ := by rw [he, sub_self, smul_zero, zero_add]

private theorem lpStrictSublevel_nhds [Nonempty n] {P : LinearProgram m n}
    {ρ δ : ℝ} {p : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.2 i) (hp : lpPrimalDualPotential ρ p.1 p.2.2 < δ) :
    ∃ ε > 0, ∀ z ∈ lpAffineFeasibleSpace P, dist z p < ε → z ∈ lpPotentialLevelSet P ρ δ := by
  let W : Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) := {z | (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2.2 i)}
  have hW1 : IsOpen {z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) | ∀ i, 0 < z.1 i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (f := fun _ ↦ (0 : ℝ)) (g := fun z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) ↦ z.1 i)
        continuous_const ((continuous_apply i).comp continuous_fst)
  have hW2 : IsOpen {z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) | ∀ i, 0 < z.2.2 i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (f := fun _ ↦ (0 : ℝ)) (g := fun z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) ↦ z.2.2 i)
        continuous_const ((continuous_apply i).comp continuous_snd.snd)
  have hW : IsOpen W := hW1.inter hW2
  let T : Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) := {z | lpPrimalDualPotential ρ z.1 z.2.2 < δ}
  have hc : ContinuousAt (fun z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) ↦
      lpPrimalDualPotential ρ z.1 z.2.2) p := by
    have h0 : ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦ lpPrimalDualPotential ρ z.1 z.2)
        (p.1, p.2.2) :=
      continuousAt_lpPrimalDualPotential ρ (p := (p.1, p.2.2)) hx hs
    have h1 : ContinuousAt (fun z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) ↦ (z.1, z.2.2)) p :=
      (continuous_fst.prodMk continuous_snd.snd).continuousAt
    exact ContinuousAt.comp (g := fun z : (n → ℝ) × (n → ℝ) ↦ lpPrimalDualPotential ρ z.1 z.2)
      (f := fun z : (n → ℝ) × ((m → ℝ) × (n → ℝ)) ↦ (z.1, z.2.2)) (x := p) h0 h1
  have hT : T ∈ 𝓝 p := hc.eventually_lt (g := fun _ ↦ δ) continuousAt_const hp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds ⟨hx, hs⟩) hT)
  refine ⟨ε, hε, ?_⟩
  intro z hz hd
  obtain ⟨⟨hz₁, hz₂⟩, ht⟩ := hsub (Metric.mem_ball.mpr hd)
  change P.A *ᵥ z.1 = P.b ∧ P.Aᵀ *ᵥ z.2.1 + z.2.2 = P.c at hz
  exact ⟨P.mem_primalInterior.mpr ⟨hz.1, hz₁⟩, P.mem_dualInterior.mpr ⟨hz.2, hz₂⟩, ht.le⟩

private theorem lpPotential_deriv_feasibleLine [Nonempty n] {P : LinearProgram m n}
    (hA : Function.Injective P.Aᵀ.mulVec)
    {p : (n → ℝ) × ((m → ℝ) × (n → ℝ))} (hp : p ∈ lpAffineFeasibleSpace P)
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.2 i) (ρ : ℝ) :
    ∃ d : (n → ℝ) × ((m → ℝ) × (n → ℝ)),
      (∀ t : ℝ, p + t • d ∈ lpAffineFeasibleSpace P) ∧
      HasDerivAt (fun t : ℝ ↦ lpPrimalDualPotential ρ (p + t • d).1 (p + t • d).2.2) ρ 0 := by
  classical
  let x := p.1
  let s := p.2.2
  let w := fun i ↦ x i / s i
  let D := Matrix.diagonal w
  let G := P.A * D * P.Aᵀ
  let u := G⁻¹ *ᵥ P.b
  let ds := P.Aᵀ *ᵥ u
  let dx := x - D *ᵥ ds
  let d := (dx, -u, ds)
  have hD : D.PosDef := Matrix.PosDef.diagonal (fun i ↦ div_pos (hx i) (hs i))
  have hG : G.PosDef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hD.conjTranspose_mul_mul_same hA
  have hGu : G *ᵥ u = P.b := mulVec_nonsing_inv_mulVec hG.isUnit _
  change P.A *ᵥ p.1 = P.b ∧ P.Aᵀ *ᵥ p.2.1 + p.2.2 = P.c at hp
  have hdx : P.A *ᵥ dx = 0 := by
    change P.A *ᵥ (p.1 - D *ᵥ (P.Aᵀ *ᵥ u)) = 0
    rw [mulVec_sub, hp.1, mulVec_mulVec, mulVec_mulVec, hGu, sub_self]
  have hlin (t : ℝ) : p + t • d ∈ lpAffineFeasibleSpace P := by
    change P.A *ᵥ (p.1 + t • dx) = P.b ∧
      P.Aᵀ *ᵥ (p.2.1 + t • (-u)) + (p.2.2 + t • ds) = P.c
    constructor
    · rw [mulVec_add, hp.1, mulVec_smul, hdx, smul_zero, add_zero]
    · rw [mulVec_add, mulVec_smul, mulVec_neg, ← hp.2]
      change P.Aᵀ *ᵥ p.2.1 + t • (-ds) + (p.2.2 + t • ds) = _
      module
  refine ⟨d, hlin, ?_⟩
  let f (i : n) (t : ℝ) := (x i + t * dx i) * (s i + t * ds i)
  have hder (i : n) : dx i * s i + x i * ds i = x i * s i := by
    change (x i - (D *ᵥ ds) i) * s i + x i * ds i = x i * s i
    rw [mulVec_diagonal]
    dsimp only [w]
    field_simp [show s i ≠ 0 from (hs i).ne']
    ring
  have hf (i : n) : HasDerivAt (f i) (x i * s i) 0 := by
    have hd₁ : HasDerivAt (fun t : ℝ ↦ x i + t * dx i) (dx i) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (dx i)).const_add (x i)
    have hd₂ : HasDerivAt (fun t : ℝ ↦ s i + t * ds i) (ds i) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (ds i)).const_add (s i)
    have h := hd₁.mul hd₂
    change HasDerivAt (f i) (dx i * (s i + 0 * ds i) + (x i + 0 * dx i) * ds i) 0 at h
    rwa [zero_mul, zero_mul, add_zero, add_zero, hder] at h
  have hf0 (i : n) : f i 0 = x i * s i := by simp [f]
  have hlog (i : n) : HasDerivAt (fun t ↦ Real.log (f i t)) 1 0 := by
    have hpos : 0 < x i * s i := mul_pos (hx i) (hs i)
    have hne : f i 0 ≠ 0 := (hf0 i).trans_ne hpos.ne'
    simpa only [hf0, div_self hpos.ne'] using (hf i).log hne
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦ hf i)
  have hdot : 0 < ∑ i, x i * s i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hsum0 : (∑ i, f i 0) = ∑ i, x i * s i := Finset.sum_congr rfl (fun i _ ↦ hf0 i)
  have hlsum : HasDerivAt (fun t ↦ Real.log (∑ i, f i t)) 1 0 := by
    have hne : (∑ i, f i 0) ≠ 0 := hsum0.trans_ne hdot.ne'
    simpa only [hsum0, div_self hdot.ne'] using hsum.log hne
  have hpotsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦ hlog i)
  have ht := (hlsum.const_mul ((Fintype.card n : ℝ) + ρ)).sub hpotsum
  change HasDerivAt (fun t ↦ ((Fintype.card n : ℝ) + ρ) * Real.log (∑ i, f i t) -
    ∑ i, Real.log (f i t)) (((Fintype.card n : ℝ) + ρ) * 1 - ∑ _ : n, (1 : ℝ)) 0 at ht
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_sub_cancel_left] at ht
  exact ht

/-- **Theorem 2.13(ii)** of [ye1997interior]. The relative interior of a
linear-programming potential level consists of the strict sublevel points
in the positive feasible domain. -/
theorem theorem_2_13_ii [Nonempty n] {P : LinearProgram m n}
    (hA : Function.Injective P.Aᵀ.mulVec)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    intrinsicInterior ℝ (lpPotentialLevelSet P ρ δ) =
      {p | p.1 ∈ P.primalInterior ∧ p.2 ∈ P.dualInterior ∧
        lpPrimalDualPotential ρ p.1 p.2.2 < δ} := by
  let S := lpPotentialLevelSet P ρ δ
  let A := lpAffineFeasibleSpace P
  have hsub : S ⊆ A := fun _ hp ↦ ⟨hp.1.1.1, hp.2.1.1.1⟩
  have hne : (lpPotentialLevelSet P ρ (δ - 1)).Nonempty := by
    obtain ⟨p, hp, _⟩ := (theorem_2_13_iii hA hp hd hρ (δ - 1)).2
    exact closure_nonempty_iff.mp ⟨p, hp⟩
  obtain ⟨p, hxp, hsp, hpot⟩ := hne
  have hpS : p ∈ S := ⟨hxp, hsp, hpot.trans (by linarith)⟩
  obtain ⟨r, hr, hball⟩ := lpStrictSublevel_nhds (P := P) hxp.2 hsp.2
    (hpot.trans_lt (by linarith) : lpPrimalDualPotential ρ p.1 p.2.2 < δ)
  have hspan : affineSpan ℝ S = A := affineSpan_eq_of_local_ball hsub hpS hr hball
  ext z
  constructor
  · intro hz
    have hS := intrinsicInterior_subset hz
    refine ⟨hS.1, hS.2.1, lt_of_le_of_ne hS.2.2 ?_⟩
    intro he
    obtain ⟨_, ε, hε, hnear⟩ := ConvexAnalysis.mem_intrinsicInterior_iff.mp hz
    rw [hspan] at hnear
    obtain ⟨d, hd, hderiv⟩ := lpPotential_deriv_feasibleLine hA (hsub hS) hS.1.2 hS.2.1.2 ρ
    let f (t : ℝ) := lpPrimalDualPotential ρ (z + t • d).1 (z + t • d).2.2
    have hline : Continuous (fun t : ℝ ↦ z + t • d) := by fun_prop
    have hb : z + (0 : ℝ) • d ∈ Metric.ball z ε := by simpa using Metric.mem_ball_self (x := z) hε
    have hlocal : IsLocalMax f 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0
      filter_upwards [hline.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hb)] with t ht
      have h := (hnear (z + t • d) (hd t) ht).2.2
      simpa only [f, zero_smul, add_zero, he] using h
    exact hρ.ne' (hlocal.hasDerivAt_eq_zero hderiv)
  · rintro ⟨hx, hs, hpot⟩
    apply ConvexAnalysis.mem_intrinsicInterior_iff.mpr
    rw [hspan]
    exact ⟨⟨hx.1.1, hs.1.1⟩, lpStrictSublevel_nhds hx.2 hs.2 hpot⟩

end Ye
