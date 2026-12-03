/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.HomotopyRegularization
import Numlib.Topology.Degree.Product
import Numlib.Topology.Degree.RegularHomotopy

/-!
# Reduction of degree existence to smooth homotopy invariance

An explicit conservation theorem for signed counts at two regular slices of
one smooth homotopy suffices to construct a Brouwer degree on all admissible
continuous triples. The intermediate slices in the conservation theorem may
be singular.
-/

open Bornology Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- Conservation of the signed count between two regular slices of a
smooth homotopy avoiding zero on the side boundary. No condition is
imposed on singular intermediate fibers. -/
def SmoothRegularHomotopyInvariance (κ : Type*) [Fintype κ] : Prop :=
  ∀ {U : Set (EuclideanSpace ℝ κ)} {H : ℝ × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ},
    IsOpen U → IsBounded U → ContDiff ℝ ∞ H →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ 0) →
    ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (∀ x ∈ U, H (s, x) = 0 → (fderiv ℝ (fun y ↦ H (s, y)) x).det ≠ 0) →
      (∀ x ∈ U, H (t, x) = 0 → (fderiv ℝ (fun y ↦ H (t, y)) x).det ≠ 0) →
      regularSignedCount (fun x ↦ H (s, x)) U 0 = regularSignedCount (fun x ↦ H (t, x)) U 0

variable {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}

private def IsSmoothRegularApproximation (f : E → E) (U : Set E) (p : E) (g : E → E) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x, g x = 0 → (fderiv ℝ g x).det ≠ 0) ∧
    ∀ x ∈ frontier U, dist (g x) (f x - p) < ‖f x - p‖

private noncomputable def regularApproximationValue (f : E → E) (U : Set E) (p : E) : ℤ := by
  classical
  exact if h : ∃ g, IsSmoothRegularApproximation f U p g then
    regularSignedCount h.choose U 0 else 0

private theorem exists_smoothRegularApproximation (h : Admissible f U p) :
    ∃ g, IsSmoothRegularApproximation f U p g := by
  obtain ⟨ε, hε, hsep⟩ := h.exists_pos_le_dist_of_mem_frontier
  obtain ⟨g, hg, hclose, hreg⟩ := exists_smooth_regularApproximation h.2.1.isCompact_closure
    (h.2.2.1.sub continuousOn_const) (0 : E) hε
  exact ⟨g, hg, hreg, fun x hx ↦ (hclose x (frontier_subset_closure hx)).trans_le
    (by simpa only [dist_eq_norm] using hsep x hx)⟩

private theorem IsSmoothRegularApproximation.admissible (hg : IsSmoothRegularApproximation f U p g)
    (ho : IsOpen U) (hb : IsBounded U) : Admissible g U 0 := by
  refine ⟨ho, hb, hg.1.continuous.continuousOn, ?_⟩
  rintro ⟨x, hx, he⟩
  have hn := hg.2.2 x hx
  rw [he, dist_zero_left] at hn
  exact lt_irrefl _ hn

private theorem regularSignedCount_eq_of_smoothRegularApproximations
    (hInv : SmoothRegularHomotopyInvariance ι) {g₀ g₁ : E → E} (ho : IsOpen U)
    (hb : IsBounded U) (h₀ : IsSmoothRegularApproximation f U p g₀)
    (h₁ : IsSmoothRegularApproximation f U p g₁) :
    regularSignedCount g₀ U 0 = regularSignedCount g₁ U 0 := by
  let H (z : ℝ × E) := (1 - z.1) • g₀ z.2 + z.1 • g₁ z.2
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_const.sub contDiff_fst).smul (h₀.1.comp contDiff_snd)).add
      (contDiff_fst.smul (h₁.1.comp contDiff_snd))
  have hav (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) : H (t, x) ≠ 0 := by
    have h₀' := mem_ball.mpr (h₀.2.2 x hx)
    have h₁' := mem_ball.mpr (h₁.2.2 x hx)
    have hball : H (t, x) ∈ ball (f x - p) ‖f x - p‖ :=
      convex_ball _ _ h₀' h₁' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    intro he
    rw [he, mem_ball, dist_zero_left] at hball
    exact lt_irrefl _ hball
  have he₀ : (fun x ↦ H (0, x)) = g₀ := by ext x; simp [H]
  have he₁ : (fun x ↦ H (1, x)) = g₁ := by ext x; simp [H]
  have hR₀ : ∀ x ∈ U, H (0, x) = 0 → (fderiv ℝ (fun y ↦ H (0, y)) x).det ≠ 0 := by
    rw [he₀]
    exact fun x _ h ↦ h₀.2.1 x ((congrFun he₀ x).symm.trans h)
  have hR₁ : ∀ x ∈ U, H (1, x) = 0 → (fderiv ℝ (fun y ↦ H (1, y)) x).det ≠ 0 := by
    rw [he₁]
    exact fun x _ h ↦ h₁.2.1 x ((congrFun he₁ x).symm.trans h)
  simpa only [he₀, he₁] using hInv ho hb hH hav (by simp : (0 : ℝ) ∈ Icc 0 1)
    (by simp : (1 : ℝ) ∈ Icc 0 1) hR₀ hR₁

private theorem regularApproximationValue_eq (hInv : SmoothRegularHomotopyInvariance ι)
    (ho : IsOpen U) (hb : IsBounded U) (hg : IsSmoothRegularApproximation f U p g) :
    regularApproximationValue f U p = regularSignedCount g U 0 := by
  classical
  let h : ∃ g', IsSmoothRegularApproximation f U p g' := ⟨g, hg⟩
  rw [regularApproximationValue, dite_eq_left h]
  exact regularSignedCount_eq_of_smoothRegularApproximations hInv ho hb h.choose_spec hg

private theorem regularApproximationValue_congr (hInv : SmoothRegularHomotopyInvariance ι)
    (hf : Admissible f U p) (hg : Admissible g U p) (he : EqOn f g (closure U)) :
    regularApproximationValue f U p = regularApproximationValue g U p := by
  obtain ⟨F, hF, hreg, hclose⟩ := exists_smoothRegularApproximation hf
  have hFg : IsSmoothRegularApproximation g U p F := by
    refine ⟨hF, hreg, fun x hx ↦ ?_⟩
    simpa only [← he (frontier_subset_closure hx)] using hclose x hx
  rw [regularApproximationValue_eq hInv hf.1 hf.2.1 ⟨hF, hreg, hclose⟩,
    regularApproximationValue_eq hInv hg.1 hg.2.1 hFg]

private theorem regularApproximationValue_normalization (hInv : SmoothRegularHomotopyInvariance ι)
    (ho : IsOpen U) (hb : IsBounded U) (hp : p ∈ U) : regularApproximationValue id U p = 1 := by
  let g (x : E) := x - p
  have hd (x : E) : (fderiv ℝ g x).det = 1 := by
    rw [show fderiv ℝ g x = ContinuousLinearMap.id ℝ E from
      ((hasFDerivAt_id x).sub_const p).fderiv]
    exact LinearMap.det_id
  have hdreg : ∀ x, g x = 0 → (fderiv ℝ g x).det ≠ 0 := fun x _ ↦ by rw [hd]; exact one_ne_zero
  have hclose (x : E) (hx : x ∈ frontier U) : dist (g x) (id x - p) < ‖id x - p‖ := by
    have hn : x ≠ p := fun he ↦ hx.2 (ho.interior_eq.symm ▸ (he.symm ▸ hp))
    change dist (g x) (g x) < ‖x - p‖
    rw [dist_self]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hg : IsSmoothRegularApproximation id U p g := ⟨contDiff_id.sub contDiff_const, hdreg, hclose⟩
  rw [regularApproximationValue_eq hInv ho hb hg, regularSignedCount]
  have hroot : {x ∈ U | g x = 0} = {p} := by
    ext x
    simp only [g, mem_ofPred_eq, sub_eq_zero, mem_singleton_iff]
    exact ⟨And.right, fun he ↦ ⟨he.symm ▸ hp, he⟩⟩
  rw [hroot]
  simp [hd]

omit [Fintype ι] in
private theorem frontier_subset_splitComplement {V W : Set E} (hV : V ⊆ U)
    (hoV : IsOpen V) (hoW : IsOpen W) (hd : Disjoint V W) :
    frontier V ⊆ closure U \ (V ∪ W) := by
  have hVc : V ⊆ Wᶜ := fun _ hxV hxW ↦ disjoint_left.mp hd hxV hxW
  intro x hx
  refine ⟨closure_mono hV (frontier_subset_closure hx), fun he ↦ ?_⟩
  rcases he with he | he
  · exact hx.2 (hoV.interior_eq.symm ▸ he)
  · exact (closure_minimal hVc hoW.isClosed_compl (frontier_subset_closure hx)) he

private theorem regularApproximationValue_additivity (hInv : SmoothRegularHomotopyInvariance ι)
    (hf : Admissible f U p) {U₁ U₂ : Set E}
    (hu₁ : U₁ ⊆ U) (hu₂ : U₂ ⊆ U) (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hd : Disjoint U₁ U₂) (hc : ∀ x ∈ closure U, f x = p → x ∈ U₁ ∪ U₂) :
    regularApproximationValue f U p =
      regularApproximationValue f U₁ p + regularApproximationValue f U₂ p := by
  let C := closure U \ (U₁ ∪ U₂)
  have hC : IsCompact C := hf.2.1.isCompact_closure.diff (ho₁.union ho₂)
  have hnorm : ContinuousOn (fun x ↦ ‖f x - p‖) C :=
    (hf.2.2.1.sub continuousOn_const).norm.mono sdiff_subset
  obtain ⟨ε, hε, hsep⟩ := hC.exists_forall_le' hnorm (fun x hx ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ hx.2 (hc x hx.1 he))))
  obtain ⟨G, hG, hnear, hreg⟩ := exists_smooth_regularApproximation hf.2.1.isCompact_closure
    (hf.2.2.1.sub continuousOn_const) (0 : E) hε
  have hclose (x : E) (hx : x ∈ C) : dist (G x) (f x - p) < ‖f x - p‖ :=
    (hnear x hx.1).trans_le (hsep x hx)
  have hfront : frontier U ⊆ C := by
    intro x hx
    refine ⟨frontier_subset_closure hx, fun he ↦ hx.2 (hf.1.interior_eq.symm ▸ ?_)⟩
    exact union_subset hu₁ hu₂ he
  have hfront₁ : frontier U₁ ⊆ C := frontier_subset_splitComplement hu₁ ho₁ ho₂ hd
  have hfront₂ : frontier U₂ ⊆ C := by
    simpa only [C, union_comm U₂ U₁] using frontier_subset_splitComplement hu₂ ho₂ ho₁ hd.symm
  have hW : IsSmoothRegularApproximation f U p G := ⟨hG, hreg, fun x hx ↦ hclose x (hfront hx)⟩
  have hW₁ : IsSmoothRegularApproximation f U₁ p G :=
    ⟨hG, hreg, fun x hx ↦ hclose x (hfront₁ hx)⟩
  have hW₂ : IsSmoothRegularApproximation f U₂ p G :=
    ⟨hG, hreg, fun x hx ↦ hclose x (hfront₂ hx)⟩
  have hB₁ := hf.2.1.subset hu₁
  have hB₂ := hf.2.1.subset hu₂
  rw [regularApproximationValue_eq hInv hf.1 hf.2.1 hW,
    regularApproximationValue_eq hInv ho₁ hB₁ hW₁,
    regularApproximationValue_eq hInv ho₂ hB₂ hW₂]
  have hfin₁ := (hW₁.admissible ho₁ hB₁).finite_preimage_of_regular
    (hG.of_le (by simp)) (fun x _ ↦ hreg x)
  have hfin₂ := (hW₂.admissible ho₂ hB₂).finite_preimage_of_regular
    (hG.of_le (by simp)) (fun x _ ↦ hreg x)
  have he : {x ∈ U | G x = 0} = {x ∈ U₁ | G x = 0} ∪ {x ∈ U₂ | G x = 0} := by
    ext x
    constructor
    · rintro ⟨hx, hz⟩
      have hxu : x ∈ U₁ ∪ U₂ := by
        by_contra hn
        have hh := hclose x ⟨subset_closure hx, hn⟩
        rw [hz, dist_zero_left] at hh
        exact lt_irrefl _ hh
      rcases hxu with hx₁ | hx₂
      · exact Or.inl ⟨hx₁, hz⟩
      · exact Or.inr ⟨hx₂, hz⟩
    · rintro (⟨hx, hz⟩ | ⟨hx, hz⟩)
      · exact ⟨hu₁ hx, hz⟩
      · exact ⟨hu₂ hx, hz⟩
  unfold regularSignedCount
  rw [he]
  exact finsum_mem_union (hd.mono (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)) hfin₁ hfin₂

private theorem regularApproximationValue_homotopy (hInv : SmoothRegularHomotopyInvariance ι)
    {U : Set E} {H : ℝ × E → E} {q : ℝ → E} (ho : IsOpen U) (hb : IsBounded U)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ closure U)) (hq : ContinuousOn q (Icc 0 1))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ q t)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    regularApproximationValue (fun x ↦ H (s, x)) U (q s) =
      regularApproximationValue (fun x ↦ H (t, x)) U (q t) := by
  let S : Set ℝ := {s, t}
  have hS : S.Countable := ((finite_singleton t).insert s).countable
  obtain ⟨G, hG, _, hclose, hno, hreg⟩ :=
    exists_smooth_regularSlices_of_homotopy hb hH hq havoid hS (show (0 : ℝ) < 1 from zero_lt_one)
  have hW (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hvS : v ∈ S) :
      IsSmoothRegularApproximation (fun x ↦ H (v, x)) U (q v) (fun x ↦ G (v, x)) :=
    ⟨hG.comp (contDiff_const.prodMk contDiff_id), hreg v hvS, hclose v hv⟩
  have hsS : s ∈ S := by simp [S]
  have htS : t ∈ S := by simp [S]
  rw [regularApproximationValue_eq hInv ho hb (hW s hs hsS),
    regularApproximationValue_eq hInv ho hb (hW t ht htS)]
  exact hInv ho hb hG hno hs ht (fun x _ ↦ hreg s hsS x) (fun x _ ↦ hreg t htS x)

/-- Smooth signed-count conservation between regular slices gives a Brouwer
degree satisfying all the axioms on admissible continuous triples. -/
noncomputable def of_smoothRegularHomotopyInvariance (hInv : SmoothRegularHomotopyInvariance ι) :
    BrouwerDegree E where
  value := regularApproximationValue
  congr := regularApproximationValue_congr hInv
  normalization := regularApproximationValue_normalization hInv
  additivity {_ _ _} h {_ _} h₁ h₂ ho₁ ho₂ hd hc :=
    regularApproximationValue_additivity hInv h h₁ h₂ ho₁ ho₂ hd hc
  homotopy_invariance := regularApproximationValue_homotopy hInv

end BrouwerDegree
