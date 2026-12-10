/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section02.ProjectionOrientation

/-!
# Normal and natural map selection determinants

The normal map retains every branch realized by the projector on an open set.
The same holds for the natural map when its preprojection argument is invertible.
-/

open Matrix Set ConvexAnalysis

namespace FacchineiPang.Chapter04

variable {n : ℕ} {ι : Type*}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem coherentlyOriented_of_selection [Finite ι] {f : E → E} (hf : Continuous f)
    (p : ι → E →ᴬ[ℝ] E) (hcover : ∀ z, ∃ i, f z = p i z)
    (hsgn : (∀ i, 0 < (p i).toAffineMap.linear.det) ∨
      (∀ i, (p i).toAffineMap.linear.det < 0)) : IsCoherentlyOriented f := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨hf, Finset.univ.image p, fun z => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hcover z
    exact ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  · rcases hsgn with hp | hn
    · exact Or.inl fun q hq => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
        exact hp i
    · exact Or.inr fun q hq => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
        exact hn i

private theorem sign_of_coherentlyOriented {f : E → E} (hf : IsCoherentlyOriented f)
    (p : ι → E →ᴬ[ℝ] E)
    (hopen : ∀ i, ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ EqOn f (p i) U) :
    (∀ i, 0 < (p i).toAffineMap.linear.det) ∨
      (∀ i, (p i).toAffineMap.linear.det < 0) := by
  obtain ⟨_, S, hS, hsgn⟩ := hf
  have hmem (i : ι) : p i ∈ S := by
    obtain ⟨U, ho, hne, he⟩ := hopen i
    apply (p i).mem_finset_of_eqOn_open ho hne
    intro x hx
    obtain ⟨q, hq, hqx⟩ := hS x
    exact ⟨q, hq, (he hx).symm.trans hqx⟩
  exact hsgn.imp (fun h i => h _ (hmem i)) (fun h i => h _ (hmem i))

private theorem toEuclideanLin_mul (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M * N).toEuclideanLin = M.toEuclideanLin.comp N.toEuclideanLin := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ _ _

private theorem toEuclideanLin_one :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id := by
  rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

private theorem det_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    M.toEuclideanLin.det = M.det := by
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private noncomputable def projectionPiece (R : Matrix (Fin n) (Fin n) ℝ) (c : E) :
    E →ᴬ[ℝ] E :=
  (1 - R).toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E c

/-- **Proposition 4.2.7(a,b)** of [facchinei2003finite]. A finite family of
normal projector pieces covers the ambient space and every piece is attained
on a nonempty open set. Here `R i` is the orthogonal projection onto the
span of the normals selected for piece `i`, so the piece has linear part
`I - R i`. -/
theorem proposition_4_2_7_normal [Finite ι] {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ) (R : ι → Matrix (Fin n) (Fin n) ℝ) (c : ι → E)
    (hcover : ∀ z, ∃ i, bestApprox K z = (1 - R i).toEuclideanLin z + c i)
    (hopen : ∀ i, ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧
      EqOn (bestApprox K) (fun z => (1 - R i).toEuclideanLin z + c i) U) :
    IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin) ↔
      (∀ i, 0 < (M * (1 - R i) + R i).det) ∨
        (∀ i, (M * (1 - R i) + R i).det < 0) := by
  let A := M.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  let I := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let p (i : ι) := A.comp (projectionPiece (R i) (c i)) + I - projectionPiece (R i) (c i)
  have hp (i : ι) : (p i).toAffineMap.linear.det = (M * (1 - R i) + R i).det := by
    rw [← det_toEuclideanLin]
    congr 1
    change (p i).contLinear.toLinearMap = _
    simp only [p, A, I, projectionPiece, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.add_contLinear, ContinuousAffineMap.comp_contLinear,
      ContinuousAffineMap.const_contLinear, add_zero]
    change M.toEuclideanLin.comp (1 - R i).toEuclideanLin + LinearMap.id -
      (1 - R i).toEuclideanLin = _
    rw [map_add, toEuclideanLin_mul, map_sub, toEuclideanLin_one]
    abel
  have hval (i : ι) (z : E) (hz : bestApprox K z = (1 - R i).toEuclideanLin z + c i) :
      variationalInequalityNormalMap K M.toEuclideanLin z = p i z := by
    unfold variationalInequalityNormalMap
    rw [hz]
    rfl
  constructor
  · intro hf
    have hs := sign_of_coherentlyOriented hf p fun i => by
      obtain ⟨U, ho, hne', he⟩ := hopen i
      exact ⟨U, ho, hne', fun z hz => hval i z (he hz)⟩
    simp only [hp] at hs
    exact hs
  · intro hs
    refine coherentlyOriented_of_selection
      (AffineVI.isPiecewiseAffine_normalMap M.toEuclideanLin hK hne).1 p (fun z => ?_) ?_
    · obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, hval i z hi⟩
    · simp only [hp]
      exact hs

/-- **Proposition 4.2.7(d,e)** of [facchinei2003finite], with invertibility
of `I - M` required for the converse. The sign test always suffices. -/
theorem proposition_4_2_7_natural [Finite ι] {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ) (R : ι → Matrix (Fin n) (Fin n) ℝ) (c : ι → E)
    (hcover : ∀ z, ∃ i, bestApprox K z = (1 - R i).toEuclideanLin z + c i)
    (hopen : ∀ i, ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧
      EqOn (bestApprox K) (fun z => (1 - R i).toEuclideanLin z + c i) U) :
    let d := (∀ i, 0 < ((1 - R i) * M + R i).det) ∨
      (∀ i, ((1 - R i) * M + R i).det < 0)
    let e := IsCoherentlyOriented (variationalInequalityNaturalMap K M.toEuclideanLin)
    (d → e) ∧ (Function.Surjective (1 - M).toEuclideanLin → e → d) := by
  dsimp only
  let T := (1 - M).toEuclideanLin.toContinuousLinearMap
  let I := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let p (i : ι) := I - (projectionPiece (R i) (c i)).comp T.toContinuousAffineMap
  have hp (i : ι) : (p i).toAffineMap.linear.det = ((1 - R i) * M + R i).det := by
    rw [← det_toEuclideanLin]
    congr 1
    change (p i).contLinear.toLinearMap = _
    simp only [p, I, projectionPiece, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.add_contLinear, ContinuousAffineMap.comp_contLinear,
      ContinuousAffineMap.const_contLinear, add_zero]
    change LinearMap.id - (1 - R i).toEuclideanLin.comp (1 - M).toEuclideanLin = _
    rw [map_add, toEuclideanLin_mul, map_sub, map_sub, toEuclideanLin_one, LinearMap.comp_sub,
      LinearMap.comp_id]
    abel
  have hT (z : E) : T z = z - M.toEuclideanLin z := by
    change (1 - M).toEuclideanLin z = _
    rw [map_sub, toEuclideanLin_one]
    rfl
  have hval (i : ι) (z : E) (hz : bestApprox K (T z) = projectionPiece (R i) (c i) (T z)) :
      variationalInequalityNaturalMap K M.toEuclideanLin z = p i z := by
    unfold variationalInequalityNaturalMap
    rw [← hT, hz]
    rfl
  constructor
  · intro hs
    refine coherentlyOriented_of_selection
      (AffineVI.isPiecewiseAffine_naturalMap M.toEuclideanLin hK hne).1 p (fun z => ?_) ?_
    · obtain ⟨i, hi⟩ := hcover (T z)
      exact ⟨i, hval i z hi⟩
    · simp only [hp]
      exact hs
  · intro hsurj hf
    have hs := sign_of_coherentlyOriented hf p fun i => by
      obtain ⟨U, ho, hne', he⟩ := hopen i
      refine ⟨T ⁻¹' U, ho.preimage T.continuous, ?_, fun z hz => hval i z (he hz)⟩
      obtain ⟨u, hu⟩ := hne'
      obtain ⟨z, hz⟩ := hsurj u
      exact ⟨z, show T z ∈ U from hz.symm ▸ hu⟩
    simp only [hp] at hs
    exact hs

end FacchineiPang.Chapter04
