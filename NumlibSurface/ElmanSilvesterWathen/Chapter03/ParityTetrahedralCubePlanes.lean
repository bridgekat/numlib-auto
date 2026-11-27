/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ParityTetrahedralCubeCells

/-! # Coarse barycentric planes on the parity lattice -/

namespace ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube

open Chapter01 EuclideanSpace Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => tetrahedralAffineWeight

private def signedTerm (neg : Bool) (t : ℤ) : ℤ := if neg then -t else t

private def signedSum (d : Fin 3 → Bool) (z : Fin 3 → ℤ) : ℤ :=
  ∑ k, signedTerm (d k) (z k)

private theorem signedSum_add (d : Fin 3 → Bool) (u v : Fin 3 → ℤ) :
    signedSum d (fun k => u k + v k) = signedSum d u + signedSum d v := by
  unfold signedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases d k <;> simp [signedTerm, add_comm]

private theorem signedSum_sub (d : Fin 3 → Bool) (u v : Fin 3 → ℤ) :
    signedSum d (fun k => u k - v k) = signedSum d u - signedSum d v := by
  unfold signedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases d k <;> simp [signedTerm, neg_sub]; ring

private theorem signedSum_mul (d : Fin 3 → Bool) (m : ℤ) (u : Fin 3 → ℤ) :
    signedSum d (fun k => m * u k) = m * signedSum d u := by
  unfold signedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases d k <;> simp [signedTerm]

private theorem signedSum_emod (d : Fin 3 → Bool) (z : Fin 3 → ℤ) :
    signedSum d z % 2 = (∑ k, z k) % 2 := by
  cases h₀ : d 0 <;> cases h₁ : d 1 <;> cases h₂ : d 2 <;>
    simp only [signedSum, Fin.sum_univ_three, h₀, h₁, h₂, signedTerm, Bool.false_eq_true,
      ite_false, ite_true] <;> omega

private theorem parity_eq {N : ℕ} (a : Fin 3 → Fin N) :
    ((parity a).toNat : ℤ) = (∑ k, lower a k) % 2 := by
  rcases Int.emod_two_eq_zero_or_one (∑ k, lower a k) with h | h <;> simp [parity, h]

private theorem signedSum_latticeVertex {N : ℕ} (i : CellIndex N) (b : Fin 4)
    (d : Fin 3 → Bool) :
    signedSum d (latticeVertex i b) =
      signedSum d (lower i.1) + signedSum d (vertexBit (parity i.1) i.2 b) :=
  signedSum_add d _ _

private theorem signedSum_vertexBit_bounds (p : Bool) (j : FiveTetrahedralCube.CellIndex)
    (b : Fin 4) (d : Fin 3 → Bool) :
    -3 ≤ signedSum d (vertexBit p j b) ∧ signedSum d (vertexBit p j b) ≤ 3 := by
  have h (k : Fin 3) :
      -1 ≤ signedTerm (d k) (vertexBit p j b k) ∧
        signedTerm (d k) (vertexBit p j b k) ≤ 1 := by
    rcases vertexBit_cases p j b k with h | h <;> cases hd : d k <;>
      norm_num [h, hd, signedTerm]
  simp only [signedSum, Fin.sum_univ_three]
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  omega

private theorem diagonal_table :
    ∀ (p : Bool) (d : Fin 3 → Bool) (r : Fin 7) (j : FiveTetrahedralCube.CellIndex),
      (((r : ℕ) : ℤ) - 3 + (p.toNat : ℤ)) % 2 = 1 →
      (∀ b, (r : ℕ) - (3 : ℤ) ≤ signedSum d (vertexBit p j b)) ∨
        (∀ b, signedSum d (vertexBit p j b) ≤ (r : ℕ) - (3 : ℤ)) := by
  decide

private theorem diagonal_vertex_sign {N : ℕ} (i : CellIndex N)
    (d : Fin 3 → Bool) (t : ℤ) (ht : t % 2 = 1) :
    (∀ b, t ≤ signedSum d (latticeVertex i b)) ∨
      (∀ b, signedSum d (latticeVertex i b) ≤ t) := by
  let r := t - signedSum d (lower i.1)
  have hp : (r + ((parity i.1).toNat : ℤ)) % 2 = 1 := by
    have hd := signedSum_emod d (lower i.1)
    rw [parity_eq]
    dsimp only [r]
    omega
  by_cases hl : r < -3
  · left
    intro b
    rw [signedSum_latticeVertex]
    have hb := (signedSum_vertexBit_bounds (parity i.1) i.2 b d).1
    dsimp only [r] at hl
    omega
  by_cases hu : 3 < r
  · right
    intro b
    rw [signedSum_latticeVertex]
    have hb := (signedSum_vertexBit_bounds (parity i.1) i.2 b d).2
    dsimp only [r] at hu
    omega
  let q : Fin 7 := ⟨(r + 3).toNat, by omega⟩
  have hq : ((q : ℕ) : ℤ) - 3 = r := by
    change ((r + 3).toNat : ℤ) - 3 = r
    omega
  have h := diagonal_table (parity i.1) d q i.2 (by rwa [hq])
  rw [hq] at h
  rcases h with h | h
  · left
    intro b
    rw [signedSum_latticeVertex]
    have hb := h b
    dsimp only [r] at hb
    omega
  · right
    intro b
    rw [signedSum_latticeVertex]
    have hb := h b
    dsimp only [r] at hb
    omega

private theorem axis_vertex_sign {N : ℕ} (i : CellIndex N) (k : Fin 3) (t : ℤ) :
    (∀ b, t ≤ latticeVertex i b k) ∨ (∀ b, latticeVertex i b k ≤ t) := by
  by_cases h : t ≤ lower i.1 k
  · left
    intro b
    rcases vertexBit_cases (parity i.1) i.2 b k with hb | hb <;>
      simp only [latticeVertex, hb] <;> omega
  · right
    intro b
    rcases vertexBit_cases (parity i.1) i.2 b k with hb | hb <;>
      simp only [latticeVertex, hb] <;> omega

private def cornerBit (p : Bool) (i : Fin 4) (k : Fin 3) : ℤ :=
  flipCoord p k (FiveTetrahedralCube.cornerCoord i k)

private def cornerDirection (p : Bool) (i : Fin 4) (k : Fin 3) : Bool :=
  decide (cornerBit p i k = 1)

private def latticeCorner {N : ℕ} (a : Fin 3 → Fin N) (i : Fin 4) (k : Fin 3) : ℤ :=
  lower a k + cornerBit (parity a) i k

private theorem cornerBit_parity :
    ∀ (p : Bool) (i : Fin 4), (∑ k, cornerBit p i k) % 2 = (p.toNat : ℤ) := by
  decide

private theorem latticeCorner_even {N : ℕ} (a : Fin 3 → Fin N) (i : Fin 4) :
    (∑ k, latticeCorner a i k) % 2 = 0 := by
  unfold latticeCorner
  rw [Finset.sum_add_distrib, Int.add_emod]
  simp only [cornerBit_parity, parity_eq]
  omega

private theorem refCorner_cases : ∀ (i : Fin 4) (k : Fin 3),
    FiveTetrahedralCube.cornerCoord i k = 0 ∨ FiveTetrahedralCube.cornerCoord i k = 1 := by
  decide

private theorem scaledCornerLocal_vertex {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (a : Fin 3 → Fin N) (i : Fin 4) (j : CellIndex (m * N)) (b : Fin 4) (k : Fin 3) :
    (m : ℝ) * FiveTetrahedralCube.cornerLocal i (localPoint hN a (vertex (Nat.mul_pos hm hN) j b))
          k =
      (signedTerm (cornerDirection (parity a) i k)
        (latticeVertex j b k - (m : ℤ) * latticeCorner a i k) : ℝ) := by
  let x := vertex (Nat.mul_pos hm hN) j b
  have hx := latticeVertex_eq (Nat.mul_pos hm hN) j b k
  change (↑(m * N) : ℝ) * x k = (latticeVertex j b k : ℝ) at hx
  rw [Nat.cast_mul] at hx
  change (m : ℝ) * FiveTetrahedralCube.cornerLocal i (localPoint hN a x) k = _
  rw [FiveTetrahedralCube.cornerLocal, localPoint_apply]
  rcases refCorner_cases i k with hc | hc <;>
    by_cases hf : flips (parity a) k <;>
    simp [relativeCoord, signedTerm, cornerDirection, latticeCorner, cornerBit,
      flipCoord, FiveTetrahedralCube.cornerSign, hc, hf] <;> nlinarith only [hx]

private theorem scaledCornerDistance_vertex {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (a : Fin 3 → Fin N) (i : Fin 4) (j : CellIndex (m * N)) (b : Fin 4) :
    (m : ℝ) * (FiveTetrahedralCube.cornerDistance i
        (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) - 1) =
      ((signedSum (cornerDirection (parity a) i) (latticeVertex j b) -
        (m : ℤ) * (signedSum (cornerDirection (parity a) i) (latticeCorner a i) + 1) : ℤ) : ℝ) := by
  rw [FiveTetrahedralCube.cornerDistance_eq_sum, mul_sub, Finset.mul_sum, mul_one]
  have hsum : (∑ k, (m : ℝ) * FiveTetrahedralCube.cornerLocal i
      (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k) =
      ∑ k, (signedTerm (cornerDirection (parity a) i k)
        (latticeVertex j b k - (m : ℤ) * latticeCorner a i k) : ℝ) :=
    Finset.sum_congr rfl fun k _ => scaledCornerLocal_vertex hm hN a i j b k
  rw [hsum, ← Int.cast_sum, ← show ((m : ℤ) : ℝ) = m by simp, ← Int.cast_sub]
  congr 1
  change signedSum (cornerDirection (parity a) i)
    (fun k => latticeVertex j b k - (m : ℤ) * latticeCorner a i k) - (m : ℤ) = _
  rw [signedSum_sub, signedSum_mul]
  ring

private theorem cornerDiagonal_sign {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hodd : (m : ℤ) % 2 = 1) (a : Fin 3 → Fin N) (i : Fin 4) (j : CellIndex (m * N)) :
    (∀ b, 1 ≤ FiveTetrahedralCube.cornerDistance i
      (localPoint hN a (vertex (Nat.mul_pos hm hN) j b))) ∨
    (∀ b, FiveTetrahedralCube.cornerDistance i
      (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) ≤ 1) := by
  let d := cornerDirection (parity a) i
  let t : ℤ := (m : ℤ) * (signedSum d (latticeCorner a i) + 1)
  have ht : t % 2 = 1 := by
    dsimp only [t]
    rw [Int.mul_emod, hodd, one_mul, Int.add_emod, signedSum_emod, latticeCorner_even]
    norm_num
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  rcases diagonal_vertex_sign j d t ht with h | h
  · left
    intro b
    have hb : 0 ≤ ((signedSum d (latticeVertex j b) - t : ℤ) : ℝ) := by
      exact_mod_cast sub_nonneg.mpr (h b)
    change 0 ≤ ((signedSum (cornerDirection (parity a) i) (latticeVertex j b) -
      (m : ℤ) * (signedSum (cornerDirection (parity a) i) (latticeCorner a i) + 1) : ℤ) : ℝ) at hb
    rw [← scaledCornerDistance_vertex hm hN] at hb
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hpos).1 hb)
  · right
    intro b
    have hb : ((signedSum d (latticeVertex j b) - t : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast sub_nonpos.mpr (h b)
    change ((signedSum (cornerDirection (parity a) i) (latticeVertex j b) -
      (m : ℤ) * (signedSum (cornerDirection (parity a) i) (latticeCorner a i) + 1) : ℤ) :
        ℝ) ≤ 0 at hb
    rw [← scaledCornerDistance_vertex hm hN] at hb
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hb hpos)

private theorem cornerAxis_sign {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (a : Fin 3 → Fin N) (i : Fin 4) (j : CellIndex (m * N)) (k : Fin 3) :
    (∀ b, 0 ≤ FiveTetrahedralCube.cornerLocal i
      (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k) ∨
    (∀ b, FiveTetrahedralCube.cornerLocal i
      (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k ≤ 0) := by
  let t : ℤ := (m : ℤ) * latticeCorner a i k
  let s := cornerDirection (parity a) i k
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hscale (b : Fin 4) := scaledCornerLocal_vertex hm hN a i j b k
  change ∀ b, (m : ℝ) * FiveTetrahedralCube.cornerLocal i
    (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k =
      (signedTerm s (latticeVertex j b k - t) : ℝ) at hscale
  have hp (h : ∀ b, 0 ≤ signedTerm s (latticeVertex j b k - t)) :
      ∀ b, 0 ≤ FiveTetrahedralCube.cornerLocal i
        (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k := by
    intro b
    apply (mul_nonneg_iff_of_pos_left hpos).1
    rw [hscale]
    exact_mod_cast h b
  have hn (h : ∀ b, signedTerm s (latticeVertex j b k - t) ≤ 0) :
      ∀ b, FiveTetrahedralCube.cornerLocal i
        (localPoint hN a (vertex (Nat.mul_pos hm hN) j b)) k ≤ 0 := by
    intro b
    apply nonpos_of_mul_nonpos_right _ hpos
    rw [hscale]
    exact_mod_cast h b
  rcases axis_vertex_sign j k t with h | h <;> cases hs : s
  · exact Or.inl (hp fun b => by simpa [signedTerm, hs] using sub_nonneg.mpr (h b))
  · exact Or.inr (hn fun b => by simpa [signedTerm, hs] using sub_nonneg.mpr (h b))
  · exact Or.inr (hn fun b => by simpa [signedTerm, hs] using sub_nonpos.mpr (h b))
  · exact Or.inl (hp fun b => by simpa [signedTerm, hs] using sub_nonpos.mpr (h b))

/-- Each coarse affine barycentric weight has a common weak sign on the
vertices of every fine parity tetrahedron under an odd refinement stride. -/
private theorem weight_vertex_sign_mul {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hodd : (m : ℤ) % 2 = 1) (i : CellIndex N) (j : CellIndex (m * N)) (a : Fin 4) :
    (∀ b, 0 ≤ W (linear hN i) (origin hN i) (vertex (Nat.mul_pos hm hN) j b) a) ∨
      (∀ b, W (linear hN i) (origin hN i) (vertex (Nat.mul_pos hm hN) j b) a ≤ 0) := by
  rcases i with ⟨u, i⟩
  simp only [weight_eq]
  cases i with
  | none =>
    simp only [FiveTetrahedralCube.central_weight]
    rcases cornerDiagonal_sign hm hN hodd u a j with h | h
    · exact Or.inl fun b => by linarith only [h b]
    · exact Or.inr fun b => by linarith only [h b]
  | some i =>
    refine Fin.cases ?_ (fun k => ?_) a
    · simp only [FiveTetrahedralCube.corner_weight_zero]
      rcases cornerDiagonal_sign hm hN hodd u i j with h | h
      · exact Or.inr fun b => by linarith only [h b]
      · exact Or.inl fun b => by linarith only [h b]
    · simpa only [tetrahedralAffineWeight_succ, FiveTetrahedralCube.corner_pullback]
        using cornerAxis_sign hm hN u i j k

/-- Each coarse affine barycentric weight has a common weak sign on every
fine tetrahedron's vertices when the fine count is an odd multiple of the coarse count. -/
theorem weight_vertex_sign_of_odd_stride {m N M : ℕ} (hm : 0 < m)
    (hodd : (m : ℤ) % 2 = 1) (hN : 0 < N) (hM : 0 < M) (hMN : M = m * N)
    (i : CellIndex N) (j : CellIndex M) (a : Fin 4) :
    (∀ b, 0 ≤ W (linear hN i) (origin hN i) (vertex hM j b) a) ∨
      (∀ b, W (linear hN i) (origin hN i) (vertex hM j b) a ≤ 0) := by
  subst M
  exact weight_vertex_sign_mul hm hN hodd i j a

end
end ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube
