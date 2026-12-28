/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRank.MubFourier
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Main Theorems: `ZV01` (`p = 3` Simplex Formula & Explicit Witness) and `ZV02` (All Odd Primes)

Proves:
1. `cyclicPRootFinite_three` (unconditional proof that there are finitely many cyclic 3-roots). It
   rests on `cyclic3_root_classification`, which shows by Vieta's formulas that every cyclic 3-root
   is a permutation of `(1, ζ_3, ζ_3²)`.
2. `zv01_p3_simplex_mixed_unitary_rank` (Theorem 4 — unconditional exact formula
   `6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1))` for every strictly
   positive real `2 × 3` array `w` with sum `1`).
3. `zv01_p3_explicit_rank_five` (Theorem 5 — unconditional explicit rational witness
   `(1, 2, 2, 1, 2, 2) / 10` attaining mixed-unitary rank `5`).
4. `zv02_odd_prime_mixed_unitary_rank` (Theorem 6 — all odd primes `p`, parameterized solely by
   the atomic external citation hypothesis `CyclicPRootFinite p`, Haagerup arXiv:0803.2629 Thm. 3.5).
-/

@[expose] public section

namespace SchurMixedUnitaryRank

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Elementary Vieta classification of cyclic 3-roots and `p = 3` bi-unimodular atoms -/

lemma zeta3_pow_three : (zeta 3) ^ 3 = 1 :=
  zeta_pow_p 3 (by decide)

lemma zeta3_sum_zero : 1 + zeta 3 + (zeta 3) ^ 2 = 0 := by
  have h := sum_zeta_zpow 3 (by decide) 1
  have hndvd : ¬ ((3 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
  simp only [hndvd, ↓reduceIte, one_mul, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Int.ofNat_zero, Int.ofNat_one, zpow_zero, zpow_one] at h
  have h2 : (zeta 3) ^ ((2 : ℕ) : ℤ) = (zeta 3) ^ 2 := zpow_natCast _ 2
  rw [h2] at h
  exact h

private lemma cube_sub_one_eq (u : ℂ) :
    u ^ 3 - 1 = (u - 1) * (u - zeta 3) * (u - (zeta 3) ^ 2) := by
  have h3 := zeta3_pow_three
  have hs := zeta3_sum_zero
  linear_combination (u ^ 2 - u * zeta 3) * hs + h3

lemma eq_one_or_zeta3_of_cube_eq_one {u : ℂ} (hu : u ^ 3 = 1) :
    u = 1 ∨ u = zeta 3 ∨ u = (zeta 3) ^ 2 := by
  have h0 : (u - 1) * (u - zeta 3) * (u - (zeta 3) ^ 2) = 0 := by
    rw [← cube_sub_one_eq, hu, sub_self]
  rcases mul_eq_zero.mp h0 with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

lemma cyclic3_root_classification {z : Fin 3 → ℂ}
    (h1 : z 0 + z 1 + z 2 = 0)
    (h2 : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0)
    (h3 : z 0 * z 1 * z 2 = 1) :
    (z 0 = 1 ∨ z 0 = zeta 3 ∨ z 0 = (zeta 3) ^ 2) ∧
    (z 1 = 1 ∨ z 1 = zeta 3 ∨ z 1 = (zeta 3) ^ 2) ∧
    (z 2 = 1 ∨ z 2 = zeta 3 ∨ z 2 = (zeta 3) ^ 2) ∧
    z 0 ≠ z 1 ∧ z 1 ≠ z 2 ∧ z 0 ≠ z 2 := by
  have hpoly : ∀ u : ℂ, (u - z 0) * (u - z 1) * (u - z 2) = u ^ 3 - 1 := by
    intro u
    linear_combination -u ^ 2 * h1 + u * h2 - h3
  have hc0 : (z 0) ^ 3 = 1 := by
    have := hpoly (z 0); simp at this; exact sub_eq_zero.mp this.symm
  have hc1 : (z 1) ^ 3 = 1 := by
    have := hpoly (z 1); simp at this; exact sub_eq_zero.mp this.symm
  have hc2 : (z 2) ^ 3 = 1 := by
    have := hpoly (z 2); simp at this; exact sub_eq_zero.mp this.symm
  have h01 : z 0 ≠ z 1 := by
    intro heq
    have hz2 : z 2 = -2 * z 0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z 0 * z 1 * z 2 := h3.symm
        _ = z 0 * z 0 * (-2 * z 0) := by rw [← heq, hz2]
        _ = -2 * (z 0) ^ 3 := by ring
        _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  have h12 : z 1 ≠ z 2 := by
    intro heq
    have hz0 : z 0 = -2 * z 1 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z 0 * z 1 * z 2 := h3.symm
        _ = (-2 * z 1) * z 1 * z 1 := by rw [hz0, ← heq]
        _ = -2 * (z 1) ^ 3 := by ring
        _ = -2 := by rw [hc1]; ring
    norm_num at hcontra
  have h02 : z 0 ≠ z 2 := by
    intro heq
    have hz1 : z 1 = -2 * z 0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z 0 * z 1 * z 2 := h3.symm
        _ = z 0 * (-2 * z 0) * z 0 := by rw [hz1, ← heq]
        _ = -2 * (z 0) ^ 3 := by ring
        _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  exact ⟨eq_one_or_zeta3_of_cube_eq_one hc0, eq_one_or_zeta3_of_cube_eq_one hc1,
    eq_one_or_zeta3_of_cube_eq_one hc2, h01, h12, h02⟩

/-- Unconditional proof of `CyclicPRootFinite 3` (finitely many cyclic 3-roots in `ℂ³`). -/
theorem cyclicPRootFinite_three : CyclicPRootFinite 3 := by
  let S : Set ℂ := {1, zeta 3, (zeta 3) ^ 2}
  have hS : S.Finite := by simp [S]
  have hPi : { z : Fin 3 → ℂ | ∀ i : Fin 3, z i ∈ S }.Finite := by
    have h := Set.Finite.pi (t := fun _ : Fin 3 => S) (fun _ => hS)
    have heq : (Set.univ.pi fun _ : Fin 3 => S) = { z : Fin 3 → ℂ | ∀ i : Fin 3, z i ∈ S } := by
      ext z; simp
    rwa [heq] at h
  refine hPi.subset ?_
  rintro z ⟨hm, hprod⟩
  have h1 : z 0 + z 1 + z 2 = 0 := by
    have := hm 1 (by decide) (by decide)
    simpa [Fin.sum_univ_three, Finset.prod_range_one] using this
  have h2 : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0 := by
    have := hm 2 (by decide) (by decide)
    simpa [Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_one] using this
  have h3 : z 0 * z 1 * z 2 = 1 := by
    simpa [Fin.prod_univ_three] using hprod
  rcases cyclic3_root_classification h1 h2 h3 with ⟨hc0, hc1, hc2, _, _, _⟩
  intro i
  fin_cases i
  · simpa [S] using hc0
  · simpa [S] using hc1
  · simpa [S] using hc2

private lemma mubVec3_eq_triple (t j : ℕ) (v0 v1 v2 : ℂ)
    (h0 : mubVec 3 t j 0 = v0) (h1 : mubVec 3 t j 1 = v1) (h2 : mubVec 3 t j 2 = v2)
    (c : Fin 3 → ℂ) (hc0 : c 0 = v0) (hc1 : c 1 = v1) (hc2 : c 2 = v2) :
    c = mubVec 3 t j := by
  ext i
  fin_cases i
  · exact hc0.trans h0.symm
  · exact hc1.trans h1.symm
  · exact hc2.trans h2.symm

/-- Every unimodular atom vector `x ∈ 𝕋^6 ∩ range (qFrame 3)ᴴ` produces one of the exact 6
MUB correlation atoms `mubAtomMat 3 (t + 1) j`. -/
lemma p3_admissible_atom_eq_mubAtomMat
    (x : Fin 6 → ℂ) (hx_unim : ∀ m, ‖x m‖ = 1)
    (c : Fin 3 → ℂ) (hx_eq : x = (qFrame 3)ᴴ.mulVec c) :
    ∃ (t : Fin 2) (j : Fin 3),
      Matrix.vecMulVec x (star x) = mubAtomMat 3 (t.val + 1) j.val := by
  have hc0_norm : ‖c 0‖ = 1 := by
    let z0 : Fin 3 := 0
    have h := hx_unim ⟨z0.val, by decide⟩
    rw [hx_eq] at h
    have h0 : (qFrame 3)ᴴ.mulVec c ⟨z0.val, by decide⟩ = c z0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single z0]
      · simp [qFrame_topLeft]
      · intro z _ hz0; simp [qFrame_topLeft, hz0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [h0] at h
  let α : ℂ := star (c 0)
  have hα_norm : ‖α‖ = 1 := by rw [norm_star, hc0_norm]
  let c' : Fin 3 → ℂ := α • c
  have hc'0 : c' 0 = 1 := by
    simp only [c', Pi.smul_apply, smul_eq_mul, α]
    exact star_mul_eq_one_of_norm_eq_one hc0_norm
  have hc'_unim : ∀ m : Fin 6, ‖(qFrame 3)ᴴ.mulVec c' m‖ = 1 := by
    intro m
    have hmul : (qFrame 3)ᴴ.mulVec c' m = α * x m := by
      rw [hx_eq]
      simp [c', Matrix.mulVec_smul]
    rw [hmul, norm_mul, hα_norm, one_mul]
    exact hx_unim m
  have hmat_eq :
      Matrix.vecMulVec x (star x) =
        Matrix.vecMulVec ((qFrame 3)ᴴ.mulVec c') (star ((qFrame 3)ᴴ.mulVec c')) := by
    ext m l
    have hm : (qFrame 3)ᴴ.mulVec c' m = α * x m := by rw [hx_eq]; simp [c', Matrix.mulVec_smul]
    have hl : (qFrame 3)ᴴ.mulVec c' l = α * x l := by rw [hx_eq]; simp [c', Matrix.mulVec_smul]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hm, hl, star_mul]
    calc
      x m * star (x l)
          = (α * star α) * (x m * star (x l)) := by
            rw [mul_star_eq_one_of_norm_eq_one hα_norm, one_mul]
      _ = α * x m * (star (x l) * star α) := by ring
  have hc'_norm : ∀ z : Fin 3, ‖c' z‖ = 1 := by
    intro z
    have h := hc'_unim ⟨z.val, by omega⟩
    have hz : (qFrame 3)ᴴ.mulVec c' ⟨z.val, by omega⟩ = c' z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single z]
      · simp [qFrame_topLeft]
      · intro w _ hwz; simp [qFrame_topLeft, hwz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hz] at h
  rcases bjorckMap_is_cyclicPRoot 3 (by decide) c' hc'_unim with ⟨hm, hprod⟩
  let z := bjorckMap 3 c'
  have h1 : z 0 + z 1 + z 2 = 0 := by
    have := hm 1 (by decide) (by decide)
    simpa [z, Fin.sum_univ_three, Finset.prod_range_one] using this
  have h2 : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0 := by
    have := hm 2 (by decide) (by decide)
    simpa [z, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_one] using this
  have h3 : z 0 * z 1 * z 2 = 1 := by
    simpa [z, Fin.prod_univ_three] using hprod
  rcases cyclic3_root_classification h1 h2 h3 with ⟨hz0, hz1, hz2, h01, h12, h02⟩
  have hc'1 : c' 1 = z 0 := by
    simp [z, bjorckMap, hc'0]
  have hc'2 : c' 2 = z 0 * z 1 := by
    have hstep : z 1 = c' 2 * star (c' 1) := rfl
    calc
      c' 2 = c' 2 * (star (c' 1) * c' 1) := by
            rw [star_mul_eq_one_of_norm_eq_one (hc'_norm 1), mul_one]
      _ = (c' 2 * star (c' 1)) * c' 1 := by ring
      _ = z 1 * z 0 := by rw [← hstep, hc'1]
      _ = z 0 * z 1 := mul_comm _ _
  have hfinish : ∀ (t : Fin 2) (j : Fin 3), c' = mubVec 3 (t.val + 1) j.val →
      ∃ (t' : Fin 2) (j' : Fin 3),
        Matrix.vecMulVec x (star x) = mubAtomMat 3 (t'.val + 1) j'.val := by
    intro t j hce
    refine ⟨t, j, ?_⟩
    rw [hmat_eq, hce, ← mubAtomVec_eq_qFrame_mulVec]
    rfl
  have hω3 := zeta3_pow_three
  have hω4 : (zeta 3) ^ 4 = zeta 3 := by
    calc (zeta 3) ^ 4 = (zeta 3) ^ 3 * zeta 3 := by ring
    _ = zeta 3 := by rw [hω3, one_mul]
  have hω6 : (zeta 3) ^ 6 = 1 := by
    calc (zeta 3) ^ 6 = ((zeta 3) ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hω3, one_pow]
  have hω8 : (zeta 3) ^ 8 = (zeta 3) ^ 2 := by
    calc (zeta 3) ^ 8 = ((zeta 3) ^ 3) ^ 2 * (zeta 3) ^ 2 := by ring
    _ = (zeta 3) ^ 2 := by rw [hω3, one_pow, one_mul]
  have hω10 : (zeta 3) ^ 10 = zeta 3 := by
    calc (zeta 3) ^ 10 = ((zeta 3) ^ 3) ^ 3 * zeta 3 := by ring
    _ = zeta 3 := by rw [hω3, one_pow, one_mul]
  have hω12 : (zeta 3) ^ 12 = 1 := by
    calc (zeta 3) ^ 12 = ((zeta 3) ^ 3) ^ 4 := by ring
    _ = 1 := by rw [hω3, one_pow]
  rcases hz0 with e0 | e0 | e0 <;> rcases hz1 with e1 | e1 | e1 <;> rcases hz2 with e2 | e2 | e2
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e1.trans e2.symm) h12
  · -- (1, ω, ω²) -> (1, 1, ω) = mubVec 3 2 1
    apply hfinish 1 1
    apply mubVec3_eq_triple 2 1 1 1 (zeta 3)
    · simp [mubVec]
    · simp [mubVec, hω3]
    · simp [mubVec, hω10]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, one_mul]
  · exact absurd (e0.trans e2.symm) h02
  · -- (1, ω², ω) -> (1, 1, ω²) = mubVec 3 1 2
    apply hfinish 0 2
    apply mubVec3_eq_triple 1 2 1 1 ((zeta 3) ^ 2)
    · simp [mubVec]
    · simp [mubVec, hω3]
    · simp [mubVec, hω8]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, one_mul]
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e0.trans e2.symm) h02
  · -- (ω, 1, ω²) -> (1, ω, ω) = mubVec 3 1 0
    apply hfinish 0 0
    apply mubVec3_eq_triple 1 0 1 (zeta 3) (zeta 3)
    · simp [mubVec]
    · simp [mubVec]
    · simp [mubVec, hω4]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, mul_one]
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · -- (ω, ω², 1) -> (1, ω, 1) = mubVec 3 2 2
    apply hfinish 1 2
    apply mubVec3_eq_triple 2 2 1 (zeta 3) 1
    · simp [mubVec]
    · simp [mubVec, hω4]
    · simp [mubVec, hω12]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1]; calc zeta 3 * (zeta 3) ^ 2 = (zeta 3) ^ 3 := by ring
      _ = 1 := hω3
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · -- (ω², 1, ω) -> (1, ω², ω²) = mubVec 3 2 0
    apply hfinish 1 0
    apply mubVec3_eq_triple 2 0 1 ((zeta 3) ^ 2) ((zeta 3) ^ 2)
    · simp [mubVec]
    · simp [mubVec]
    · simp [mubVec, hω8]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, mul_one]
  · exact absurd (e0.trans e2.symm) h02
  · -- (ω², ω, 1) -> (1, ω², 1) = mubVec 3 1 1
    apply hfinish 0 1
    apply mubVec3_eq_triple 1 1 1 ((zeta 3) ^ 2) 1
    · simp [mubVec]
    · simp [mubVec]
    · simp [mubVec, hω6]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1]; calc (zeta 3) ^ 2 * zeta 3 = (zeta 3) ^ 3 := by ring
      _ = 1 := hω3
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01

/-! ### Section 2: Theorem 4 (`zv01_p3_simplex_mixed_unitary_rank`) and Theorem 5 (`zv01_p3_explicit_rank_five`) -/

private lemma card_pos_shift_eq {n : ℕ} (v : Fin n → ℝ) (m : ℝ)
    (hm_mem : ∃ j : Fin n, v j = m) (hm_le : ∀ j : Fin n, m ≤ v j) :
    (Finset.univ.filter fun j : Fin n => 0 < v j - m).card = n - minMultiplicity v := by
  classical
  have hmin_iff : ∀ j : Fin n, (∀ j' : Fin n, v j ≤ v j') ↔ v j = m := by
    intro j
    constructor
    · intro hle
      rcases hm_mem with ⟨j₀, hj₀⟩
      exact le_antisymm (hj₀ ▸ hle j₀) (hm_le j)
    · intro hEq j'
      rw [hEq]
      exact hm_le j'
  have hpos_iff : ∀ j : Fin n, 0 < v j - m ↔ ¬ (∀ j' : Fin n, v j ≤ v j') := by
    intro j
    rw [hmin_iff j]
    constructor
    · intro h heq; linarith
    · intro hne
      have hlt : m < v j := lt_of_le_of_ne (hm_le j) (Ne.symm hne)
      linarith
  have hcompl :
      (Finset.univ.filter fun j : Fin n => 0 < v j - m) =
        (Finset.univ.filter fun j : Fin n => ∀ j' : Fin n, v j ≤ v j')ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact hpos_iff j
  rw [hcompl, Finset.card_compl, Fintype.card_fin]
  rfl

/-- Theorem 4 (`ZV01` — proved unconditionally with zero external hypotheses):
For `p = 3` and every strictly positive probability weight vector `w` on
`Fin 2 × Fin 3`, `B = mubChannelMatrix 3 w` is a `6 × 6` correlation matrix of
Choi rank `3`, operator-system dimension `5`, and exact mixed-unitary rank
`6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1))`. -/
theorem zv01_p3_simplex_mixed_unitary_rank
    (w : Fin 2 → Fin 3 → ℝ)
    (hw_pos : ∀ t j, 0 < w t j)
    (hw_sum : ∑ t : Fin 2, ∑ j : Fin 3, w t j = 1) :
    IsCorrelationMatrix (mubChannelMatrix 3 w) ∧
    (mubChannelMatrix 3 w).rank = 3 ∧
    (hadamard (mubChannelMatrix 3 w) ((mubChannelMatrix 3 w).map star)).rank = 5 ∧
    IsMixedUnitaryRank (mubChannelMatrix 3 w)
      (6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1))) := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hcorr : IsCorrelationMatrix (mubChannelMatrix 3 w) :=
    mubChannelMatrix_isCorrelation 3 hp3 (by decide) w (fun t j => le_of_lt (hw_pos t j)) hw_sum
  have hrank : (mubChannelMatrix 3 w).rank = 3 :=
    mubChannelMatrix_rank_eq 3 hp3 (by decide) w hw_pos
  have hopsys : (hadamard (mubChannelMatrix 3 w) ((mubChannelMatrix 3 w).map star)).rank = 5 := by
    simpa using mubChannelMatrix_opSys_rank_eq 3 hp3 (by decide) w hw_pos
  refine ⟨hcorr, hrank, hopsys, ?_⟩
  -- Define the real linear map from 6 weights to 6×6 matrices
  let T : (Fin 2 × Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℂ :=
    { toFun := fun d => ∑ tj : Fin 2 × Fin 3, (d tj : ℂ) • mubAtomMat 3 (tj.1.val + 1) tj.2.val
      map_add' := fun d₁ d₂ => by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r d => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul,
          real_smul_matrix_eq_complex_smul, Finset.smul_sum, smul_smul] }
  have hTw : T (fun tj => w tj.1 tj.2) = mubChannelMatrix 3 w := by
    dsimp [T, mubChannelMatrix]
    exact Fintype.sum_prod_type _
  let d₀ : Fin 2 × Fin 3 → ℝ := fun tj => if tj.1 = 0 then 1 else -1
  have hd₀_ker : d₀ ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    dsimp [T]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ j : Fin 3, (d₀ (0, j) : ℂ) • mubAtomMat 3 1 j.val =
        (qFrame 3)ᴴ * ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * qFrame 3 := by
      simp only [d₀, ↓reduceIte, Complex.ofReal_one, one_smul, mubAtomMat_eq_qFrame_conj]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [sum_mubVec_outer_eq_p_one 3 (by decide) 1]
      norm_num
    have h1 : ∑ j : Fin 3, (d₀ (1, j) : ℂ) • mubAtomMat 3 2 j.val =
        -((qFrame 3)ᴴ * ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * qFrame 3) := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [d₀, hne, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
        one_smul, Finset.sum_neg_distrib, mubAtomMat_eq_qFrame_conj]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [sum_mubVec_outer_eq_p_one 3 (by decide) 2]
      norm_num
    change (∑ j : Fin 3, (d₀ (0, j) : ℂ) • mubAtomMat 3 1 j.val) +
      (∑ j : Fin 3, (d₀ (1, j) : ℂ) • mubAtomMat 3 2 j.val) = 0
    rw [h0, h1, add_neg_cancel]
  have hd₀_ne : d₀ ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin 2 × Fin 3 → ℝ => f (0, 0)) h
    simp [d₀] at this
  have hrange_T : LinearMap.range T =
      Submodule.span ℝ
        (Set.range fun tj : Fin 2 × Fin 3 => mubAtomMat 3 (tj.1.val + 1) tj.2.val) := by
    apply le_antisymm
    · rintro _ ⟨d, rfl⟩
      dsimp [T]
      refine Submodule.sum_mem _ fun tj _ => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨tj, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨tj, rfl⟩
      refine ⟨fun x => if x = tj then 1 else 0, ?_⟩
      dsimp [T]
      rw [Finset.sum_eq_single tj]
      · simp
      · intro x _ hxtj; simp [hxtj]
      · intro h; exact absurd (Finset.mem_univ tj) h
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange_T, mub_span_finrank_eq 3 hp3 (by decide), Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
    omega
  have hker_eq : LinearMap.ker T = Submodule.span ℝ {d₀} := by
    have hle : Submodule.span ℝ {d₀} ≤ LinearMap.ker T := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hd₀_ker
    have hfin : Module.finrank ℝ (Submodule.span ℝ {d₀}) = Module.finrank ℝ (LinearMap.ker T) := by
      rw [finrank_span_singleton hd₀_ne, hker_dim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  -- Find minima m₁, m₂ of w 0 and w 1
  rcases Finset.exists_min_image Finset.univ (w 0) Finset.univ_nonempty with ⟨j₁, _, hj₁_min⟩
  rcases Finset.exists_min_image Finset.univ (w 1) Finset.univ_nonempty with ⟨j₂, _, hj₂_min⟩
  set m₁ : ℝ := w 0 j₁
  set m₂ : ℝ := w 1 j₂
  have hm₁_pos : 0 < m₁ := hw_pos 0 j₁
  have hm₂_pos : 0 < m₂ := hw_pos 1 j₂
  have hm₁_le : ∀ j : Fin 3, m₁ ≤ w 0 j := fun j => hj₁_min j (Finset.mem_univ j)
  have hm₂_le : ∀ j : Fin 3, m₂ ≤ w 1 j := fun j => hj₂_min j (Finset.mem_univ j)
  -- Helper: given λ with -m₁ ≤ λ ≤ m₂, the shifted weight vector g_λ = w + λ d₀
  let gShift : ℝ → Fin 2 × Fin 3 → ℝ := fun lam tj =>
    w tj.1 tj.2 + lam * d₀ tj
  have hgShift_sum : ∀ lam : ℝ, ∑ tj : Fin 2 × Fin 3, gShift lam tj = 1 := by
    intro lam
    rw [Fintype.sum_prod_type]
    have hdsum : ∑ t : Fin 2, ∑ j : Fin 3, lam * d₀ (t, j) = 0 := by
      rw [Fin.sum_univ_two]
      simp [d₀]
    calc
      ∑ t : Fin 2, ∑ j : Fin 3, (w t j + lam * d₀ (t, j))
          = (∑ t : Fin 2, ∑ j : Fin 3, w t j) + (∑ t : Fin 2, ∑ j : Fin 3, lam * d₀ (t, j)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 1 := by rw [hw_sum, hdsum, add_zero]
  have hgShift_T : ∀ lam : ℝ, T (gShift lam) = mubChannelMatrix 3 w := by
    intro lam
    have hrew : gShift lam = (fun tj => w tj.1 tj.2) + lam • d₀ := by
      ext tj; simp [gShift]
    rw [hrew, map_add, map_smul, LinearMap.mem_ker.mp hd₀_ker, smul_zero, add_zero, hTw]
  -- Support size computation for gShift lam when -m₁ ≤ lam ≤ m₂
  have hcard_gShift : ∀ lam : ℝ, -m₁ ≤ lam → lam ≤ m₂ →
      (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < gShift lam tj).card =
        (if lam = -m₁ then 6 - minMultiplicity (w 0)
         else if lam = m₂ then 6 - minMultiplicity (w 1)
         else 6) := by
    intro lam hlo hhi
    classical
    have hsplit :
        (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < gShift lam tj).card =
          (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + lam).card +
          (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - lam).card := by
      let S0 := Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + lam
      let S1 := Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - lam
      let emb0 : Fin 3 ↪ Fin 2 × Fin 3 := ⟨fun j => (0, j), fun _ _ h => (Prod.mk.inj h).2⟩
      let emb1 : Fin 3 ↪ Fin 2 × Fin 3 := ⟨fun j => (1, j), fun _ _ h => (Prod.mk.inj h).2⟩
      have hcard_eq :
          (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < gShift lam tj) =
            S0.map emb0 ∪ S1.map emb1 := by
        ext ⟨t, j⟩
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
        simp only [Finset.mem_univ, true_and]
        fin_cases t
        · have hlhs : 0 < gShift lam (0, j) ↔ 0 < w 0 j + lam := by
            change 0 < w 0 j + lam * (if (0 : Fin 2) = 0 then 1 else -1) ↔ _
            simp
          change 0 < gShift lam (0, j) ↔
            (∃ a ∈ S0, (0, a) = (0, j)) ∨ (∃ a ∈ S1, (1, a) = (0, j))
          rw [hlhs]
          constructor
          · intro h; left; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
          · rintro (⟨a, ha, heq⟩ | ⟨a, _, heq⟩)
            · have : a = j := (Prod.mk.inj heq).2
              subst this
              exact (Finset.mem_filter.mp ha).2
            · exact absurd (Prod.mk.inj heq).1 (by decide)
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          have hlhs : 0 < gShift lam (1, j) ↔ 0 < w 1 j - lam := by
            change 0 < w 1 j + lam * (if (1 : Fin 2) = 0 then 1 else -1) ↔ _
            simp only [h10, ↓reduceIte, mul_neg, mul_one, sub_eq_add_neg]
          change 0 < gShift lam (1, j) ↔
            (∃ a ∈ S0, (0, a) = (1, j)) ∨ (∃ a ∈ S1, (1, a) = (1, j))
          rw [hlhs]
          constructor
          · intro h; right; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
          · rintro (⟨a, _, heq⟩ | ⟨a, ha, heq⟩)
            · exact absurd (Prod.mk.inj heq).1 (by decide)
            · have : a = j := (Prod.mk.inj heq).2
              subst this
              exact (Finset.mem_filter.mp ha).2
      rw [hcard_eq, Finset.card_union_of_disjoint]
      · simp [S0, S1]
      · rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_map.mp hx0 with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp hx1 with ⟨j', _, h⟩
        have := (Prod.mk.inj h).1
        exact absurd this (by decide)
    rw [hsplit]
    have hmu0_le : minMultiplicity (w 0) ≤ 3 := by
      unfold minMultiplicity
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hmu1_le : minMultiplicity (w 1) ≤ 3 := by
      unfold minMultiplicity
      exact (Finset.card_filter_le _ _).trans (by simp)
    by_cases h1 : lam = -m₁
    · subst h1
      simp only [↓reduceIte]
      have hpart0 : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + -m₁).card =
          3 - minMultiplicity (w 0) := by
        have hfeq : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + -m₁) =
            (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j - m₁) := by
          ext j; simp [sub_eq_add_neg]
        rw [hfeq]
        exact card_pos_shift_eq (w 0) m₁ ⟨j₁, rfl⟩ hm₁_le
      have hpart1 : (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - -m₁).card = 3 := by
        have hall : (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - -m₁) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          linarith [hw_pos 1 j]
        rw [hall]; simp
      rw [hpart0, hpart1]; omega
    · by_cases h2 : lam = m₂
      · subst h2
        simp only [h1, ↓reduceIte]
        have hpart0 : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + m₂).card = 3 := by
          have hall : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + m₂) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            linarith [hw_pos 0 j]
          rw [hall]; simp
        have hpart1 : (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - m₂).card =
            3 - minMultiplicity (w 1) :=
          card_pos_shift_eq (w 1) m₂ ⟨j₂, rfl⟩ hm₂_le
        rw [hpart0, hpart1]; omega
      · simp only [h1, h2, ↓reduceIte]
        have hpart0 : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + lam).card = 3 := by
          have hall : (Finset.univ.filter fun j : Fin 3 => 0 < w 0 j + lam) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hlt : -m₁ < lam := lt_of_le_of_ne hlo (Ne.symm h1)
            linarith [hm₁_le j]
          rw [hall]; simp
        have hpart1 : (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - lam).card = 3 := by
          have hall : (Finset.univ.filter fun j : Fin 3 => 0 < w 1 j - lam) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hlt : lam < m₂ := lt_of_le_of_ne hhi h2
            linarith [hm₂_le j]
          rw [hall]; simp
        rw [hpart0, hpart1]
  -- Combine upper and lower bounds via schur_mixed_unitary_iff_toroidal
  constructor
  · -- Upper bound: construct explicit toroidal decomposition of size 6 - max μ₁ μ₂
    rw [schur_mixed_unitary_iff_toroidal _ hcorr]
    classical
    let lam₀ : ℝ := if minMultiplicity (w 1) ≤ minMultiplicity (w 0) then -m₁ else m₂
    have hlo₀ : -m₁ ≤ lam₀ := by
      dsimp [lam₀]; split_ifs <;> linarith
    have hhi₀ : lam₀ ≤ m₂ := by
      dsimp [lam₀]; split_ifs <;> linarith
    have hnonneg₀ : ∀ tj : Fin 2 × Fin 3, 0 ≤ gShift lam₀ tj := by
      rintro ⟨t, j⟩
      fin_cases t
      · change 0 ≤ w 0 j + lam₀ * (if (0 : Fin 2) = 0 then 1 else -1)
        simp only [↓reduceIte, mul_one]; linarith [hm₁_le j]
      · change 0 ≤ w 1 j + lam₀ * (if (1 : Fin 2) = 0 then 1 else -1)
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [hne, ↓reduceIte, mul_neg, mul_one]; linarith [hm₂_le j]
    let Supp := Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < gShift lam₀ tj
    have hSupp_card : Supp.card = 6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1)) := by
      dsimp [Supp]
      rw [hcard_gShift lam₀ hlo₀ hhi₀]
      by_cases hcmp : minMultiplicity (w 1) ≤ minMultiplicity (w 0)
      · have hlam : lam₀ = -m₁ := by simp [lam₀, hcmp]
        simp [hlam, max_eq_left hcmp]
      · have hlam : lam₀ = m₂ := by simp [lam₀, hcmp]
        have hne : m₂ ≠ -m₁ := by linarith
        simp [hlam, hne, max_eq_right (le_of_not_ge hcmp)]
    let eS : Fin (6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1))) ≃
        { tj : Fin 2 × Fin 3 // tj ∈ Supp } :=
      (Equiv.cast (congrArg Fin hSupp_card.symm)).trans (Finset.equivFin Supp).symm
    have hzero_out : ∀ tj : Fin 2 × Fin 3, tj ∉ Supp → gShift lam₀ tj = 0 := by
      intro tj hnot
      simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hnonneg₀ tj)
    refine ⟨fun a => gShift lam₀ (eS a).val,
      fun a => mubAtomVec 3 ((eS a).val.1.val + 1) (eS a).val.2.val, ?_, ?_, ?_, ?_⟩
    · intro a
      exact (Finset.mem_filter.mp (eS a).property).2
    · calc
        ∑ a, gShift lam₀ (eS a).val
            = ∑ tj : { tj : Fin 2 × Fin 3 // tj ∈ Supp }, gShift lam₀ tj.val :=
              Fintype.sum_equiv eS _ _ (fun _ => rfl)
        _ = ∑ tj ∈ Supp, gShift lam₀ tj := Finset.sum_coe_sort Supp _
        _ = ∑ tj : Fin 2 × Fin 3, gShift lam₀ tj :=
              Finset.sum_subset (Finset.subset_univ _) fun tj _ hnot => hzero_out tj hnot
        _ = 1 := hgShift_sum lam₀
    · intro a m
      exact mub_atoms_unimodular 3 hp3 (by decide) ((eS a).val.1.val + 1) (eS a).val.2.val
        (by omega) (by omega) m
    · rw [← hgShift_T lam₀]
      dsimp [T]
      symm
      calc
        ∑ a, (gShift lam₀ (eS a).val : ℂ) •
              Matrix.vecMulVec (mubAtomVec 3 ((eS a).val.1.val + 1) (eS a).val.2.val)
                (star (mubAtomVec 3 ((eS a).val.1.val + 1) (eS a).val.2.val))
            = ∑ tj : { tj : Fin 2 × Fin 3 // tj ∈ Supp },
                (gShift lam₀ tj.val : ℂ) • mubAtomMat 3 (tj.val.1.val + 1) tj.val.2.val :=
              Fintype.sum_equiv eS _ _ (fun _ => rfl)
        _ = ∑ tj ∈ Supp, (gShift lam₀ tj : ℂ) • mubAtomMat 3 (tj.1.val + 1) tj.2.val :=
              Finset.sum_coe_sort Supp
                (fun tj => (gShift lam₀ tj : ℂ) • mubAtomMat 3 (tj.1.val + 1) tj.2.val)
        _ = ∑ tj : Fin 2 × Fin 3, (gShift lam₀ tj : ℂ) • mubAtomMat 3 (tj.1.val + 1) tj.2.val :=
              Finset.sum_subset (Finset.subset_univ _) fun tj _ hnot => by
                rw [hzero_out tj hnot, Complex.ofReal_zero, zero_smul]
  · -- Lower bound: every mixed-unitary decomposition has length ≥ 6 - max μ₁ μ₂
    intro M hM
    rw [schur_mixed_unitary_iff_toroidal _ hcorr] at hM
    rcases hM with ⟨c, x, hc_pos, hc_sum, hx_unim, hB_eq⟩
    have hqB : (qFrame 3)ᴴ * mubYChannel 3 w * qFrame 3 =
        ∑ a : Fin M, (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
      rw [← mubChannelMatrix_eq_qFrame_conj, hB_eq]
    have hclass : ∀ a : Fin M, ∃ tj : Fin 2 × Fin 3,
        Matrix.vecMulVec (x a) (star (x a)) = mubAtomMat 3 (tj.1.val + 1) tj.2.val := by
      intro a
      have hr := toroidal_atom_in_range_qFrame (mubYChannel 3 w) c x hc_pos hqB a
      rcases p3_admissible_atom_eq_mubAtomMat (x a) (hx_unim a) _ hr with ⟨t, j, htj⟩
      exact ⟨(t, j), htj⟩
    classical
    choose f hf using hclass
    let g : Fin 2 × Fin 3 → ℝ := fun tj => ∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj), c a
    have hg_nonneg : ∀ tj : Fin 2 × Fin 3, 0 ≤ g tj := fun tj =>
      Finset.sum_nonneg fun a _ => le_of_lt (hc_pos a)
    have hTg : T g = mubChannelMatrix 3 w := by
      rw [hB_eq]
      dsimp [T, g]
      calc
        ∑ tj : Fin 2 × Fin 3,
            ((∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj), c a : ℝ) : ℂ) •
              mubAtomMat 3 (tj.1.val + 1) tj.2.val
            = ∑ tj : Fin 2 × Fin 3,
                ∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj),
                  (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
              refine Finset.sum_congr rfl fun tj _ => ?_
              rw [Complex.ofReal_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun a ha => ?_
              have hfa : f a = tj := (Finset.mem_filter.mp ha).2
              rw [hf a, hfa]
        _ = ∑ a : Fin M, (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
              exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (f a)) _
    have hdiff_ker : (g - fun tj => w tj.1 tj.2) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, hTg, hTw, sub_self]
    rw [hker_eq, Submodule.mem_span_singleton] at hdiff_ker
    rcases hdiff_ker with ⟨lam, hlam⟩
    have hg_eq : g = gShift lam := by
      ext tj
      have := congrArg (fun fn : Fin 2 × Fin 3 → ℝ => fn tj) hlam
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
      dsimp [gShift]
      linarith
    have hlo : -m₁ ≤ lam := by
      have h0 := hg_nonneg (0, j₁)
      rw [hg_eq] at h0
      simp only [gShift, d₀, ↓reduceIte, mul_one] at h0
      linarith
    have hhi : lam ≤ m₂ := by
      have h1 := hg_nonneg (1, j₂)
      rw [hg_eq] at h1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [gShift, d₀, hne, ↓reduceIte, mul_neg, mul_one] at h1
      linarith
    have hsupp_sub : (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < g tj) ⊆
        Finset.univ.image f := by
      intro tj htj
      have hpos : 0 < g tj := (Finset.mem_filter.mp htj).2
      have hne : (Finset.univ.filter fun a : Fin M => f a = tj).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [g, hemp] at hpos
      rcases hne with ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    have hcard_le : (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < g tj).card ≤ M := by
      calc
        (Finset.univ.filter fun tj : Fin 2 × Fin 3 => 0 < g tj).card
            ≤ (Finset.univ.image f).card := Finset.card_le_card hsupp_sub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = M := Fintype.card_fin M
    rw [hg_eq, hcard_gShift lam hlo hhi] at hcard_le
    have hlb : 6 - max (minMultiplicity (w 0)) (minMultiplicity (w 1)) ≤
        (if lam = -m₁ then 6 - minMultiplicity (w 0)
         else if lam = m₂ then 6 - minMultiplicity (w 1)
         else 6) := by
      split_ifs <;> omega
    exact hlb.trans hcard_le

/-- Theorem 5 (`ZV01` explicit witness — proved unconditionally with zero external hypotheses):
The explicit rational weight vector `(1, 2, 2, 1, 2, 2) / 10` yields a `6 × 6`
correlation matrix of Choi rank `3`, operator-system dimension `5`, and exact
mixed-unitary rank `5`. -/
theorem zv01_p3_explicit_rank_five :
    IsCorrelationMatrix (mubChannelMatrix 3 zv01WitnessWeights) ∧
    (mubChannelMatrix 3 zv01WitnessWeights).rank = 3 ∧
    (hadamard (mubChannelMatrix 3 zv01WitnessWeights)
      ((mubChannelMatrix 3 zv01WitnessWeights).map star)).rank = 5 ∧
    IsMixedUnitaryRank (mubChannelMatrix 3 zv01WitnessWeights) 5 := by
  have hw_pos : ∀ t j, 0 < zv01WitnessWeights t j := by
    intro t j
    unfold zv01WitnessWeights
    split_ifs <;> norm_num
  have hw_sum : ∑ t : Fin 2, ∑ j : Fin 3, zv01WitnessWeights t j = 1 := by
    simp [Fin.sum_univ_three, zv01WitnessWeights]
    norm_num
  have hmain := zv01_p3_simplex_mixed_unitary_rank zv01WitnessWeights hw_pos hw_sum
  have hmult : ∀ t : Fin 2, minMultiplicity (zv01WitnessWeights t) = 1 := by
    intro t
    unfold minMultiplicity
    classical
    have hfilt : (Finset.univ.filter fun j : Fin 3 =>
        ∀ j' : Fin 3, zv01WitnessWeights t j ≤ zv01WitnessWeights t j') = {0} := by
      ext j
      fin_cases j
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => rfl, fun _ j' => by fin_cases j' <;> norm_num [zv01WitnessWeights]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by have := h 0; norm_num [zv01WitnessWeights] at this,
          fun h => absurd h (by decide)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by have := h 0; norm_num [zv01WitnessWeights] at this,
          fun h => absurd h (by decide)⟩
    rw [hfilt]
    simp
  rw [hmult 0, hmult 1] at hmain
  simpa using hmain

/-! ### Section 3: Theorem 6 (`zv02_odd_prime_mixed_unitary_rank` — all odd primes `p`) -/

/-- Theorem 6 (`ZV02` — all odd primes `p`, parameterized solely by `CyclicPRootFinite p`):
For every odd prime `p` with finitely many cyclic `p`-roots (Haagerup,
arXiv:0803.2629, Theorem 3.5), there exists a strictly positive rational weight
vector `w` summing to `1` whose `2p × 2p` correlation matrix
`mubChannelMatrix p (fun t j => (w t j : ℝ))` has Choi rank `p`, operator-system
dimension `2p - 1`, and exact mixed-unitary rank `(p - 1)^2 + 1` (= `p^2 - 2p + 2`). -/
theorem zv02_odd_prime_mixed_unitary_rank
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hfin : CyclicPRootFinite p) :
    ∃ w : Fin (p - 1) → Fin p → ℚ,
      (∀ t j, 0 < w t j) ∧
      (∑ t : Fin (p - 1), ∑ j : Fin p, w t j = 1) ∧
      IsCorrelationMatrix (mubChannelMatrix p (fun t j => (w t j : ℝ))) ∧
      (mubChannelMatrix p (fun t j => (w t j : ℝ))).rank = p ∧
      (hadamard (mubChannelMatrix p (fun t j => (w t j : ℝ)))
        ((mubChannelMatrix p (fun t j => (w t j : ℝ))).map star)).rank = 2 * p - 1 ∧
      IsMixedUnitaryRank (mubChannelMatrix p (fun t j => (w t j : ℝ))) ((p - 1) ^ 2 + 1) := by
  classical
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < 2 * p := by omega
  set D : ℕ := (p - 1) ^ 2
  have hD_pos : 0 < D := by dsimp [D]; exact pow_pos (by omega) 2
  -- Real span S of all p(p - 1) MUB atoms, of dimension D + 1
  set S : Submodule ℝ (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) :=
    Submodule.span ℝ
      (Set.range fun tj : Fin (p - 1) × Fin p => mubAtomMat p (tj.1.val + 1) tj.2.val)
  have hS_dim : Module.finrank ℝ S = D + 1 := mub_span_finrank_eq p hp hp2
  -- Uniform barycenter B₀ ∈ S
  let Ntot : ℕ := (p - 1) * p
  have hNtot_pos : 0 < Ntot := by dsimp [Ntot]; exact Nat.mul_pos (by omega) hp_pos
  have hNtot_R_ne : (Ntot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNtot_pos)
  let B₀ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
    ((Ntot : ℝ)⁻¹ : ℝ) • ∑ t : Fin (p - 1), ∑ j : Fin p, mubAtomMat p (t.val + 1) j.val
  have hB₀_mem : B₀ ∈ S := by
    dsimp only [B₀]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.subset_span ⟨(t, j), rfl⟩
  have hAtom_00 : ∀ (t : Fin (p - 1)) (j : Fin p),
      (mubAtomMat p (t.val + 1) j.val ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 1 := by
    intro t j
    simp only [mubAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [mul_star_eq_one_of_norm_eq_one
      (mub_atoms_unimodular p hp hp2 (t.val + 1) j.val (by omega) (by omega) ⟨0, hp2_pos⟩),
      Complex.one_re]
  have hB₀_00 : (B₀ ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 1 := by
    dsimp only [B₀]
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply]
    rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [Complex.re_sum, hAtom_00]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : ((p - 1 : ℕ) : ℝ) * (p : ℝ) = (Ntot : ℝ) := by dsimp [Ntot]; push_cast; rfl
    rw [this, inv_mul_cancel₀ hNtot_R_ne]
  -- Real linear functional φ : S →ₗ[ℝ] ℝ given by (M 0 0).re, and its D-dimensional kernel
  let φ : S →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M.1 ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re
      map_add' := fun X Y => by simp
      map_smul' := fun r X => by simp }
  have hφ_B₀ : φ ⟨B₀, hB₀_mem⟩ = 1 := hB₀_00
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • ⟨B₀, hB₀_mem⟩, ?_⟩
    rw [map_smul, hφ_B₀, smul_eq_mul, mul_one]
  have hkerφ_dim : Module.finrank ℝ (LinearMap.ker φ) = D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, hS_dim] at hrn
    omega
  -- Difference vectors diffVec(t, j) = E_{t, j} - B₀ ∈ ker φ span ker φ
  let diffVec : Fin (p - 1) × Fin p → LinearMap.ker φ := fun tj =>
    ⟨⟨mubAtomMat p (tj.1.val + 1) tj.2.val - B₀,
      Submodule.sub_mem _ (Submodule.subset_span ⟨tj, rfl⟩) hB₀_mem⟩, by
      rw [LinearMap.mem_ker]
      change (mubAtomMat p (tj.1.val + 1) tj.2.val ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩ -
        B₀ ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 0
      rw [Complex.sub_re, hAtom_00 tj.1 tj.2, hB₀_00, sub_self]⟩
  have hdiff_span : Submodule.span ℝ (Set.range diffVec) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    -- Express v.1.1 ∈ S as an ℝ-linear combination of the generators E_{t, j}
    have hv_mem : v.1.1 ∈ S := v.1.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    rcases hv_mem with ⟨c, hc⟩
    have hcsum : ∑ tj : Fin (p - 1) × Fin p, c tj = 0 := by
      have h0 : φ v.1 = 0 := LinearMap.mem_ker.mp v.2
      have hval : (v.1.1 ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 0 := h0
      rw [← hc] at hval
      simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum,
        Complex.re_ofReal_mul, hAtom_00, mul_one] at hval
      exact hval
    have hv_eq : v = ∑ tj : Fin (p - 1) × Fin p, c tj • diffVec tj := by
      apply Subtype.ext
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, diffVec, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum, zero_smul, sub_zero, hc]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun tj _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨tj, rfl⟩)
  -- Extract a D-element basis of ker φ from Set.range diffVec
  rcases exists_linearIndependent ℝ (Set.range diffVec) with ⟨s, hs_sub, hs_span, hs_li⟩
  rw [hdiff_span] at hs_span
  have hs_fin : s.Finite := (Set.finite_range diffVec).subset hs_sub
  let sf : Finset (LinearMap.ker φ) := hs_fin.toFinset
  have hsf_coe : (sf : Set (LinearMap.ker φ)) = s := Set.Finite.coe_toFinset hs_fin
  have hsf_card : sf.card = D := by
    let _ : Fintype s := hs_fin.fintype
    have hfr := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, finrank_top, hkerφ_dim] at hfr
    have heq : s ≃ { u : LinearMap.ker φ // u ∈ sf } :=
      Equiv.subtypeEquivRight fun _ => by rw [← hsf_coe]; rfl
    rw [← Fintype.card_coe sf, hfr]
    exact (Fintype.card_congr heq).symm
  let eBasis : Fin D ≃ { u : LinearMap.ker φ // u ∈ sf } :=
    (Equiv.cast (congrArg Fin hsf_card.symm)).trans (Finset.equivFin sf).symm
  have hidx_ex : ∀ k : Fin D, ∃ tj : Fin (p - 1) × Fin p, diffVec tj = (eBasis k).val := by
    intro k
    have hmem : (eBasis k).val ∈ s := by
      rw [← hsf_coe]
      exact (eBasis k).property
    exact hs_sub hmem
  choose idx hidx using hidx_ex
  have hli_idx : LinearIndependent ℝ (fun k : Fin D => diffVec (idx k)) := by
    let eS : Fin D ≃ s := eBasis.trans (Equiv.subtypeEquivRight fun _ => by rw [← hsf_coe]; rfl)
    have hcomp : (fun k : Fin D => diffVec (idx k)) = ((↑) : s → LinearMap.ker φ) ∘ eS := by
      funext k
      exact hidx k
    rw [hcomp]
    exact hs_li.comp eS eS.injective
  have hspan_idx : Submodule.span ℝ (Set.range fun k : Fin D => diffVec (idx k)) = ⊤ := by
    have hrng : Set.range (fun k : Fin D => diffVec (idx k)) = s := by
      ext u
      constructor
      · rintro ⟨k, rfl⟩
        dsimp only
        rw [hidx k, ← hsf_coe]
        exact (eBasis k).property
      · intro hu
        rw [← hsf_coe] at hu
        refine ⟨eBasis.symm ⟨u, hu⟩, ?_⟩
        dsimp only
        rw [hidx, Equiv.apply_symm_apply]
    rw [hrng, hs_span]
  let b : Module.Basis (Fin D) ℝ (LinearMap.ker φ) := Module.Basis.mk hli_idx (le_of_eq hspan_idx.symm)
  -- Finite set of admissible rank-1 atoms AdmFin ⊆ S
  let Adm : Set (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) :=
    { E | ∃ x : Fin (2 * p) → ℂ,
        (∀ m, ‖x m‖ = 1) ∧
        (∃ c : Fin p → ℂ, x = (qFrame p)ᴴ.mulVec c) ∧
        E = Matrix.vecMulVec x (star x) }
  have hAdm_fin : Adm.Finite := admissible_atoms_finite p hp_pos hfin
  let AdmFin : Finset (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) := hAdm_fin.toFinset
  have hAdm_mem_S : ∀ E ∈ AdmFin, E ∈ S := by
    intro E hE
    rcases (hAdm_fin.mem_toFinset).mp hE with ⟨x, hx_unim, ⟨c, rfl⟩, rfl⟩
    exact unimodular_range_atom_mem_mub_span p hp hp2 c hx_unim
  have hAdm_00 : ∀ E ∈ AdmFin, (E ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 1 := by
    intro E hE
    rcases (hAdm_fin.mem_toFinset).mp hE with ⟨x, hx_unim, _, rfl⟩
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    rw [mul_star_eq_one_of_norm_eq_one (hx_unim ⟨0, hp2_pos⟩), Complex.one_re]
  let toKer : ∀ E : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ, E ∈ AdmFin → LinearMap.ker φ :=
    fun E hE =>
      ⟨⟨E - B₀, Submodule.sub_mem _ (hAdm_mem_S E hE) hB₀_mem⟩, by
        rw [LinearMap.mem_ker]
        change (E ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩ - B₀ ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 0
        rw [Complex.sub_re, hAdm_00 E hE, hB₀_00, sub_self]⟩
  -- For every nonempty subset U ⊆ AdmFin with U.card ≤ D, extract a nonzero hyperplane (c_U, d_U)
  let smallSubsets : Finset (Finset (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)) :=
    AdmFin.powerset.filter fun U => U.Nonempty ∧ U.card ≤ D
  have hhyp_ex : ∀ U : { U // U ∈ smallSubsets },
      ∃ (cU : Fin D → ℝ) (dU : ℝ),
        (∃ k : Fin D, cU k ≠ 0) ∧
        (∀ (M : ℕ) (lam : Fin M → ℝ) (E : Fin M → Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)
          (hE_mem : ∀ a, E a ∈ U.1),
          (∑ a : Fin M, lam a = 1) →
          ∀ (q : Fin D → ℝ),
            (B₀ + ∑ k : Fin D, (q k : ℂ) • (mubAtomMat p ((idx k).1.val + 1) (idx k).2.val - B₀)) =
              ∑ a : Fin M, (lam a : ℂ) • E a →
            ∑ k : Fin D, cU k * q k = dU) := by
    rintro ⟨U, hU⟩
    have hU_sub : U ⊆ AdmFin := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hU_ne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
    have hU_card : U.card ≤ D := (Finset.mem_filter.mp hU).2.2
    rcases hU_ne with ⟨E₀, hE₀U⟩
    have hE₀A : E₀ ∈ AdmFin := hU_sub hE₀U
    let v₀ : LinearMap.ker φ := toKer E₀ hE₀A
    let diffKer : ∀ E : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ, E ∈ AdmFin → LinearMap.ker φ :=
      fun E hE =>
        ⟨⟨E - E₀, Submodule.sub_mem _ (hAdm_mem_S E hE) (hAdm_mem_S E₀ hE₀A)⟩, by
          rw [LinearMap.mem_ker]
          change (E ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩ - E₀ ⟨0, hp2_pos⟩ ⟨0, hp2_pos⟩).re = 0
          rw [Complex.sub_re, hAdm_00 E hE, hAdm_00 E₀ hE₀A, sub_self]⟩
    let U' : Finset (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) := U.erase E₀
    let pts : Finset (LinearMap.ker φ) :=
      U'.attach.image fun x => diffKer x.1 (hU_sub (Finset.mem_of_mem_erase x.2))
    have hpts_lt : pts.card < D := by
      calc
        pts.card ≤ U'.attach.card := Finset.card_image_le
        _ = U'.card := Finset.card_attach
        _ = U.card - 1 := Finset.card_erase_of_mem hE₀U
        _ < D := by
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨E₀, hE₀U⟩
          omega
    -- Construct a nonzero linear functional ψ : ker φ →ₗ[ℝ] ℝ vanishing on pts
    let evalPts : (Fin D → ℝ) →ₗ[ℝ] ({ u : LinearMap.ker φ // u ∈ pts } → ℝ) :=
      { toFun := fun c pt => ∑ k : Fin D, c k * b.repr pt.1 k
        map_add' := fun c₁ c₂ => by
          ext pt; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext pt; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    have hex_c : ∃ c : Fin D → ℝ, evalPts c = 0 ∧ c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective evalPts := by
        intro c₁ c₂ hEq
        have hsub : evalPts (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
        exact sub_eq_zero.mp (hall (c₁ - c₂) hsub)
      have hle : Module.finrank ℝ (Fin D → ℝ) ≤
          Module.finrank ℝ ({ u : LinearMap.ker φ // u ∈ pts } → ℝ) := by
        rw [← LinearMap.finrank_range_of_inj hinj]
        exact Submodule.finrank_le _
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
      omega
    rcases hex_c with ⟨c, hc_ker, hc_ne⟩
    have hc_nz : ∃ k : Fin D, c k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    let ψ : LinearMap.ker φ →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ k : Fin D, c k * b.repr v k
        map_add' := fun x y => by
          simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    have hψ_basis : ∀ k : Fin D, ψ (b k) = c k := by
      intro k
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [b.repr_self]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hψ_pts : ∀ u ∈ pts, ψ u = 0 := by
      intro u hu
      exact congrArg (fun f : { u : LinearMap.ker φ // u ∈ pts } → ℝ => f ⟨u, hu⟩) hc_ker
    refine ⟨c, ψ v₀, hc_nz, ?_⟩
    intro M lam E hE_mem hlam_sum q hBeq
    -- Show ψ vanishes on every diffKer (E a)
    have hdiff_zero : ∀ a : Fin M, ψ (diffKer (E a) (hU_sub (hE_mem a))) = 0 := by
      intro a
      by_cases ha0 : E a = E₀
      · have hzero : diffKer (E a) (hU_sub (hE_mem a)) = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          change E a - E₀ = 0
          rw [ha0, sub_self]
        rw [hzero, map_zero]
      · have hmemU' : E a ∈ U' := Finset.mem_erase.mpr ⟨ha0, hE_mem a⟩
        exact hψ_pts _ (Finset.mem_image.mpr ⟨⟨E a, hmemU'⟩, Finset.mem_attach _ _, rfl⟩)
    -- Express LHS - B₀ = RHS - B₀ inside ker φ
    have hker_eq :
        ∑ k : Fin D, q k • b k =
          v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a)) := by
      let incl : LinearMap.ker φ →ₗ[ℝ] Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
        S.subtype.comp (LinearMap.ker φ).subtype
      apply Subtype.ext
      apply Subtype.ext
      change incl (∑ k : Fin D, q k • b k) =
        incl (v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a)))
      have hLHS :
          incl (∑ k : Fin D, q k • b k) =
            ∑ k : Fin D, (q k : ℂ) • (mubAtomMat p ((idx k).1.val + 1) (idx k).2.val - B₀) := by
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_smul_matrix_eq_complex_smul]
        congr 1
        simp only [incl, LinearMap.comp_apply, Submodule.coe_subtype, b, Module.Basis.mk_apply,
          diffVec]
      have hRHS :
          incl (v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a))) =
            (∑ a : Fin M, (lam a : ℂ) • E a) - B₀ := by
        simp only [map_add, map_sum, map_smul]
        have hv0 : incl v₀ = E₀ - B₀ := rfl
        have hEa : ∀ a : Fin M, incl (diffKer (E a) (hU_sub (hE_mem a))) = E a - E₀ := fun _ => rfl
        simp_rw [hv0, hEa, real_smul_matrix_eq_complex_smul]
        have hsumE₀ : ∑ a : Fin M, (lam a : ℂ) • E₀ = E₀ := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hlam_sum, Complex.ofReal_one, one_smul]
        simp only [smul_sub, Finset.sum_sub_distrib, hsumE₀]
        abel
      have hsub :
          ∑ k : Fin D, (q k : ℂ) • (mubAtomMat p ((idx k).1.val + 1) (idx k).2.val - B₀) =
            (∑ a : Fin M, (lam a : ℂ) • E a) - B₀ := by
        have := congrArg (· - B₀) hBeq
        rwa [add_sub_cancel_left] at this
      exact hLHS.trans (hsub.trans hRHS.symm)
    have happly := congrArg ψ hker_eq
    simp only [map_sum, map_add, map_smul, smul_eq_mul, hψ_basis] at happly
    have hsum0 : ∑ a : Fin M, lam a * ψ (diffKer (E a) (hU_sub (hE_mem a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hdiff_zero a, mul_zero]
    rw [hsum0, add_zero] at happly
    simpa [mul_comm] using happly
  choose cU dU hcU_ne hU_avoid using hhyp_ex
  let L : List ((Fin D → ℝ) × ℝ) :=
    smallSubsets.attach.toList.map fun u => (cU u, dU u)
  have hL : ∀ pr ∈ L, ∃ k : Fin D, pr.1 k ≠ 0 := by
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨u, _, rfl⟩
    exact hcU_ne u
  rcases exists_rat_pos_sum_lt_avoid_hyperplanes hD_pos L hL with ⟨q, hq_pos, hq_sum_lt, hq_avoid⟩
  -- Build strictly positive rational weight vector w : Fin (p - 1) → Fin p → ℚ
  let w : Fin (p - 1) → Fin p → ℚ := fun t j =>
    (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = (t, j)), q k
  have hw_posQ : ∀ t j, 0 < w t j := by
    intro t j
    dsimp [w]
    have hrem : (0 : ℚ) < (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) := by
      have hNpos : (0 : ℚ) < (Ntot : ℚ) := Nat.cast_pos.mpr hNtot_pos
      have hnum : (0 : ℚ) < 1 - ∑ k : Fin D, q k := sub_pos.mpr hq_sum_lt
      exact div_pos hnum hNpos
    have hadd : (0 : ℚ) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = (t, j)), q k :=
      Finset.sum_nonneg fun k _ => le_of_lt (hq_pos k)
    linarith
  have hw_sumQ : ∑ t : Fin (p - 1), ∑ j : Fin p, w t j = 1 := by
    dsimp [w]
    simp_rw [Finset.sum_add_distrib]
    have hfirst :
        ∑ _t : Fin (p - 1), ∑ _j : Fin p, (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) =
          1 - ∑ k : Fin D, q k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNne : (Ntot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNtot_pos)
      have hprod : ((p - 1 : ℕ) : ℚ) * ((p : ℕ) : ℚ) = (Ntot : ℚ) := by
        dsimp [Ntot]; push_cast; rfl
      calc
        ((p - 1 : ℕ) : ℚ) * (((p : ℕ) : ℚ) * ((1 - ∑ k : Fin D, q k) / (Ntot : ℚ)))
            = (((p - 1 : ℕ) : ℚ) * ((p : ℕ) : ℚ)) * ((1 - ∑ k : Fin D, q k) / (Ntot : ℚ)) := by ring
        _ = (Ntot : ℚ) * ((1 - ∑ k : Fin D, q k) / (Ntot : ℚ)) := by rw [hprod]
        _ = 1 - ∑ k : Fin D, q k := by field_simp [hNne]
    have hsecond :
        ∑ t : Fin (p - 1), ∑ j : Fin p,
            ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = (t, j)), q k =
          ∑ k : Fin D, q k := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) q
    rw [hfirst, hsecond]
    ring
  let wR : Fin (p - 1) → Fin p → ℝ := fun t j => (w t j : ℝ)
  have hwR_pos : ∀ t j, 0 < wR t j := fun t j => Rat.cast_pos.mpr (hw_posQ t j)
  have hwR_sum : ∑ t : Fin (p - 1), ∑ j : Fin p, wR t j = 1 := by
    dsimp [wR]
    have : ∑ t : Fin (p - 1), ∑ j : Fin p, (w t j : ℝ) =
        ((∑ t : Fin (p - 1), ∑ j : Fin p, w t j : ℚ) : ℝ) := by push_cast; rfl
    rw [this, hw_sumQ, Rat.cast_one]
  -- Express B = mubChannelMatrix p wR as B₀ + ∑ q_k (E_{idx k} - B₀)
  have hB_param :
      mubChannelMatrix p wR =
        B₀ + ∑ k : Fin D, ((q k : ℝ) : ℂ) •
          (mubAtomMat p ((idx k).1.val + 1) (idx k).2.val - B₀) := by
    unfold mubChannelMatrix
    have hwR_split : ∀ (t : Fin (p - 1)) (j : Fin p),
        (wR t j : ℂ) =
          (((1 - ∑ k : Fin D, (q k : ℝ)) / (Ntot : ℝ) : ℝ) : ℂ) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = (t, j)), ((q k : ℝ) : ℂ) := by
      intro t j
      dsimp [wR, w]
      push_cast
      rfl
    simp_rw [hwR_split, add_smul, Finset.sum_add_distrib]
    have hpart1 :
        ∑ t : Fin (p - 1), ∑ j : Fin p,
            (((1 - ∑ k : Fin D, (q k : ℝ)) / (Ntot : ℝ) : ℝ) : ℂ) •
              mubAtomMat p (t.val + 1) j.val =
          ((1 - ∑ k : Fin D, (q k : ℝ) : ℝ) : ℂ) • B₀ := by
      dsimp only [B₀]
      rw [real_smul_matrix_eq_complex_smul, smul_smul]
      simp_rw [← Finset.smul_sum]
      congr 1
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    have hpart2 :
        ∑ t : Fin (p - 1), ∑ j : Fin p,
            (∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = (t, j)), ((q k : ℝ) : ℂ)) •
              mubAtomMat p (t.val + 1) j.val =
          ∑ k : Fin D, ((q k : ℝ) : ℂ) • mubAtomMat p ((idx k).1.val + 1) (idx k).2.val := by
      rw [← Fintype.sum_prod_type']
      calc
        ∑ tj : Fin (p - 1) × Fin p,
            (∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = tj), ((q k : ℝ) : ℂ)) •
              mubAtomMat p (tj.1.val + 1) tj.2.val
            = ∑ tj : Fin (p - 1) × Fin p,
                ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = tj),
                  ((q k : ℝ) : ℂ) • mubAtomMat p ((idx k).1.val + 1) (idx k).2.val := by
              refine Finset.sum_congr rfl fun tj _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [(Finset.mem_filter.mp hk).2]
        _ = ∑ k : Fin D, ((q k : ℝ) : ℂ) • mubAtomMat p ((idx k).1.val + 1) (idx k).2.val :=
              Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) _
    rw [hpart1, hpart2]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, sub_smul, one_smul]
    abel
  have hcorr : IsCorrelationMatrix (mubChannelMatrix p wR) :=
    mubChannelMatrix_isCorrelation p hp hp2 wR (fun t j => le_of_lt (hwR_pos t j)) hwR_sum
  have hrank : (mubChannelMatrix p wR).rank = p :=
    mubChannelMatrix_rank_eq p hp hp2 wR hwR_pos
  have hopsys : (hadamard (mubChannelMatrix p wR) ((mubChannelMatrix p wR).map star)).rank =
      2 * p - 1 :=
    mubChannelMatrix_opSys_rank_eq p hp hp2 wR hwR_pos
  -- Lower bound: every toroidal decomposition of B has length ≥ D + 1
  have hlb : ∀ M : ℕ, HasToroidalDecomp (mubChannelMatrix p wR) M → D + 1 ≤ M := by
    intro M hM
    by_contra hlt
    push Not at hlt
    have hMD : M ≤ D := by omega
    rcases hM with ⟨lam, x, hlam_pos, hlam_sum, hx_unim, hB_eq⟩
    have hqB : (qFrame p)ᴴ * mubYChannel p wR * qFrame p =
        ∑ a : Fin M, (lam a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
      rw [← mubChannelMatrix_eq_qFrame_conj, hB_eq]
    let E : Fin M → Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
      fun a => Matrix.vecMulVec (x a) (star (x a))
    have hE_adm : ∀ a : Fin M, E a ∈ AdmFin := by
      intro a
      rw [hAdm_fin.mem_toFinset]
      refine ⟨x a, hx_unim a, ⟨fun z => x a ⟨z.val, by omega⟩,
        toroidal_atom_in_range_qFrame (mubYChannel p wR) lam x hlam_pos hqB a⟩, rfl⟩
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0
      simp at hlam_sum
    let U : Finset (Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ) := Finset.univ.image E
    have hU_mem : U ∈ smallSubsets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro M' hM'
        rcases Finset.mem_image.mp hM' with ⟨a, _, rfl⟩
        exact hE_adm a
      · exact ⟨E ⟨0, hM_pos⟩, Finset.mem_image.mpr ⟨⟨0, hM_pos⟩, Finset.mem_univ _, rfl⟩⟩
      · exact (Finset.card_image_le).trans (by simp [hMD])
    have hE_in_U : ∀ a : Fin M, E a ∈ U := fun a =>
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hhit := hU_avoid ⟨U, hU_mem⟩ M lam E hE_in_U hlam_sum (fun k => (q k : ℝ))
      (hB_param.symm.trans hB_eq)
    have hpair_mem : (cU ⟨U, hU_mem⟩, dU ⟨U, hU_mem⟩) ∈ L := by
      dsimp [L]
      exact List.mem_map.mpr ⟨⟨U, hU_mem⟩,
        Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact hq_avoid _ hpair_mem hhit
  -- Upper bound via Carathéodory support reduction in S (dim = D + 1)
  have hub : ∃ N : ℕ, N ≤ D + 1 ∧ HasToroidalDecomp (mubChannelMatrix p wR) N := by
    let e : Fin ((p - 1) * p) ≃ Fin (p - 1) × Fin p := finProdFinEquiv.symm
    have hB_flat :
        mubChannelMatrix p wR =
          ∑ a : Fin ((p - 1) * p),
            (wR (e a).1 (e a).2 : ℂ) •
              Matrix.vecMulVec (mubAtomVec p ((e a).1.val + 1) (e a).2.val)
                (star (mubAtomVec p ((e a).1.val + 1) (e a).2.val)) := by
      unfold mubChannelMatrix mubAtomMat
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [hB_flat]
    apply caratheodory_toroidal hp2_pos S (le_of_eq hS_dim)
    · intro a; exact hwR_pos (e a).1 (e a).2
    · rw [← hwR_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · intro a m
      exact mub_atoms_unimodular p hp hp2 ((e a).1.val + 1) (e a).2.val (by omega)
        (by omega) m
    · intro a
      exact Submodule.subset_span ⟨e a, rfl⟩
  rcases hub with ⟨N, hN_le, hN_dec⟩
  have hN_eq : N = D + 1 := le_antisymm hN_le (hlb N hN_dec)
  subst hN_eq
  refine ⟨w, hw_posQ, hw_sumQ, hcorr, hrank, hopsys, ?_⟩
  constructor
  · exact (schur_mixed_unitary_iff_toroidal _ hcorr _).mpr hN_dec
  · intro M hM
    exact hlb M ((schur_mixed_unitary_iff_toroidal _ hcorr _).mp hM)

end SchurMixedUnitaryRank
