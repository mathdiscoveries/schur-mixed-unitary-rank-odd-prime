/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRank.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses

Covers affirmative and negative tests for all 14 specification definitions in
`Challenge.lean` and explicit hypothesis-satisfiability witnesses for every
binder-bearing compared theorem (`schur_mixed_unitary_iff_toroidal`,
`mub_atoms_unimodular`, `mub_span_finrank_eq`,
`zv01_p3_simplex_mixed_unitary_rank`, `zv02_odd_prime_mixed_unitary_rank`).
For `zv02_odd_prime_mixed_unitary_rank` there are two witnesses: one meets every hypothesis,
the other leaves out the cited `CyclicPRootFinite p`.
-/

@[expose] public section

namespace SchurMixedUnitaryRank.Sanity

open scoped BigOperators Matrix
open SchurMixedUnitaryRank

private lemma zeta1_eq_one : zeta 1 = 1 := by
  unfold zeta
  simp [Complex.exp_two_pi_mul_I]

private lemma zeta3_pow3 : (zeta 3) ^ 3 = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta3_ne_one : zeta 3 ≠ 1 := by
  unfold zeta
  intro h
  rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiv : ((1 : ℂ) / (3 : ℂ)) = (k : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      (1 : ℂ) / 3 * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ) := by
        push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hR : (1 : ℝ) / 3 = (k : ℝ) := by
    have := congrArg Complex.re hdiv
    simpa using this
  have h3k : (3 : ℤ) * k = 1 := by
    have : (3 : ℝ) * (k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

private lemma zeta3_sum0 : 1 + zeta 3 + (zeta 3) ^ 2 = 0 := by
  have h : (zeta 3 - 1) * (1 + zeta 3 + (zeta 3) ^ 2) = 0 := by
    calc
      (zeta 3 - 1) * (1 + zeta 3 + (zeta 3) ^ 2) = (zeta 3) ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta3_pow3, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

/-! ### Definition Tests (Affirmative and Negative for All 14 Specification Definitions) -/

theorem hadamard_pos : hadamard (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [hadamard]

theorem hadamard_neg : hadamard (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 ≠ 1 := by
  intro h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  simp [hadamard] at this

theorem isCorrelationMatrix_pos : IsCorrelationMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨Matrix.conjTranspose_one, ?_, fun i => by simp⟩
  intro v
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, mul_comm (star (v 0)),
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem isCorrelationMatrix_neg : ¬ IsCorrelationMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h
  have := h.2.2 0
  simp at this

theorem hasMixedUnitaryDecomp_pos : HasMixedUnitaryDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => by norm_num, by simp,
    fun _ => ⟨by simp, by simp⟩, fun X => ?_⟩
  ext i j; fin_cases i; fin_cases j; simp [hadamard]

theorem hasMixedUnitaryDecomp_neg : ¬ HasMixedUnitaryDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  rintro ⟨_, _, _, hsum, _, _⟩
  simp at hsum

theorem hasToroidalDecomp_pos : HasToroidalDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => 1, fun _ _ => 1, fun _ => by norm_num, by simp, fun _ _ => by simp, ?_⟩
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply]

theorem hasToroidalDecomp_neg : ¬ HasToroidalDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  rintro ⟨_, _, _, hsum, _, _⟩
  simp at hsum

theorem isMixedUnitaryRank_pos : IsMixedUnitaryRank (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨hasMixedUnitaryDecomp_pos, fun M hM => ?_⟩
  by_contra hlt
  have hM0 : M = 0 := by omega
  subst hM0
  exact hasMixedUnitaryDecomp_neg hM

theorem isMixedUnitaryRank_neg : ¬ IsMixedUnitaryRank (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  intro h
  exact hasMixedUnitaryDecomp_neg h.1

theorem zeta_pos : zeta 1 = 1 := zeta1_eq_one

theorem zeta_neg : zeta 3 ≠ 1 := zeta3_ne_one

theorem mubVec_pos : mubVec 3 1 0 0 = 1 := by
  simp [mubVec]

theorem mubVec_neg : mubVec 3 1 0 1 ≠ 1 := by
  simpa [mubVec] using zeta3_ne_one

theorem qFrame_pos : qFrame 1 0 0 = 1 := by
  simp [qFrame]

theorem qFrame_neg : qFrame 3 0 1 ≠ 1 := by
  simp [qFrame]

theorem mubAtomVec_pos : mubAtomVec 1 0 0 0 = 1 := by
  simp [mubAtomVec, qFrame, mubVec]

theorem mubAtomVec_neg : mubAtomVec 3 1 0 1 ≠ 1 := by
  have h : mubAtomVec 3 1 0 1 = zeta 3 := by
    unfold mubAtomVec
    rw [Fin.sum_univ_three]
    simp [qFrame, mubVec]
  rw [h]
  exact zeta3_ne_one

theorem mubAtomMat_pos : mubAtomMat 1 0 0 0 0 = 1 := by
  simp [mubAtomMat, Matrix.vecMulVec_apply, mubAtomVec_pos]

theorem mubAtomMat_neg : mubAtomMat 3 1 0 1 0 ≠ 1 := by
  have h0 : mubAtomVec 3 1 0 0 = 1 := by
    unfold mubAtomVec; rw [Fin.sum_univ_three]; simp [qFrame, mubVec]
  have h1 : mubAtomVec 3 1 0 1 = zeta 3 := by
    unfold mubAtomVec; rw [Fin.sum_univ_three]; simp [qFrame, mubVec]
  simp only [mubAtomMat, Matrix.vecMulVec_apply, Pi.star_apply, h0, h1, star_one, mul_one]
  exact zeta3_ne_one

theorem mubChannelMatrix_pos : mubChannelMatrix 3 zv01WitnessWeights 0 0 = 1 := by
  have h0 : ∀ t j : ℕ, mubAtomVec 3 t j 0 = 1 := by
    intro t j
    unfold mubAtomVec; rw [Fin.sum_univ_three]; simp [qFrame, mubVec]
  have hmat : ∀ t j : ℕ, mubAtomMat 3 t j 0 0 = 1 := by
    intro t j
    simp [mubAtomMat, Matrix.vecMulVec_apply, h0]
  unfold mubChannelMatrix
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hmat, mul_one]
  simp only [Fin.sum_univ_three, zv01WitnessWeights]
  norm_num

theorem mubChannelMatrix_neg : mubChannelMatrix 3 zv01WitnessWeights 0 0 ≠ 0 := by
  rw [mubChannelMatrix_pos]
  exact one_ne_zero

theorem minMultiplicity_pos : minMultiplicity (zv01WitnessWeights 0) = 1 := by
  unfold minMultiplicity
  classical
  have hfilt : (Finset.univ.filter fun j : Fin 3 =>
      ∀ j' : Fin 3, zv01WitnessWeights 0 j ≤ zv01WitnessWeights 0 j') = {0} := by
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

theorem minMultiplicity_neg : minMultiplicity (fun _ : Fin 3 => (1 : ℝ)) ≠ 1 := by
  unfold minMultiplicity
  classical
  have hall : (Finset.univ.filter fun j : Fin 3 => ∀ j' : Fin 3, (1 : ℝ) ≤ 1) = Finset.univ := by
    ext j; simp
  rw [hall]
  simp

theorem zv01WitnessWeights_pos : zv01WitnessWeights 0 0 = 1 / 10 := by
  simp [zv01WitnessWeights]

theorem zv01WitnessWeights_neg : zv01WitnessWeights 0 1 ≠ 1 / 10 := by
  norm_num [zv01WitnessWeights]

/-- Affirmative test for `CyclicPRootFinite`: `p = 3` has finitely many cyclic 3-roots. -/
theorem cyclicPRootFinite_pos : CyclicPRootFinite 3 := by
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
  have h3 : z 0 * z 1 * z 2 = 1 := by simpa [Fin.prod_univ_three] using hprod
  have hroot : ∀ u : ℂ, u ^ 3 = 1 → u ∈ S := by
    intro u hu
    have hfac : (u - 1) * (u - zeta 3) * (u - (zeta 3) ^ 2) = 0 := by
      have h3z := zeta3_pow3
      have hsz := zeta3_sum0
      linear_combination hu - (u ^ 2 - u * zeta 3) * hsz - h3z
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · simp [S, sub_eq_zero.mp h1']
      · simp [S, sub_eq_zero.mp h2']
    · simp [S, sub_eq_zero.mp h3']
  have hpoly : ∀ u : ℂ, (u - z 0) * (u - z 1) * (u - z 2) = u ^ 3 - 1 := fun u => by
    linear_combination -u ^ 2 * h1 + u * h2 - h3
  intro i
  fin_cases i
  · exact hroot (z 0) (sub_eq_zero.mp (by simpa using (hpoly (z 0)).symm))
  · exact hroot (z 1) (sub_eq_zero.mp (by simpa using (hpoly (z 1)).symm))
  · exact hroot (z 2) (sub_eq_zero.mp (by simpa using (hpoly (z 2)).symm))

/-- Negative test for `CyclicPRootFinite` at length four, a case of Backelin's result
as quoted in Führ and Rzeszotnik, Section 1, p. 3. We use `(t, t⁻¹, -t, -t⁻¹)` with
`t = n + 1` for natural `n`. -/
theorem cyclicPRootFinite_neg : ¬ CyclicPRootFinite 4 := by
  intro hfin
  let fam : ℕ → Fin 4 → ℂ := fun n i =>
    let t : ℂ := (n : ℂ) + 1
    match i with
    | ⟨0, _⟩ => t
    | ⟨1, _⟩ => t⁻¹
    | ⟨2, _⟩ => -t
    | ⟨3, _⟩ => -t⁻¹
  have hfam_inj : Function.Injective fam := by
    intro a b hab
    have h0 := congrArg (fun f : Fin 4 → ℂ => f 0) hab
    have : (a : ℂ) + 1 = (b : ℂ) + 1 := h0
    exact Nat.cast_injective (add_right_cancel this)
  have hfam_mem : ∀ n : ℕ, fam n ∈
      { z : Fin 4 → ℂ |
          (∀ m : ℕ, 1 ≤ m → m ≤ 4 - 1 →
            ∑ k : Fin 4,
              ∏ r ∈ Finset.range m,
                z ⟨(k.val + r) % 4, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = 0) ∧
          (∏ k : Fin 4, z k = 1) } := by
    intro n
    set t : ℂ := (n : ℂ) + 1
    have ht : t ≠ 0 := by
      dsimp [t]
      exact_mod_cast (Nat.succ_ne_zero n)
    constructor
    · intro m hm1 hm3
      have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp only [Fin.sum_univ_four, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, fam]
        ring
      · simp only [Fin.sum_univ_four, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, fam]
        change t * t⁻¹ + t⁻¹ * -t + -t * -t⁻¹ + -t⁻¹ * t = 0
        field_simp [ht]
        ring
      · simp only [Fin.sum_univ_four, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, fam]
        change t * t⁻¹ * -t + t⁻¹ * -t * -t⁻¹ + -t * -t⁻¹ * t + -t⁻¹ * t * t⁻¹ = 0
        field_simp [ht]
        ring
    · simp only [Fin.prod_univ_four, fam]
      change t * t⁻¹ * -t * -t⁻¹ = 1
      field_simp [ht]
  have hinf : (Set.range fam).Infinite := Set.infinite_range_of_injective hfam_inj
  have hsub : Set.range fam ⊆
      { z : Fin 4 → ℂ |
          (∀ m : ℕ, 1 ≤ m → m ≤ 4 - 1 →
            ∑ k : Fin 4,
              ∏ r ∈ Finset.range m,
                z ⟨(k.val + r) % 4, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = 0) ∧
          (∏ k : Fin 4, z k = 1) } := by
    rintro _ ⟨n, rfl⟩
    exact hfam_mem n
  exact hinf (hfin.subset hsub)

/-! ### Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

theorem schur_mixed_unitary_iff_toroidal_nonvacuous :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (_ : IsCorrelationMatrix B) (_ : ℕ), True :=
  ⟨1, 1, isCorrelationMatrix_pos, 1, trivial⟩

theorem mub_atoms_unimodular_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p ≠ 2) (t _ : ℕ) (_ : 1 ≤ t) (_ : t < p) (_ : Fin (2 * p)),
      True :=
  ⟨3, Nat.prime_three, by decide, 1, 0, le_rfl, by decide, 0, trivial⟩

theorem mub_span_finrank_eq_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p ≠ 2), True :=
  ⟨3, Nat.prime_three, by decide, trivial⟩

theorem zv01_p3_simplex_mixed_unitary_rank_nonvacuous :
    ∃ (w : Fin 2 → Fin 3 → ℝ) (_ : ∀ t j, 0 < w t j)
      (_ : ∑ t : Fin 2, ∑ j : Fin 3, w t j = 1), True := by
  refine ⟨zv01WitnessWeights, ?_, ?_, trivial⟩
  · intro t j; unfold zv01WitnessWeights; split_ifs <;> norm_num
  · simp [Fin.sum_univ_three, zv01WitnessWeights]; norm_num

/-- All hypotheses of `zv02_odd_prime_mixed_unitary_rank` hold together at `p = 3`, the cited
`CyclicPRootFinite 3` included. -/
theorem zv02_odd_prime_mixed_unitary_rank_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p ≠ 2) (_ : CyclicPRootFinite p), True :=
  ⟨3, Nat.prime_three, by decide, cyclicPRootFinite_pos, trivial⟩

/-- The hypotheses of `zv02_odd_prime_mixed_unitary_rank` other than the cited
`CyclicPRootFinite p` hold together at `p = 3`. -/
theorem zv02_odd_prime_mixed_unitary_rank_other_hypotheses :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p ≠ 2), True :=
  ⟨3, Nat.prime_three, by decide, trivial⟩

end SchurMixedUnitaryRank.Sanity
