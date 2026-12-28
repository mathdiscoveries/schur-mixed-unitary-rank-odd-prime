/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRank.SchurToroidal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Roots of Unity, MUB Gauss Sums, Discrete Fourier Span, Matrix Ranks, and Björck Injection

Proves unconditionally for every odd prime `p`:
1. `mub_atoms_unimodular` (Theorem 2 — Gauss-sum unimodularity `‖mubAtomVec p t j m‖ = 1` for
   `1 ≤ t < p`, every `j : ℕ` and every `m : Fin (2 * p)`).
2. `mub_span_finrank_eq` (Theorem 3 — exact real span dimension `(p - 1)^2 + 1` via the
   discrete Fourier basis `M_{t, d}`).
3. `mubChannelMatrix_isCorrelation`, for nonnegative real weights with sum `1`, and, for strictly
   positive real weights with any sum, `mubChannelMatrix_rank_eq` (the matrix has rank `p`) and
   `mubChannelMatrix_opSys_rank_eq` (its entrywise product with its conjugate has rank `2p - 1`).
4. `toroidal_atom_in_range_qFrame` (for all `p : ℕ`; every toroidal atom of `Qᴴ Y Q` lies
   in `range Qᴴ`).
5. `bjorckMap_is_cyclicPRoot` & `bjorckMap_injective_of_norm_one` (for all `p > 0`; Björck
   injection from normalized bi-unimodular vectors into cyclic `p`-roots).

Proves conditionally on the external finiteness hypothesis `CyclicPRootFinite p` (for all
`p > 0`; discharged unconditionally at `p = 3` by `cyclicPRootFinite_three` in
`SchurMixedUnitaryRank/Main.lean`, and established for every prime `p` by Haagerup,
arXiv:0803.2629, Theorem 3.5):
6. `admissible_atoms_finite` (finiteness of the admissible rank-1 correlation atoms
   `x x^*` with `x ∈ 𝕋^{2p} ∩ range Qᴴ`).
-/

@[expose] public section

namespace SchurMixedUnitaryRank

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Primitive `p`-th root of unity `zeta p` and orthogonality -/

lemma zeta_eq_exp_ofReal_mul_I (p : ℕ) :
    zeta p = Complex.exp (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold zeta
  congr 1
  push_cast
  ring

lemma zeta_norm (p : ℕ) : ‖zeta p‖ = 1 := by
  rw [zeta_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma zeta_ne_zero (p : ℕ) : zeta p ≠ 0 := by
  unfold zeta
  exact Complex.exp_ne_zero _

lemma zeta_pow_eq_exp (p n : ℕ) :
    (zeta p) ^ n = Complex.exp ((((2 * Real.pi * (n : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  rw [zeta_eq_exp_ofReal_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma zeta_zpow_eq_exp (p : ℕ) (a : ℤ) :
    (zeta p) ^ a = Complex.exp ((((2 * Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  rw [zeta_eq_exp_ofReal_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma zeta_pow_p (p : ℕ) (hp : 0 < p) : (zeta p) ^ p = 1 := by
  rw [zeta_pow_eq_exp]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have harg : (2 * Real.pi * (p : ℝ) / (p : ℝ) : ℝ) = 2 * Real.pi := by
    field_simp [hpR]
  rw [harg]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma zeta_zpow_p (p : ℕ) (hp : 0 < p) : (zeta p) ^ (p : ℤ) = 1 := by
  rw [zpow_natCast]
  exact zeta_pow_p p hp

lemma star_zeta (p : ℕ) : star (zeta p) = (zeta p)⁻¹ := by
  have h := mul_star_eq_one_of_norm_eq_one (zeta_norm p)
  exact eq_inv_of_mul_eq_one_right h

lemma star_zeta_pow (p n : ℕ) : star ((zeta p) ^ n) = (zeta p) ^ (-(n : ℤ)) := by
  rw [star_pow, star_zeta, inv_pow, ← zpow_natCast, zpow_neg]

lemma star_zeta_zpow (p : ℕ) (a : ℤ) : star ((zeta p) ^ a) = (zeta p) ^ (-a) := by
  rw [star_zpow₀, star_zeta, inv_zpow, zpow_neg]

lemma zeta_zpow_eq_one_iff {p : ℕ} (hp : 0 < p) (a : ℤ) :
    (zeta p) ^ a = 1 ↔ (p : ℤ) ∣ a := by
  rw [zeta_zpow_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hdiv : ((a : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ h2piI
      calc
        ((a : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = (((2 * Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have hR : (a : ℝ) / (p : ℝ) = (k : ℝ) := by
      have := congrArg Complex.re hdiv
      simpa using this
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    have hmul : (a : ℝ) = (p : ℝ) * (k : ℝ) := by
      field_simp [hpR] at hR
      linarith
    have hint : a = (p : ℤ) * k := by
      exact_mod_cast hmul
    exact ⟨k, hint⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    push_cast
    have hcancel : (2 * Real.pi * ((p : ℂ) * (k : ℂ)) / (p : ℂ)) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpR
      field_simp [hpC]
    exact hcancel

lemma zeta_zpow_eq_of_dvd {p : ℕ} (hp : 0 < p) {a b : ℤ} (h : (p : ℤ) ∣ (a - b)) :
    (zeta p) ^ a = (zeta p) ^ b := by
  have h1 : (zeta p) ^ (a - b) = 1 := (zeta_zpow_eq_one_iff hp (a - b)).mpr h
  rw [zpow_sub₀ (zeta_ne_zero p)] at h1
  exact eq_of_div_eq_one h1

lemma sum_zeta_zpow (p : ℕ) (hp : 0 < p) (a : ℤ) :
    ∑ z : Fin p, (zeta p) ^ (a * (z.val : ℤ)) =
      if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  have hrew : ∀ z : Fin p, (zeta p) ^ (a * (z.val : ℤ)) = ((zeta p) ^ a) ^ z.val := by
    intro z
    rw [← zpow_natCast ((zeta p) ^ a), ← zpow_mul]
  simp_rw [hrew]
  by_cases hdvd : (p : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    have h1 : (zeta p) ^ a = 1 := (zeta_zpow_eq_one_iff hp a).mpr hdvd
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    set r : ℂ := (zeta p) ^ a
    have hr_ne : r ≠ 1 := by
      intro h1
      exact hdvd ((zeta_zpow_eq_one_iff hp a).mp h1)
    have hgp : r ^ p = 1 := by
      dsimp [r]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zeta_zpow_p p hp, one_zpow]
    have hgeom : (∑ z : Fin p, r ^ z.val) * (r - 1) = r ^ p - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k)]
      exact geom_sum_mul r p
    rw [hgp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

lemma sum_zeta_zpow_sub_fin (p : ℕ) (hp : 0 < p) (a b : Fin p) :
    ∑ k : Fin p, (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ)) =
      if a = b then (p : ℂ) else 0 := by
  rw [sum_zeta_zpow p hp ((a.val : ℤ) - (b.val : ℤ))]
  have hiff : (p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) ↔ a = b := by
    constructor
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have ha : (a.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr a.isLt
      have hb : (b.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr b.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      have : a.val = b.val := by omega
      exact Fin.ext this
    · rintro rfl
      simp
  by_cases hab : a = b
  · simp [hab]
  · have hnd : ¬ (p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) := fun h => hab (hiff.mp h)
    simp [hab, hnd]

/-! ### Section 2: MUB vectors, `qFrame` factorization, and Theorem 2 (Gauss-sum unimodularity) -/

lemma mubVec_norm (p t j : ℕ) (z : Fin p) : ‖mubVec p t j z‖ = 1 := by
  unfold mubVec
  rw [norm_pow, zeta_norm, one_pow]

lemma mubAtomVec_eq_qFrame_mulVec (p t j : ℕ) :
    mubAtomVec p t j = (qFrame p)ᴴ.mulVec (mubVec p t j) := by
  ext m
  simp [mubAtomVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

private lemma star_ofReal_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma inv_sqrt_mul_inv_sqrt (p : ℕ) :
    ((Real.sqrt p : ℂ))⁻¹ * ((Real.sqrt p : ℂ))⁻¹ = (p : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_natCast]

private def finSplitEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) where
  toFun := Sum.elim (fun z => ⟨z.val, by omega⟩) (fun k => ⟨p + k.val, by omega⟩)
  invFun := fun m =>
    if h : m.val < p then Sum.inl ⟨m.val, h⟩
    else Sum.inr ⟨m.val - p, by omega⟩
  left_inv := fun s => by
    cases s with
    | inl z => simp [z.isLt]
    | inr k =>
      have hnot : ¬ p + k.val < p := by omega
      simp [hnot]
  right_inv := fun m => by
    by_cases h : m.val < p
    · simp [h]
    · ext; simp [h]; omega

private lemma finrank_map_of_injective
    {R V W : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (hf : Function.Injective f) (S : Submodule R V) :
    Module.finrank R (S.map f) = Module.finrank R S := by
  have hrange : S.map f = LinearMap.range (f.comp S.subtype) := by
    ext x
    simp [Submodule.mem_map, LinearMap.mem_range]
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

lemma qFrame_conj_vecMulVec (p : ℕ) (c : Fin p → ℂ) :
    (qFrame p)ᴴ * Matrix.vecMulVec c (star c) * qFrame p =
      Matrix.vecMulVec ((qFrame p)ᴴ.mulVec c) (star ((qFrame p)ᴴ.mulVec c)) := by
  ext m l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul, star_star]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

lemma mubAtomMat_eq_qFrame_conj (p t j : ℕ) :
    mubAtomMat p t j =
      (qFrame p)ᴴ * Matrix.vecMulVec (mubVec p t j) (star (mubVec p t j)) * qFrame p := by
  rw [qFrame_conj_vecMulVec, ← mubAtomVec_eq_qFrame_mulVec]
  rfl

lemma sum_mubVec_outer_eq_p_one (p : ℕ) (hp : 0 < p) (t : ℕ) :
    ∑ j : Fin p, Matrix.vecMulVec (mubVec p t j.val) (star (mubVec p t j.val)) =
      (p : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, mubVec,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_zeta_pow]
  have hterm : ∀ j : Fin p,
      (zeta p) ^ (t * a.val ^ 2 + j.val * a.val) *
          (zeta p) ^ (-((t * b.val ^ 2 + j.val * b.val : ℕ) : ℤ)) =
        (zeta p) ^ ((t : ℤ) * ((a.val : ℤ) ^ 2 - (b.val : ℤ) ^ 2)) *
          (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (j.val : ℤ)) := by
    intro j
    rw [← zpow_natCast (zeta p), ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_zeta_zpow_sub_fin p hp a b]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

lemma mubAtomVec_fst {p t j : ℕ} (m : Fin (2 * p)) (hm : m.val < p) :
    mubAtomVec p t j m = mubVec p t j ⟨m.val, hm⟩ := by
  unfold mubAtomVec
  rw [Finset.sum_eq_single ⟨m.val, hm⟩]
  · simp [qFrame, hm]
  · intro z _ hz
    have hne : z.val ≠ m.val := fun h => hz (Fin.ext h)
    simp [qFrame, hm, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Theorem 2 (Gauss-sum unimodularity — proved unconditionally for every odd prime `p`):
Every entry of `mubAtomVec p t j` (`1 ≤ t < p`) has modulus `1`. -/
theorem mub_atoms_unimodular
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (t j : ℕ) (ht1 : 1 ≤ t) (htp : t < p) (m : Fin (2 * p)) :
    ‖mubAtomVec p t j m‖ = 1 := by
  by_cases hm : m.val < p
  · rw [mubAtomVec_fst m hm]
    exact mubVec_norm p t j ⟨m.val, hm⟩
  · apply norm_eq_one_of_mul_star_eq_one
    set k : ℕ := m.val - p
    have hform :
        mubAtomVec p t j m =
          ((Real.sqrt p : ℂ))⁻¹ *
            ∑ z : Fin p,
              (zeta p) ^ ((t : ℤ) * (z.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (z.val : ℤ)) := by
      unfold mubAtomVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [qFrame, Matrix.of_apply, hm, ↓reduceIte, k, star_mul, star_inv₀,
        star_ofReal_C, star_zeta_pow, mubVec]
      rw [mul_comm ((zeta p) ^ (-((k * z.val : ℕ) : ℤ))), mul_assoc]
      congr 1
      rw [← zpow_natCast (zeta p), ← zpow_add₀ (zeta_ne_zero p)]
      congr 1
      push_cast
      ring
    rw [hform, star_mul, star_inv₀, star_ofReal_C]
    have hsq := inv_sqrt_mul_inv_sqrt p
    calc
      ((Real.sqrt p : ℂ))⁻¹ *
            (∑ z : Fin p,
              (zeta p) ^ ((t : ℤ) * (z.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (z.val : ℤ))) *
          (star
              (∑ z : Fin p,
                (zeta p) ^ ((t : ℤ) * (z.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (z.val : ℤ))) *
            ((Real.sqrt p : ℂ))⁻¹)
          = (p : ℂ)⁻¹ *
              ((∑ z : Fin p,
                (zeta p) ^ ((t : ℤ) * (z.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (z.val : ℤ))) *
              star
                (∑ w : Fin p,
                  (zeta p) ^ ((t : ℤ) * (w.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (w.val : ℤ)))) := by
            rw [← hsq]; ring
      _ = (p : ℂ)⁻¹ *
            ∑ w : Fin p, ∑ z : Fin p,
              (zeta p) ^ ((t : ℤ) * ((z.val : ℤ) ^ 2 - (w.val : ℤ) ^ 2) +
                ((j : ℤ) - (k : ℤ)) * ((z.val : ℤ) - (w.val : ℤ))) := by
            congr 1
            rw [star_sum, Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [star_zeta_zpow, ← zpow_add₀ (zeta_ne_zero p)]
            congr 1
            ring
      _ = (p : ℂ)⁻¹ *
            ∑ w : Fin p, ∑ d : Fin p,
              (zeta p) ^ (((t : ℤ) * (d.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (d.val : ℤ)) +
                (2 * (t : ℤ) * (d.val : ℤ)) * (w.val : ℤ)) := by
            congr 1
            refine Finset.sum_congr rfl fun w _ => ?_
            let shiftEquiv : Fin p ≃ Fin p :=
              { toFun := fun d => ⟨(w.val + d.val) % p, Nat.mod_lt _ hp.pos⟩
                invFun := fun z => ⟨(z.val + p - w.val) % p, Nat.mod_lt _ hp.pos⟩
                left_inv := fun d => by
                  ext
                  dsimp
                  have h1 : (w.val + d.val) % p + p - w.val ≡ d.val [MOD p] := by
                    have hlt : w.val ≤ (w.val + d.val) % p + p := by omega
                    have hadd : ((w.val + d.val) % p + p - w.val) + w.val =
                        (w.val + d.val) % p + p := by omega
                    have hmod : ((w.val + d.val) % p + p) % p = (w.val + d.val) % p := by
                      simp [Nat.add_mod]
                    have : (((w.val + d.val) % p + p - w.val) + w.val) % p =
                        (d.val + w.val) % p := by
                      rw [hadd, hmod, add_comm]
                    exact Nat.ModEq.add_right_cancel' w.val this
                  rw [Nat.ModEq] at h1
                  rw [h1, Nat.mod_eq_of_lt d.isLt]
                right_inv := fun z => by
                  ext
                  dsimp
                  have hadd : w.val + (z.val + p - w.val) = z.val + p := by omega
                  calc
                    (w.val + (z.val + p - w.val) % p) % p
                        = (w.val + (z.val + p - w.val)) % p := by simp [Nat.add_mod]
                    _ = (z.val + p) % p := by rw [hadd]
                    _ = z.val % p := by simp
                    _ = z.val := Nat.mod_eq_of_lt z.isLt }
            rw [← Fintype.sum_equiv shiftEquiv _
              (fun z => (zeta p) ^ ((t : ℤ) * ((z.val : ℤ) ^ 2 - (w.val : ℤ) ^ 2) +
                ((j : ℤ) - (k : ℤ)) * ((z.val : ℤ) - (w.val : ℤ))))
              (fun _ => rfl)]
            refine Finset.sum_congr rfl fun d _ => ?_
            apply zeta_zpow_eq_of_dvd hp.pos
            dsimp [shiftEquiv]
            set q : ℤ := ((w.val : ℤ) + (d.val : ℤ)) / (p : ℤ)
            have hval : ((w.val : ℤ) + (d.val : ℤ)) % (p : ℤ) =
                (w.val : ℤ) + (d.val : ℤ) - (p : ℤ) * q := by
              dsimp [q]
              linarith [Int.emod_add_mul_ediv ((w.val : ℤ) + (d.val : ℤ)) (p : ℤ)]
            rw [hval]
            refine ⟨(t : ℤ) * (-2 * ((w.val : ℤ) + (d.val : ℤ)) * q + (p : ℤ) * q ^ 2) -
              ((j : ℤ) - (k : ℤ)) * q, ?_⟩
            ring
      _ = (p : ℂ)⁻¹ *
            ∑ d : Fin p,
              (zeta p) ^ ((t : ℤ) * (d.val : ℤ) ^ 2 + ((j : ℤ) - (k : ℤ)) * (d.val : ℤ)) *
                ∑ w : Fin p, (zeta p) ^ ((2 * (t : ℤ) * (d.val : ℤ)) * (w.val : ℤ)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [zpow_add₀ (zeta_ne_zero p)]
      _ = 1 := by
            simp_rw [sum_zeta_zpow p hp.pos]
            rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
            · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              simp [hpC]
            · intro d _ hd0
              have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h => hd0 (Fin.ext h)
              have hndvd : ¬ (p : ℤ) ∣ (2 * (t : ℤ) * (d.val : ℤ)) := by
                intro hdvd
                have hdvdN : p ∣ 2 * t * d.val := by exact_mod_cast hdvd
                rcases hp.dvd_mul.mp hdvdN with h2t | hd
                · rcases hp.dvd_mul.mp h2t with h2 | ht
                  · have hle := Nat.le_of_dvd (by decide) h2
                    have hge := hp.two_le
                    exact hp2 (by omega)
                  · exact absurd (Nat.le_of_dvd (by omega) ht) (by omega)
                · exact absurd (Nat.le_of_dvd hd_pos hd) (by omega)
              simp [hndvd]
            · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 3: Frame geometry, Hermitian subspace `H_p`, and Theorem 3 (`mub_span_finrank_eq`) -/

lemma qFrame_topLeft (p : ℕ) (z k : Fin p) :
    qFrame p z ⟨k.val, by omega⟩ = if z = k then 1 else 0 := by
  have hk : k.val < p := k.isLt
  simp only [qFrame, Matrix.of_apply, hk, ↓reduceIte]
  by_cases hzk : z = k
  · subst hzk; simp
  · have hne : z.val ≠ k.val := fun h => hzk (Fin.ext h)
    simp [hzk, hne]

lemma qFrame_conj_topLeft (p : ℕ) (Y : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p) :
    ((qFrame p)ᴴ * Y * qFrame p) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = Y a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qFrame_topLeft]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro x _ hxb; simp [hxb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

noncomputable def qFrameConjLin (p : ℕ) :
    Matrix (Fin p) (Fin p) ℂ →ₗ[ℝ] Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ where
  toFun Y := (qFrame p)ᴴ * Y * qFrame p
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by
    simp only [RingHom.id_apply, real_smul_matrix_eq_complex_smul,
      Matrix.mul_smul, Matrix.smul_mul]

lemma qFrameConjLin_injective (p : ℕ) : Function.Injective (qFrameConjLin p) := by
  intro X Y hXY
  ext a b
  have h := congrArg (fun M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ =>
    M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) hXY
  simpa [qFrameConjLin, qFrame_conj_topLeft] using h

def hermSubmodule (p : ℕ) : Submodule ℝ (Matrix (Fin p) (Fin p) ℂ) where
  carrier := { Y | Yᴴ = Y }
  add_mem' {X Y} hX hY := by
    change (X + Y)ᴴ = X + Y
    rw [Matrix.conjTranspose_add, hX, hY]
  zero_mem' := by
    change (0 : Matrix (Fin p) (Fin p) ℂ)ᴴ = 0
    exact Matrix.conjTranspose_zero
  smul_mem' r {Y} hY := by
    change (r • Y)ᴴ = r • Y
    rw [real_smul_matrix_eq_complex_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hY]

noncomputable def hermEquiv (p : ℕ) :
    hermSubmodule p ≃ₗ[ℝ] (Fin p × Fin p → ℝ) where
  toFun Y := fun ab =>
    if ab.1 < ab.2 then (Y.1 ab.1 ab.2).re
    else if ab.2 < ab.1 then (Y.1 ab.1 ab.2).im
    else (Y.1 ab.1 ab.2).re
  map_add' X Y := by
    ext ⟨a, b⟩
    dsimp
    split_ifs <;> simp
  map_smul' r Y := by
    ext ⟨a, b⟩
    dsimp
    split_ifs <;> simp
  invFun f :=
    ⟨Matrix.of fun a b =>
      if a < b then ⟨f (a, b), -f (b, a)⟩
      else if b < a then ⟨f (b, a), f (a, b)⟩
      else ⟨f (a, a), 0⟩, by
      change (Matrix.of _ : Matrix (Fin p) (Fin p) ℂ)ᴴ = _
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
      by_cases hab : a < b
      · have hba : ¬ b < a := not_lt_of_gt hab
        simp [hab, hba, Complex.ext_iff]
      · by_cases hba : b < a
        · simp [hab, hba, Complex.ext_iff]
        · have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
          subst heq
          simp [Complex.ext_iff]⟩
  left_inv Y := by
    ext a b
    have hH : Y.1 b a = star (Y.1 a b) := by
      have := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a b) Y.2
      simpa [Matrix.conjTranspose_apply] using congrArg star this
    have hre : (Y.1 b a).re = (Y.1 a b).re := by rw [hH]; simp
    have him : (Y.1 b a).im = -(Y.1 a b).im := by rw [hH]; simp
    dsimp
    by_cases hab : a < b
    · have hba : ¬ b < a := not_lt_of_gt hab
      simp only [hab, ↓reduceIte, hba]
      apply Complex.ext <;> simp [him]
    · by_cases hba : b < a
      · simp only [hab, ↓reduceIte, hba]
        apply Complex.ext <;> simp [hre]
      · have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst heq
        simp only [lt_self_iff_false, ↓reduceIte]
        have him0 : (Y.1 a a).im = 0 := by linarith
        apply Complex.ext <;> simp [him0]
  right_inv f := by
    ext ⟨a, b⟩
    dsimp
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst heq
        simp

lemma finrank_hermSubmodule (p : ℕ) : Module.finrank ℝ (hermSubmodule p) = p * p := by
  rw [(hermEquiv p).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

noncomputable def frameAtomMat (p : ℕ) (m : Fin (2 * p)) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.vecMulVec (fun z => qFrame p z m) (star (fun z => qFrame p z m))

lemma frameAtomMat_conjTranspose (p : ℕ) (m : Fin (2 * p)) :
    (frameAtomMat p m)ᴴ = frameAtomMat p m := by
  ext a b
  simp [frameAtomMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]

noncomputable def frameSpanMapC (p : ℕ) :
    (Fin (2 * p) → ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ where
  toFun c := ∑ m : Fin (2 * p), c m • frameAtomMat p m
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, smul_smul]

noncomputable def frameSpanMapR (p : ℕ) :
    (Fin (2 * p) → ℝ) →ₗ[ℝ] hermSubmodule p where
  toFun c :=
    ⟨∑ m : Fin (2 * p), (c m : ℂ) • frameAtomMat p m, by
      change (∑ m : Fin (2 * p), (c m : ℂ) • frameAtomMat p m)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        frameAtomMat_conjTranspose]⟩
  map_add' c₁ c₂ := by
    ext a b
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext a b
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring

def kerGenVec (p : ℕ) : Fin (2 * p) → ℂ :=
  fun m => if m.val < p then (-1 : ℂ) else 1

def kerGenVecR (p : ℕ) : Fin (2 * p) → ℝ :=
  fun m => if m.val < p then (-1 : ℝ) else 1

private lemma frameSpanMapC_apply_split (p : ℕ) (hp : 0 < p) (c : Fin (2 * p) → ℂ) (a b : Fin p) :
    frameSpanMapC p c a b =
      (if a = b then c ⟨a.val, by omega⟩ else 0) +
        (p : ℂ)⁻¹ * ∑ k : Fin p, c ⟨p + k.val, by omega⟩ *
          (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ)) := by
  simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, frameAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← Fintype.sum_equiv (finSplitEquiv p) _ _ (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  · dsimp [finSplitEquiv]
    rw [Finset.sum_eq_single a]
    · simp only [qFrame_topLeft, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro z _ hza
      simp [qFrame_topLeft, hza.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · dsimp [finSplitEquiv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ p + k.val < p := by omega
    have hsub : p + k.val - p = k.val := by omega
    simp only [qFrame, Matrix.of_apply, hnot, ↓reduceIte, hsub, ← Complex.star_def,
      star_mul, star_inv₀, star_ofReal_C, star_zeta_pow]
    have hsq := inv_sqrt_mul_inv_sqrt p
    have hexp :
        (zeta p) ^ (k.val * a.val) * (zeta p) ^ (-((k.val * b.val : ℕ) : ℤ)) =
          (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ)) := by
      rw [← zpow_natCast (zeta p), ← zpow_add₀ (zeta_ne_zero p)]
      congr 1
      push_cast
      ring
    calc
      c ⟨p + k.val, _⟩ *
          (((Real.sqrt p : ℂ))⁻¹ * (zeta p) ^ (k.val * a.val) *
            ((zeta p) ^ (-((k.val * b.val : ℕ) : ℤ)) * ((Real.sqrt p : ℂ))⁻¹))
          = (((Real.sqrt p : ℂ))⁻¹ * ((Real.sqrt p : ℂ))⁻¹) *
              (c ⟨p + k.val, _⟩ *
                ((zeta p) ^ (k.val * a.val) * (zeta p) ^ (-((k.val * b.val : ℕ) : ℤ)))) := by ring
      _ = (p : ℂ)⁻¹ * (c ⟨p + k.val, _⟩ *
            (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ))) := by
            rw [hsq, hexp]

lemma mem_ker_frameSpanMapC_iff (p : ℕ) (hp : 0 < p) (c : Fin (2 * p) → ℂ) :
    c ∈ LinearMap.ker (frameSpanMapC p) ↔ ∃ β : ℂ, c = β • kerGenVec p := by
  constructor
  · intro hc
    have hzero : ∀ a b : Fin p, frameSpanMapC p c a b = 0 := by
      intro a b
      have := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a b) hc
      simpa using this
    -- Off-diagonal entries show the DFT of b_k = c(p+k) vanishes at all nonzero shifts d
    have hdft0 : ∀ d : Fin p, d ≠ ⟨0, hp⟩ →
        ∑ k : Fin p, c ⟨p + k.val, by omega⟩ * (zeta p) ^ ((d.val : ℤ) * (k.val : ℤ)) = 0 := by
      intro d hd0
      have h := hzero d ⟨0, hp⟩
      rw [frameSpanMapC_apply_split p hp c d ⟨0, hp⟩] at h
      simp only [hd0, ↓reduceIte, zero_add, Nat.cast_zero, sub_zero] at h
      have hpC : (p : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hp))
      exact (mul_eq_zero.mp h).resolve_left hpC
    -- Fourier inversion shows all b_k are equal to β := (1/p) ∑_k b_k
    let β : ℂ := (p : ℂ)⁻¹ * ∑ k : Fin p, c ⟨p + k.val, by omega⟩
    have hb_eq : ∀ r : Fin p, c ⟨p + r.val, by omega⟩ = β := by
      intro r
      have hinv :
          ∑ d : Fin p,
            (∑ k : Fin p, c ⟨p + k.val, by omega⟩ * (zeta p) ^ ((d.val : ℤ) * (k.val : ℤ))) *
              (zeta p) ^ (-((d.val : ℤ) * (r.val : ℤ))) =
            ∑ k : Fin p, c ⟨p + k.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, hp⟩]
        · simp
        · intro d _ hd0
          rw [hdft0 d hd0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hinv2 :
          ∑ d : Fin p,
            (∑ k : Fin p, c ⟨p + k.val, by omega⟩ * (zeta p) ^ ((d.val : ℤ) * (k.val : ℤ))) *
              (zeta p) ^ (-((d.val : ℤ) * (r.val : ℤ))) =
            (p : ℂ) * c ⟨p + r.val, by omega⟩ := by
        calc
          _ = ∑ k : Fin p, c ⟨p + k.val, by omega⟩ *
                ∑ d : Fin p, (zeta p) ^ (((k.val : ℤ) - (r.val : ℤ)) * (d.val : ℤ)) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [mul_assoc, ← zpow_add₀ (zeta_ne_zero p)]
                congr 2
                ring
          _ = ∑ k : Fin p, c ⟨p + k.val, by omega⟩ * (if k = r then (p : ℂ) else 0) := by
                simp_rw [sum_zeta_zpow_sub_fin p hp]
          _ = (p : ℂ) * c ⟨p + r.val, by omega⟩ := by
                rw [Finset.sum_eq_single r]
                · simp [mul_comm]
                · intro k _ hkr; simp [hkr]
                · intro hr; exact absurd (Finset.mem_univ r) hr
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
      dsimp [β]
      rw [← hinv, hinv2]
      field_simp [hpC]
    have ha_eq : ∀ a : Fin p, c ⟨a.val, by omega⟩ = -β := by
      intro a
      have h := hzero a a
      rw [frameSpanMapC_apply_split p hp c a a] at h
      simp only [↓reduceIte, sub_self, zero_mul, zpow_zero, mul_one] at h
      have hsumβ : ∑ k : Fin p, c ⟨p + k.val, by omega⟩ = (p : ℂ) * β := by
        simp_rw [hb_eq]
        simp
      rw [hsumβ] at h
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
      have hcancel : (p : ℂ)⁻¹ * ((p : ℂ) * β) = β := by field_simp [hpC]
      rw [hcancel] at h
      exact eq_neg_of_add_eq_zero_left h
    refine ⟨β, ?_⟩
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, kerGenVec]
    by_cases hm : m.val < p
    · simp only [hm, ↓reduceIte, mul_neg, mul_one]
      exact ha_eq ⟨m.val, hm⟩
    · simp only [hm, ↓reduceIte, mul_one]
      have hidx : (⟨p + (m.val - p), by omega⟩ : Fin (2 * p)) = m := by ext; dsimp; omega
      simpa [hidx] using hb_eq ⟨m.val - p, by omega⟩
  · rintro ⟨β, rfl⟩
    rw [LinearMap.mem_ker]
    ext a b
    rw [frameSpanMapC_apply_split p hp (β • kerGenVec p) a b]
    have hfirst : (if a = b then (β • kerGenVec p) ⟨a.val, by omega⟩ else 0) =
        if a = b then -β else 0 := by
      by_cases hab : a = b
      · subst hab; simp [kerGenVec, a.isLt]
      · simp [hab]
    rw [hfirst]
    have hsec : ∀ k : Fin p,
        (β • kerGenVec p) ⟨p + k.val, by omega⟩ *
            (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ)) =
          β * (zeta p) ^ (((a.val : ℤ) - (b.val : ℤ)) * (k.val : ℤ)) := by
      intro k
      have hnot : ¬ p + k.val < p := by omega
      simp [kerGenVec, hnot]
    simp_rw [hsec, ← Finset.mul_sum, sum_zeta_zpow_sub_fin p hp a b]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.zero_apply]
      field_simp [hpC]
      ring
    · simp [hab]

lemma finrank_ker_frameSpanMapC (p : ℕ) (hp : 0 < p) :
    Module.finrank ℂ (LinearMap.ker (frameSpanMapC p)) = 1 := by
  have hker : LinearMap.ker (frameSpanMapC p) = Submodule.span ℂ {kerGenVec p} := by
    ext c
    rw [mem_ker_frameSpanMapC_iff p hp, Submodule.mem_span_singleton]
    exact ⟨fun ⟨β, h⟩ => ⟨β, h.symm⟩, fun ⟨β, h⟩ => ⟨β, h.symm⟩⟩
  rw [hker, finrank_span_singleton]
  intro h0
  have := congrArg (fun f : Fin (2 * p) → ℂ => f ⟨0, by omega⟩) h0
  simp [kerGenVec, hp] at this

lemma finrank_range_frameSpanMapC (p : ℕ) (hp : 0 < p) :
    Module.finrank ℂ (LinearMap.range (frameSpanMapC p)) = 2 * p - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (frameSpanMapC p)
  rw [finrank_ker_frameSpanMapC p hp, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

lemma finrank_ker_frameSpanMapR (p : ℕ) (hp : 0 < p) :
    Module.finrank ℝ (LinearMap.ker (frameSpanMapR p)) = 1 := by
  have hker : LinearMap.ker (frameSpanMapR p) = Submodule.span ℝ {kerGenVecR p} := by
    ext c
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hc
      have hcC : (fun m => (c m : ℂ)) ∈ LinearMap.ker (frameSpanMapC p) := by
        rw [LinearMap.mem_ker]
        have := congrArg (fun u : hermSubmodule p => u.1) hc
        simpa [frameSpanMapC, frameSpanMapR] using this
      rcases (mem_ker_frameSpanMapC_iff p hp _).mp hcC with ⟨β, hβ⟩
      refine ⟨β.re, ?_⟩
      ext m
      have hm := congrArg Complex.re (congrArg (fun f => f m) hβ)
      simp only [Pi.smul_apply, smul_eq_mul, kerGenVec, kerGenVecR, Complex.ofReal_re] at hm ⊢
      by_cases hlt : m.val < p
      · simp [hlt] at hm ⊢; linarith
      · simp [hlt] at hm ⊢; linarith
    · rintro ⟨β, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      ext a b
      have hcC : (fun m => ((β • kerGenVecR p) m : ℂ)) ∈ LinearMap.ker (frameSpanMapC p) := by
        rw [mem_ker_frameSpanMapC_iff p hp]
        refine ⟨(β : ℂ), ?_⟩
        ext m
        simp only [Pi.smul_apply, smul_eq_mul, kerGenVec, kerGenVecR]
        split_ifs <;> simp
      have h0 : frameSpanMapC p (fun m => ((β • kerGenVecR p) m : ℂ)) = 0 := hcC
      exact congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a b) h0
  rw [hker, finrank_span_singleton]
  intro h0
  have := congrArg (fun f : Fin (2 * p) → ℝ => f ⟨0, by omega⟩) h0
  simp [kerGenVecR, hp] at this

lemma finrank_range_frameSpanMapR (p : ℕ) (hp : 0 < p) :
    Module.finrank ℝ (LinearMap.range (frameSpanMapR p)) = 2 * p - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (frameSpanMapR p)
  rw [finrank_ker_frameSpanMapR p hp, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

noncomputable def diagEvalMap (p : ℕ) : hermSubmodule p →ₗ[ℝ] (Fin (2 * p) → ℝ) where
  toFun Y := fun m => (((qFrame p)ᴴ * Y.1 * qFrame p) m m).re
  map_add' X Y := by
    ext m
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by
    ext m
    change (((qFrame p)ᴴ * (r • Y.1) * qFrame p) m m).re = r * (((qFrame p)ᴴ * Y.1 * qFrame p) m m).re
    rw [real_smul_matrix_eq_complex_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul]

private lemma diagEvalMap_adjoint (p : ℕ) (c : Fin (2 * p) → ℝ) (Y : hermSubmodule p) :
    ∑ m : Fin (2 * p), c m * diagEvalMap p Y m =
      (Matrix.trace ((frameSpanMapR p c).1 * Y.1)).re := by
  simp only [diagEvalMap, frameSpanMapR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, frameAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∀ m : Fin (2 * p),
      c m * (∑ b : Fin p, (∑ a : Fin p, star (qFrame p a m) * Y.1 a b) * qFrame p b m).re =
        (∑ b : Fin p, ∑ a : Fin p,
          (c m : ℂ) * (qFrame p b m * star (qFrame p a m)) * Y.1 a b).re := by
    intro m
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h1, ← Complex.re_sum]
  congr 1
  calc
    ∑ m : Fin (2 * p), ∑ b : Fin p, ∑ a : Fin p,
        (c m : ℂ) * (qFrame p b m * star (qFrame p a m)) * Y.1 a b
        = ∑ b : Fin p, ∑ a : Fin p, ∑ m : Fin (2 * p),
            (c m : ℂ) * (qFrame p b m * star (qFrame p a m)) * Y.1 a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Fin p, ∑ a : Fin p,
          (∑ m : Fin (2 * p), (c m : ℂ) * (qFrame p b m * star (qFrame p a m))) * Y.1 a b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]

lemma ker_diagEval_comp_frameSpanR (p : ℕ) :
    LinearMap.ker ((diagEvalMap p).comp (frameSpanMapR p)) = LinearMap.ker (frameSpanMapR p) := by
  ext c
  constructor
  · intro hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hc
    have hsum0 : ∑ m : Fin (2 * p), c m * diagEvalMap p (frameSpanMapR p c) m = 0 := by
      simp [hc]
    rw [diagEvalMap_adjoint] at hsum0
    set Z : hermSubmodule p := frameSpanMapR p c
    have htr : (Matrix.trace (Z.1 * Z.1)).re = ∑ a : Fin p, ∑ b : Fin p, Complex.normSq (Z.1 a b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : Z.1 b a = star (Z.1 a b) := by
        have := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a b) Z.2
        simpa [Matrix.conjTranspose_apply] using congrArg star this
      rw [hba, mul_star_re]
    rw [htr] at hsum0
    have hZ0 : Z.1 = 0 := by
      ext a b
      have ha : ∑ b' : Fin p, Complex.normSq (Z.1 a b') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
          Complex.normSq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
      have hab : Complex.normSq (Z.1 a b) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp ha b
          (Finset.mem_univ b)
      exact Complex.normSq_eq_zero.mp hab
    rw [LinearMap.mem_ker]
    exact Subtype.ext hZ0
  · intro hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [LinearMap.comp_apply, hc, map_zero]

noncomputable def diffFromZeroMap (p : ℕ) (hp : 0 < p) :
    (Fin (2 * p) → ℝ) →ₗ[ℝ] (Fin (2 * p) → ℝ) where
  toFun v := fun m => v m - v ⟨0, by omega⟩
  map_add' u v := by ext m; simp; ring
  map_smul' r v := by ext m; simp; ring

noncomputable def diagDiffMap (p : ℕ) (hp : 0 < p) :
    hermSubmodule p →ₗ[ℝ] (Fin (2 * p) → ℝ) :=
  (diffFromZeroMap p hp).comp (diagEvalMap p)

lemma finrank_ker_diagDiffMap_le (p : ℕ) (hp : 0 < p) :
    Module.finrank ℝ (LinearMap.ker (diagDiffMap p hp)) ≤ (p - 1) ^ 2 + 1 := by
  have hcomp_range : Module.finrank ℝ (LinearMap.range ((diagEvalMap p).comp (frameSpanMapR p))) =
      2 * p - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((diagEvalMap p).comp (frameSpanMapR p))
    rw [ker_diagEval_comp_frameSpanR, finrank_ker_frameSpanMapR p hp,
      Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hL_ge : 2 * p - 1 ≤ Module.finrank ℝ (LinearMap.range (diagEvalMap p)) := by
    rw [← hcomp_range]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  let P := diffFromZeroMap p hp
  have hkerP_le : Module.finrank ℝ (LinearMap.ker P) ≤ 1 := by
    have hsub : LinearMap.ker P ≤ Submodule.span ℝ {(fun _ : Fin (2 * p) => (1 : ℝ))} := by
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Submodule.mem_span_singleton]
      refine ⟨v ⟨0, by omega⟩, ?_⟩
      ext m
      have hm := congrArg (fun f : Fin (2 * p) → ℝ => f m) hv
      simp only [P, diffFromZeroMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hm
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
    calc
      Module.finrank ℝ (LinearMap.ker P)
          ≤ Module.finrank ℝ (Submodule.span ℝ {(fun _ : Fin (2 * p) => (1 : ℝ))}) :=
            Submodule.finrank_mono hsub
      _ ≤ 1 := finrank_span_le_card _ |> le_trans <| by simp
  let Pres := P.domRestrict (LinearMap.range (diagEvalMap p))
  have hrange_eq : LinearMap.range Pres = LinearMap.range (diagDiffMap p hp) := by
    ext y
    simp only [LinearMap.mem_range, Pres, diagDiffMap, LinearMap.domRestrict_apply,
      LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨w, Y, rfl⟩, rfl⟩; exact ⟨Y, rfl⟩
    · rintro ⟨Y, rfl⟩; exact ⟨⟨diagEvalMap p Y, Y, rfl⟩, rfl⟩
  have hker_res_le : Module.finrank ℝ (LinearMap.ker Pres) ≤ 1 := by
    let incl : LinearMap.ker Pres →ₗ[ℝ] LinearMap.ker P :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y hxy
      have hv : x.1.1 = y.1.1 := congrArg (fun u : LinearMap.ker P => u.1) hxy
      exact Subtype.ext (Subtype.ext hv)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hkerP_le
  have hrn_res := LinearMap.finrank_range_add_finrank_ker Pres
  rw [hrange_eq] at hrn_res
  have hdiff_ge : 2 * p - 2 ≤ Module.finrank ℝ (LinearMap.range (diagDiffMap p hp)) := by
    omega
  have hrn_diff := LinearMap.finrank_range_add_finrank_ker (diagDiffMap p hp)
  rw [finrank_hermSubmodule] at hrn_diff
  have hsq : (p - 1) ^ 2 + 1 + 2 * p = p * p + 2 := by
    cases p with
    | zero => omega
    | succ k =>
      change k ^ 2 + 1 + 2 * (k + 1) = (k + 1) * (k + 1) + 2
      ring
  omega

/-- The `p × p` outer-product matrix `v_{t, j} v_{t, j}^*`. -/
noncomputable def mubYMat (p t j : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.vecMulVec (mubVec p t j) (star (mubVec p t j))

lemma mubYMat_conjTranspose (p t j : ℕ) : (mubYMat p t j)ᴴ = mubYMat p t j := by
  ext a b
  simp [mubYMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]

/-- The `p × p` discrete Fourier matrix `M_{T, D} = (1/p) ∑_j ζ^{-j D} v_{T, j} v_{T, j}^*`, where
`T = t.val + 1` and `D = d.val + 1`. -/
noncomputable def fourierMat (p : ℕ) (t d : Fin (p - 1)) : Matrix (Fin p) (Fin p) ℂ :=
  (p : ℂ)⁻¹ • ∑ j : Fin p,
    (zeta p) ^ (-((j.val : ℤ) * ((d.val + 1 : ℕ) : ℤ))) • mubYMat p (t.val + 1) j.val

lemma fourierMat_apply (p : ℕ) (hp : 0 < p) (t d : Fin (p - 1)) (z w : Fin p) :
    fourierMat p t d z w =
      if (p : ℤ) ∣ ((z.val : ℤ) - (w.val : ℤ) - ((d.val + 1 : ℕ) : ℤ)) then
        (zeta p) ^ (((t.val + 1 : ℕ) : ℤ) * ((z.val : ℤ) ^ 2 - (w.val : ℤ) ^ 2))
      else 0 := by
  simp only [fourierMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mubYMat,
    Matrix.vecMulVec_apply, Pi.star_apply, mubVec, star_zeta_pow]
  have hterm : ∀ j : Fin p,
      (zeta p) ^ (-((j.val : ℤ) * ((d.val + 1 : ℕ) : ℤ))) *
          ((zeta p) ^ ((t.val + 1) * z.val ^ 2 + j.val * z.val) *
            (zeta p) ^ (-(((t.val + 1) * w.val ^ 2 + j.val * w.val : ℕ) : ℤ))) =
        (zeta p) ^ (((t.val + 1 : ℕ) : ℤ) * ((z.val : ℤ) ^ 2 - (w.val : ℤ) ^ 2)) *
          (zeta p) ^ (((z.val : ℤ) - (w.val : ℤ) - ((d.val + 1 : ℕ) : ℤ)) * (j.val : ℤ)) := by
    intro j
    rw [← zpow_natCast (zeta p), ← zpow_add₀ (zeta_ne_zero p),
      ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_zeta_zpow p hp]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  split_ifs
  · field_simp [hpC]
  · simp

lemma mubY_span_finrank_eq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p => mubYMat p (tj.1.val + 1) tj.2.val)) =
      (p - 1) ^ 2 + 1 := by
  set S_R : Submodule ℝ (Matrix (Fin p) (Fin p) ℂ) :=
    Submodule.span ℝ
      (Set.range fun tj : Fin (p - 1) × Fin p => mubYMat p (tj.1.val + 1) tj.2.val)
  set S_C : Submodule ℂ (Matrix (Fin p) (Fin p) ℂ) :=
    Submodule.span ℂ
      (Set.range fun tj : Fin (p - 1) × Fin p => mubYMat p (tj.1.val + 1) tj.2.val)
  -- Upper bound via `ker (diagDiffMap p hp.pos)`
  have hupper : Module.finrank ℝ S_R ≤ (p - 1) ^ 2 + 1 := by
    let emb : hermSubmodule p →ₗ[ℝ] Matrix (Fin p) (Fin p) ℂ := (hermSubmodule p).subtype
    have hsub : S_R ≤ (LinearMap.ker (diagDiffMap p hp.pos)).map emb := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨t, j⟩, rfl⟩
      let Ytj : hermSubmodule p := ⟨mubYMat p (t.val + 1) j.val, mubYMat_conjTranspose p _ _⟩
      refine ⟨Ytj, ?_, rfl⟩
      change diagDiffMap p hp.pos Ytj = 0
      ext m
      have hdiag : ∀ l : Fin (2 * p), diagEvalMap p Ytj l = 1 := by
        intro l
        dsimp [diagEvalMap, Ytj]
        have heq := congrArg (fun M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ => M l l)
          (mubAtomMat_eq_qFrame_conj p (t.val + 1) j.val).symm
        change (((qFrame p)ᴴ *
          Matrix.vecMulVec (mubVec p (t.val + 1) j.val) (star (mubVec p (t.val + 1) j.val)) *
          qFrame p) l l).re = 1
        rw [heq]
        simp only [mubAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
        have hunim := mub_atoms_unimodular p hp hp2 (t.val + 1) j.val (by omega)
          (by omega) l
        rw [mul_star_eq_one_of_norm_eq_one hunim, Complex.one_re]
      simp [diagDiffMap, diffFromZeroMap, hdiag]
    calc
      Module.finrank ℝ S_R
          ≤ Module.finrank ℝ ((LinearMap.ker (diagDiffMap p hp.pos)).map emb) :=
            Submodule.finrank_mono hsub
      _ = Module.finrank ℝ (LinearMap.ker (diagDiffMap p hp.pos)) :=
            finrank_map_of_injective emb Subtype.val_injective _
      _ ≤ (p - 1) ^ 2 + 1 := finrank_ker_diagDiffMap_le p hp.pos
  -- Relating complex span finrank to real span finrank
  have hC_le_R : Module.finrank ℂ S_C ≤ Module.finrank ℝ S_R := by
    let b := Module.finBasis ℝ S_R
    have hsubC : S_C ≤ Submodule.span ℂ (Set.range fun i => (b i : Matrix (Fin p) (Fin p) ℂ)) := by
      rw [Submodule.span_le]
      rintro M ⟨tj, rfl⟩
      dsimp only
      have hmemR : mubYMat p (tj.1.val + 1) tj.2.val ∈ S_R :=
        Submodule.subset_span ⟨tj, rfl⟩
      have hrepr := b.sum_repr ⟨mubYMat p (tj.1.val + 1) tj.2.val, hmemR⟩
      have hval := congrArg (fun u : S_R => (u : Matrix (Fin p) (Fin p) ℂ)) hrepr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        real_smul_matrix_eq_complex_smul] at hval
      rw [← hval]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc
      Module.finrank ℂ S_C
          ≤ Module.finrank ℂ
              (Submodule.span ℂ (Set.range fun i => (b i : Matrix (Fin p) (Fin p) ℂ))) :=
            Submodule.finrank_mono hsubC
      _ ≤ (Set.range fun i => (b i : Matrix (Fin p) (Fin p) ℂ)).toFinset.card :=
            finrank_span_le_card _
      _ ≤ Fintype.card (Fin (Module.finrank ℝ S_R)) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
      _ = Module.finrank ℝ S_R := Fintype.card_fin _
  -- Lower bound via linear independence of {1} ∪ {fourierMat p t d} in S_C
  have h1_mem : (1 : Matrix (Fin p) (Fin p) ℂ) ∈ S_C := by
    have h0lt : 0 < p - 1 := by have := hp.two_le; omega
    have hsum := sum_mubVec_outer_eq_p_one p hp.pos 1
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1eq : (1 : Matrix (Fin p) (Fin p) ℂ) =
        (p : ℂ)⁻¹ • ∑ j : Fin p, mubYMat p 1 j.val := by
      change (1 : Matrix (Fin p) (Fin p) ℂ) = (p : ℂ)⁻¹ • ∑ j : Fin p,
        Matrix.vecMulVec (mubVec p 1 j.val) (star (mubVec p 1 j.val))
      rw [hsum, smul_smul, inv_mul_cancel₀ hpC, one_smul]
    rw [h1eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.subset_span ⟨(⟨0, h0lt⟩, j), rfl⟩
  have hF_mem : ∀ t d : Fin (p - 1), fourierMat p t d ∈ S_C := by
    intro t d
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t, j), rfl⟩)
  let fam : Option (Fin (p - 1) × Fin (p - 1)) → S_C := fun
    | none => ⟨1, h1_mem⟩
    | some (t, d) => ⟨fourierMat p t d, hF_mem t d⟩
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hmat :
        α none • (1 : Matrix (Fin p) (Fin p) ℂ) +
          ∑ td : Fin (p - 1) × Fin (p - 1), α (some td) • fourierMat p td.1 td.2 = 0 := by
      have hval := congrArg (fun u : S_C => (u : Matrix (Fin p) (Fin p) ℂ)) hα
      simpa [fam, Fintype.sum_option] using hval
    have hα0 : α none = 0 := by
      have h00 := congrArg
        (fun M : Matrix (Fin p) (Fin p) ℂ => M ⟨0, hp.pos⟩ ⟨0, hp.pos⟩) hmat
      simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one, Matrix.sum_apply, fourierMat_apply p hp.pos] at h00
      have hall0 : ∀ td : Fin (p - 1) × Fin (p - 1),
          α (some td) *
            (if (p : ℤ) ∣ (((⟨0, hp.pos⟩ : Fin p).val : ℤ) - ((⟨0, hp.pos⟩ : Fin p).val : ℤ) -
                ((td.2.val + 1 : ℕ) : ℤ)) then
              (zeta p) ^ (((td.1.val + 1 : ℕ) : ℤ) *
                ((((⟨0, hp.pos⟩ : Fin p).val : ℤ)) ^ 2 - (((⟨0, hp.pos⟩ : Fin p).val : ℤ)) ^ 2))
            else 0) = 0 := by
        intro td
        have hndvd : ¬ (p : ℤ) ∣ (((⟨0, hp.pos⟩ : Fin p).val : ℤ) -
            ((⟨0, hp.pos⟩ : Fin p).val : ℤ) - ((td.2.val + 1 : ℕ) : ℤ)) := by
          intro h
          have hneg : (p : ℤ) ∣ -((td.2.val + 1 : ℕ) : ℤ) := by
            convert h using 1
            simp
          have h' : (p : ℤ) ∣ ((td.2.val + 1 : ℕ) : ℤ) := dvd_neg.mp hneg
          have hN : p ∣ td.2.val + 1 := by exact_mod_cast h'
          exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hN) (by omega)
        simp only [hndvd, ↓reduceIte, mul_zero]
      simp_rw [hall0, Finset.sum_const_zero, add_zero] at h00
      exact h00
    have hαtd : ∀ t₀ d₀ : Fin (p - 1), α (some (t₀, d₀)) = 0 := by
      intro t₀ d₀
      -- Evaluate on the d₀-th cyclic diagonal (z, z - (d₀+1) mod p)
      have hdiag_eq : ∀ z : Fin p,
          ∑ t : Fin (p - 1),
            α (some (t, d₀)) *
              (zeta p) ^ (-(((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2)) *
              (zeta p) ^ ((2 * ((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ)) * (z.val : ℤ)) = 0 := by
        intro z
        let w : Fin p := ⟨(z.val + p - (d₀.val + 1)) % p, Nat.mod_lt _ hp.pos⟩
        have hzw_dvd : (p : ℤ) ∣ ((z.val : ℤ) - (w.val : ℤ) - ((d₀.val + 1 : ℕ) : ℤ)) := by
          set qN : ℕ := (z.val + p - (d₀.val + 1)) / p
          have hmod_nat : (z.val + p - (d₀.val + 1)) % p + p * qN =
              z.val + p - (d₀.val + 1) := Nat.mod_add_div _ _
          have hlt : d₀.val + 1 ≤ z.val + p := by omega
          have hmod_int : ((w.val : ℤ)) + (p : ℤ) * (qN : ℤ) =
              (z.val : ℤ) + (p : ℤ) - ((d₀.val + 1 : ℕ) : ℤ) := by
            dsimp [w]
            omega
          refine ⟨(qN : ℤ) - 1, ?_⟩
          linarith
        have heval := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M z w) hmat
        rw [hα0, zero_smul, zero_add] at heval
        simp only [Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type] at heval
        -- Collapse the d sum to d = d₀
        rw [Finset.sum_comm] at heval
        rw [Finset.sum_eq_single d₀] at heval
        · rw [← heval]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [fourierMat_apply p hp.pos t d₀ z w]
          simp only [hzw_dvd, ↓reduceIte, mul_assoc]
          congr 1
          rw [← zpow_add₀ (zeta_ne_zero p)]
          apply zeta_zpow_eq_of_dvd hp.pos
          rcases hzw_dvd with ⟨q, hq⟩
          have hw_eq : (w.val : ℤ) = (z.val : ℤ) - ((d₀.val + 1 : ℕ) : ℤ) - (p : ℤ) * q := by
            linarith
          rw [hw_eq]
          refine ⟨-(((t.val + 1 : ℕ) : ℤ) *
            (2 * ((z.val : ℤ) - ((d₀.val + 1 : ℕ) : ℤ)) * q - (p : ℤ) * q ^ 2)), ?_⟩
          ring
        · intro d _ hdd₀
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [fourierMat_apply p hp.pos t d z w]
          have hndvd : ¬ (p : ℤ) ∣ ((z.val : ℤ) - (w.val : ℤ) - ((d.val + 1 : ℕ) : ℤ)) := by
            intro hdd
            have hdiff : (p : ℤ) ∣ (((d.val + 1 : ℕ) : ℤ) - ((d₀.val + 1 : ℕ) : ℤ)) := by
              have hsub := dvd_sub hzw_dvd hdd
              convert hsub using 1
              ring
            rcases hdiff with ⟨q, hq⟩
            push_cast at hq
            have hd_lt : (d.val : ℤ) < (p : ℤ) - 1 := by omega
            have hd₀_lt : (d₀.val : ℤ) < (p : ℤ) - 1 := by omega
            have hq0 : q = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) d.val, Nat.cast_nonneg (α := ℤ) d₀.val]
            subst hq0
            exact hdd₀ (Fin.ext (by omega))
          simp only [hndvd, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ d₀) h
      -- Multiply by ζ^{-2 (t₀+1)(d₀+1) z} and sum over z : Fin p
      have hproj :
          ∑ z : Fin p,
            (∑ t : Fin (p - 1),
              α (some (t, d₀)) *
                (zeta p) ^ (-(((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2)) *
                (zeta p) ^ ((2 * ((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ)) * (z.val : ℤ))) *
            (zeta p) ^ (-(2 * ((t₀.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ)) * (z.val : ℤ)) = 0 := by
        simp_rw [hdiag_eq, zero_mul, Finset.sum_const_zero]
      have hproj2 :
          ∑ z : Fin p,
            (∑ t : Fin (p - 1),
              α (some (t, d₀)) *
                (zeta p) ^ (-(((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2)) *
                (zeta p) ^ ((2 * ((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ)) * (z.val : ℤ))) *
            (zeta p) ^ (-(2 * ((t₀.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ)) * (z.val : ℤ)) =
            (p : ℂ) * (α (some (t₀, d₀)) *
              (zeta p) ^ (-(((t₀.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2))) := by
        calc
          _ = ∑ t : Fin (p - 1),
                (α (some (t, d₀)) *
                  (zeta p) ^ (-(((t.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2))) *
                ∑ z : Fin p,
                  (zeta p) ^ ((2 * ((d₀.val + 1 : ℕ) : ℤ) *
                    (((t.val + 1 : ℕ) : ℤ) - ((t₀.val + 1 : ℕ) : ℤ))) * (z.val : ℤ)) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [mul_assoc, ← zpow_add₀ (zeta_ne_zero p)]
                congr 2
                ring
          _ = (p : ℂ) * (α (some (t₀, d₀)) *
                (zeta p) ^ (-(((t₀.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2))) := by
                simp_rw [sum_zeta_zpow p hp.pos]
                rw [Finset.sum_eq_single t₀]
                · simp [mul_comm]
                · intro t _ htt₀
                  have hndvd : ¬ (p : ℤ) ∣ (2 * ((d₀.val + 1 : ℕ) : ℤ) *
                      (((t.val + 1 : ℕ) : ℤ) - ((t₀.val + 1 : ℕ) : ℤ))) := by
                    intro hdvd
                    have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
                    rcases hpI.dvd_or_dvd hdvd with h2d | hdt
                    · rcases hpI.dvd_or_dvd h2d with h2 | hd
                      · have h2N : p ∣ 2 := by exact_mod_cast h2
                        have := Nat.le_of_dvd (by decide) h2N
                        have := hp.two_le
                        exact hp2 (by omega)
                      · have hdN : p ∣ d₀.val + 1 := by exact_mod_cast hd
                        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdN) (by omega)
                    · rcases hdt with ⟨q, hq⟩
                      push_cast at hq
                      have ht_lt : (t.val : ℤ) < (p : ℤ) - 1 := by omega
                      have ht₀_lt : (t₀.val : ℤ) < (p : ℤ) - 1 := by omega
                      have hq0 : q = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) t.val, Nat.cast_nonneg (α := ℤ) t₀.val]
                      subst hq0
                      exact htt₀ (Fin.ext (by omega))
                  simp only [hndvd, ↓reduceIte, mul_zero]
                · intro h; exact absurd (Finset.mem_univ t₀) h
      rw [hproj2] at hproj
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hz_ne : (zeta p) ^ (-(((t₀.val + 1 : ℕ) : ℤ) * ((d₀.val + 1 : ℕ) : ℤ) ^ 2)) ≠ 0 :=
        zpow_ne_zero _ (zeta_ne_zero p)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hproj).resolve_left hpC)).resolve_right hz_ne
    intro x
    cases x with
    | none => exact hα0
    | some td => exact hαtd td.1 td.2
  have hlower : (p - 1) ^ 2 + 1 ≤ Module.finrank ℂ S_C := by
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hle
    have hsq : (p - 1) * (p - 1) = (p - 1) ^ 2 := by ring
    omega
  omega

/-- Theorem 3 (Discrete Fourier span dimension — proved unconditionally for every odd prime `p`):
The real linear span of the `p(p - 1)` rank-1 correlation atoms `mubAtomMat p (t + 1) j`
has exact real dimension `(p - 1)^2 + 1`. -/
theorem mub_span_finrank_eq
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p =>
          mubAtomMat p (tj.1.val + 1) tj.2.val)) = (p - 1) ^ 2 + 1 := by
  have hmap :
      Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p => mubAtomMat p (tj.1.val + 1) tj.2.val) =
      (Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p => mubYMat p (tj.1.val + 1) tj.2.val)).map
        (qFrameConjLin p) := by
    rw [Submodule.map_span]
    congr 1
    ext M
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨tj, rfl⟩
      exact ⟨tj, (mubAtomMat_eq_qFrame_conj p (tj.1.val + 1) tj.2.val).symm⟩
    · rintro ⟨tj, rfl⟩
      exact ⟨tj, mubAtomMat_eq_qFrame_conj p (tj.1.val + 1) tj.2.val⟩
  rw [hmap, finrank_map_of_injective (qFrameConjLin p) (qFrameConjLin_injective p)]
  exact mubY_span_finrank_eq p hp hp2

/-- Any unimodular atom `x x^*` with `x = Qᴴ c` lies in the real span of the MUB atoms. -/
lemma unimodular_range_atom_mem_mub_span
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c : Fin p → ℂ) (hx : ∀ m : Fin (2 * p), ‖(qFrame p)ᴴ.mulVec c m‖ = 1) :
    Matrix.vecMulVec ((qFrame p)ᴴ.mulVec c) (star ((qFrame p)ᴴ.mulVec c)) ∈
      Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p =>
          mubAtomMat p (tj.1.val + 1) tj.2.val) := by
  set S_Y : Submodule ℝ (Matrix (Fin p) (Fin p) ℂ) :=
    Submodule.span ℝ
      (Set.range fun tj : Fin (p - 1) × Fin p => mubYMat p (tj.1.val + 1) tj.2.val)
  let emb : hermSubmodule p →ₗ[ℝ] Matrix (Fin p) (Fin p) ℂ := (hermSubmodule p).subtype
  set K_Y : Submodule ℝ (Matrix (Fin p) (Fin p) ℂ) :=
    (LinearMap.ker (diagDiffMap p hp.pos)).map emb
  have hsub : S_Y ≤ K_Y := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨t, j⟩, rfl⟩
    let Ytj : hermSubmodule p := ⟨mubYMat p (t.val + 1) j.val, mubYMat_conjTranspose p _ _⟩
    refine ⟨Ytj, ?_, rfl⟩
    change diagDiffMap p hp.pos Ytj = 0
    ext m
    have hdiag : ∀ l : Fin (2 * p), diagEvalMap p Ytj l = 1 := by
      intro l
      dsimp [diagEvalMap, Ytj]
      have heq := congrArg (fun M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ => M l l)
        (mubAtomMat_eq_qFrame_conj p (t.val + 1) j.val).symm
      change (((qFrame p)ᴴ *
        Matrix.vecMulVec (mubVec p (t.val + 1) j.val) (star (mubVec p (t.val + 1) j.val)) *
        qFrame p) l l).re = 1
      rw [heq]
      simp only [mubAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [mul_star_eq_one_of_norm_eq_one (mub_atoms_unimodular p hp hp2 (t.val + 1) j.val
        (by omega) (by omega) l), Complex.one_re]
    simp [diagDiffMap, diffFromZeroMap, hdiag]
  have hfin_eq : Module.finrank ℝ S_Y = Module.finrank ℝ K_Y := by
    have h1 : Module.finrank ℝ S_Y = (p - 1) ^ 2 + 1 := mubY_span_finrank_eq p hp hp2
    have h2 : Module.finrank ℝ K_Y ≤ (p - 1) ^ 2 + 1 := by
      dsimp [K_Y]
      rw [finrank_map_of_injective emb Subtype.val_injective]
      exact finrank_ker_diagDiffMap_le p hp.pos
    have h3 := Submodule.finrank_mono hsub
    omega
  have hSY_eq_KY : S_Y = K_Y := Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
  have hcc_herm : Matrix.vecMulVec c (star c) ∈ hermSubmodule p := by
    change (Matrix.vecMulVec c (star c))ᴴ = Matrix.vecMulVec c (star c)
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]
  have hcc_conj := qFrame_conj_vecMulVec p c
  have hcc_mem_KY : Matrix.vecMulVec c (star c) ∈ K_Y := by
    let Ycc : hermSubmodule p := ⟨Matrix.vecMulVec c (star c), hcc_herm⟩
    refine ⟨Ycc, ?_, rfl⟩
    change diagDiffMap p hp.pos Ycc = 0
    ext m
    have hdiag : ∀ l : Fin (2 * p), diagEvalMap p Ycc l = 1 := by
      intro l
      dsimp [diagEvalMap, Ycc]
      rw [hcc_conj]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      rw [mul_star_eq_one_of_norm_eq_one (hx l), Complex.one_re]
    simp [diagDiffMap, diffFromZeroMap, hdiag]
  rw [← hSY_eq_KY] at hcc_mem_KY
  have hmap :
      Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p => mubAtomMat p (tj.1.val + 1) tj.2.val) =
      S_Y.map (qFrameConjLin p) := by
    rw [Submodule.map_span]
    congr 1
    ext M
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨tj, rfl⟩
      exact ⟨tj, (mubAtomMat_eq_qFrame_conj p (tj.1.val + 1) tj.2.val).symm⟩
    · rintro ⟨tj, rfl⟩
      exact ⟨tj, mubAtomMat_eq_qFrame_conj p (tj.1.val + 1) tj.2.val⟩
  rw [hmap, ← hcc_conj]
  exact Submodule.mem_map_of_mem hcc_mem_KY

/-! ### Section 4: Channel matrix correlation property, Choi rank `p`, and operator-system rank `2p - 1` -/

noncomputable def mubYChannel (p : ℕ) (w : Fin (p - 1) → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  ∑ t : Fin (p - 1), ∑ j : Fin p, (w t j : ℂ) • mubYMat p (t.val + 1) j.val

lemma mubChannelMatrix_eq_qFrame_conj (p : ℕ) (w : Fin (p - 1) → Fin p → ℝ) :
    mubChannelMatrix p w = (qFrame p)ᴴ * mubYChannel p w * qFrame p := by
  unfold mubChannelMatrix mubYChannel
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mubAtomMat_eq_qFrame_conj]
  rfl

lemma mubYChannel_conjTranspose (p : ℕ) (w : Fin (p - 1) → Fin p → ℝ) :
    (mubYChannel p w)ᴴ = mubYChannel p w := by
  unfold mubYChannel
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, mubYMat_conjTranspose]

lemma mubChannelMatrix_isCorrelation
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (w : Fin (p - 1) → Fin p → ℝ)
    (hw_nonneg : ∀ t j, 0 ≤ w t j)
    (hw_sum : ∑ t : Fin (p - 1), ∑ j : Fin p, w t j = 1) :
    IsCorrelationMatrix (mubChannelMatrix p w) := by
  let e : Fin ((p - 1) * p) ≃ Fin (p - 1) × Fin p := finProdFinEquiv.symm
  have heq :
      mubChannelMatrix p w =
        ∑ a : Fin ((p - 1) * p),
          (w (e a).1 (e a).2 : ℂ) •
            Matrix.vecMulVec (mubAtomVec p ((e a).1.val + 1) (e a).2.val)
              (star (mubAtomVec p ((e a).1.val + 1) (e a).2.val)) := by
    unfold mubChannelMatrix mubAtomMat
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [heq]
  apply isCorrelationMatrix_of_toroidal
  · intro a; exact hw_nonneg (e a).1 (e a).2
  · rw [← hw_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro a m
    exact mub_atoms_unimodular p hp hp2 ((e a).1.val + 1) (e a).2.val (by omega)
      (by omega) m

lemma mubYChannel_mulVec_injective
    (p : ℕ) (hp : p.Prime) (_hp2 : p ≠ 2)
    (w : Fin (p - 1) → Fin p → ℝ)
    (hw_pos : ∀ t j, 0 < w t j) :
    Function.Injective (mubYChannel p w).mulVecLin := by
  have hker : LinearMap.ker (mubYChannel p w).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hq0 : (∑ a : Fin p, star (v a) * (mubYChannel p w).mulVec v a).re = 0 := by
      have : (mubYChannel p w).mulVec v = 0 := hv
      simp [this]
    have hq_exp :
        (∑ a : Fin p, star (v a) * (mubYChannel p w).mulVec v a).re =
          ∑ t : Fin (p - 1), ∑ j : Fin p,
            w t j * Complex.normSq (∑ b : Fin p, star (mubVec p (t.val + 1) j.val b) * v b) := by
      have hC :
          ∑ a : Fin p, star (v a) * (mubYChannel p w).mulVec v a =
            ∑ t : Fin (p - 1), ∑ j : Fin p,
              (w t j : ℂ) *
                (star (∑ b : Fin p, star (mubVec p (t.val + 1) j.val b) * v b) *
                  (∑ b : Fin p, star (mubVec p (t.val + 1) j.val b) * v b)) := by
        simp only [mubYChannel, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, mubYMat, Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          ∑ a : Fin p, star (v a) *
              ∑ b : Fin p,
                (∑ t : Fin (p - 1), ∑ j : Fin p,
                  (w t j : ℂ) * (mubVec p (t.val + 1) j.val a * star (mubVec p (t.val + 1) j.val b))) *
                  v b
              = ∑ a : Fin p, ∑ b : Fin p, ∑ t : Fin (p - 1), ∑ j : Fin p,
                  (w t j : ℂ) *
                    ((star (v a) * mubVec p (t.val + 1) j.val a) *
                      (star (mubVec p (t.val + 1) j.val b) * v b)) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ t : Fin (p - 1), ∑ j : Fin p, ∑ a : Fin p, ∑ b : Fin p,
                (w t j : ℂ) *
                  ((star (v a) * mubVec p (t.val + 1) j.val a) *
                    (star (mubVec p (t.val + 1) j.val b) * v b)) := by
                rw [Finset.sum_comm]
                calc
                  ∑ b : Fin p, ∑ a : Fin p, ∑ t : Fin (p - 1), ∑ j : Fin p,
                      (w t j : ℂ) *
                        ((star (v a) * mubVec p (t.val + 1) j.val a) *
                          (star (mubVec p (t.val + 1) j.val b) * v b))
                      = ∑ b : Fin p, ∑ t : Fin (p - 1), ∑ a : Fin p, ∑ j : Fin p, _ := by
                        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                  _ = ∑ t : Fin (p - 1), ∑ b : Fin p, ∑ a : Fin p, ∑ j : Fin p, _ :=
                        Finset.sum_comm
                  _ = ∑ t : Fin (p - 1), ∑ b : Fin p, ∑ j : Fin p, ∑ a : Fin p, _ := by
                        refine Finset.sum_congr rfl fun t _ =>
                          Finset.sum_congr rfl fun b _ => Finset.sum_comm
                  _ = ∑ t : Fin (p - 1), ∑ j : Fin p, ∑ b : Fin p, ∑ a : Fin p, _ := by
                        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
                  _ = ∑ t : Fin (p - 1), ∑ j : Fin p, ∑ a : Fin p, ∑ b : Fin p, _ := by
                        refine Finset.sum_congr rfl fun t _ =>
                          Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
                have hpull :
                    ∑ a : Fin p, ∑ b : Fin p,
                        (w t j : ℂ) *
                          ((star (v a) * mubVec p (t.val + 1) j.val a) *
                            (star (mubVec p (t.val + 1) j.val b) * v b)) =
                      (w t j : ℂ) * ∑ a : Fin p, ∑ b : Fin p,
                        ((star (v a) * mubVec p (t.val + 1) j.val a) *
                          (star (mubVec p (t.val + 1) j.val b) * v b)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hq_exp] at hq0
    have h0lt : 0 < p - 1 := by have := hp.two_le; omega
    let t0 : Fin (p - 1) := ⟨0, h0lt⟩
    have ht0_sum : ∑ j : Fin p,
        w t0 j * Complex.normSq (∑ b : Fin p, star (mubVec p 1 j.val b) * v b) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hw_pos t j)) (Complex.normSq_nonneg _))).mp hq0 t0
        (Finset.mem_univ t0)
    have hdot0 : ∀ j : Fin p, ∑ b : Fin p, star (mubVec p 1 j.val b) * v b = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        mul_nonneg (le_of_lt (hw_pos t0 j')) (Complex.normSq_nonneg _))).mp ht0_sum j
        (Finset.mem_univ j)
      have hns := (mul_eq_zero.mp hj).resolve_left (ne_of_gt (hw_pos t0 j))
      exact Complex.normSq_eq_zero.mp hns
    ext a
    have hrec : (p : ℂ) * v a =
        ∑ j : Fin p, mubVec p 1 j.val a * (∑ b : Fin p, star (mubVec p 1 j.val b) * v b) := by
      symm
      calc
        ∑ j : Fin p, mubVec p 1 j.val a * (∑ b : Fin p, star (mubVec p 1 j.val b) * v b)
            = ∑ b : Fin p,
                (∑ j : Fin p, mubVec p 1 j.val a * star (mubVec p 1 j.val b)) * v b := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ b : Fin p, (if a = b then (p : ℂ) else 0) * v b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a b)
                (sum_mubVec_outer_eq_p_one p hp.pos 1)
              simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
              rw [h]
              by_cases hab : a = b <;> simp [hab]
        _ = (p : ℂ) * v a := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdot0, mul_zero, Finset.sum_const_zero] at hrec
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact (mul_eq_zero.mp hrec).resolve_left hpC
  exact LinearMap.ker_eq_bot.mp hker

lemma mubChannelMatrix_rank_eq
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (w : Fin (p - 1) → Fin p → ℝ)
    (hw_pos : ∀ t j, 0 < w t j) :
    (mubChannelMatrix p w).rank = p := by
  rw [Matrix.rank, mubChannelMatrix_eq_qFrame_conj]
  have hle : Module.finrank ℂ (LinearMap.range ((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin) ≤ p := by
    have hcomp :
        ((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin =
          (qFrame p)ᴴ.mulVecLin.comp (mubYChannel p w * qFrame p).mulVecLin := by
      ext v i
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hcomp]
    calc
      Module.finrank ℂ (LinearMap.range ((qFrame p)ᴴ.mulVecLin.comp _))
          ≤ Module.finrank ℂ (LinearMap.range (qFrame p)ᴴ.mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℂ (Fin p → ℂ) := LinearMap.finrank_range_le _
      _ = p := by simp
  have hge : p ≤ Module.finrank ℂ
      (LinearMap.range ((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin) := by
    let ι : (Fin p → ℂ) →ₗ[ℂ] (Fin (2 * p) → ℂ) :=
      { toFun := fun v m => if h : m.val < p then v ⟨m.val, h⟩ else 0
        map_add' := fun u v => by
          ext m
          simp only [Pi.add_apply]
          by_cases h : m.val < p <;> simp [h]
        map_smul' := fun r v => by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases h : m.val < p <;> simp [h] }
    let π : (Fin (2 * p) → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
      { toFun := fun x z => x ⟨z.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : π.comp (((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin.comp ι) =
        (mubYChannel p w).mulVecLin := by
      apply LinearMap.ext
      intro v
      funext a
      simp only [LinearMap.comp_apply, π, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [← Fintype.sum_equiv (finSplitEquiv p) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      dsimp [finSplitEquiv]
      have h1 :
          (∑ b : Fin p,
            ((qFrame p)ᴴ * mubYChannel p w * qFrame p) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
              (if h : b.val < p then v ⟨b.val, h⟩ else 0)) =
            ∑ b : Fin p, mubYChannel p w a b * v b :=
        Finset.sum_congr rfl fun b _ => by simp [b.isLt, qFrame_conj_topLeft]
      have h2 :
          (∑ k : Fin p,
            ((qFrame p)ᴴ * mubYChannel p w * qFrame p) ⟨a.val, by omega⟩ ⟨p + k.val, by omega⟩ *
              (if h : p + k.val < p then v ⟨p + k.val, h⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ p + k.val < p := by omega
          simp only [hnot, ↓reduceDIte, mul_zero]
      exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
    have hinj : Function.Injective (((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin.comp ι) := by
      intro u v huv
      apply mubYChannel_mulVec_injective p hp hp2 w hw_pos
      have h1 :
          (π.comp (((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin.comp ι)) u =
          (π.comp (((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin.comp ι)) v :=
        congrArg π huv
      rw [hcomp] at h1
      exact h1
    calc
      p = Module.finrank ℂ (Fin p → ℂ) := by simp
      _ = Module.finrank ℂ
            (LinearMap.range (((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin.comp ι)) :=
            (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℂ
            (LinearMap.range ((qFrame p)ᴴ * mubYChannel p w * qFrame p).mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

lemma mubChannelMatrix_opSys_rank_eq
    (p : ℕ) (hp : p.Prime) (_hp2 : p ≠ 2)
    (w : Fin (p - 1) → Fin p → ℝ)
    (hw_pos : ∀ t j, 0 < w t j) :
    (hadamard (mubChannelMatrix p w) ((mubChannelMatrix p w).map star)).rank = 2 * p - 1 := by
  set B := mubChannelMatrix p w
  set Y := mubYChannel p w
  have hBY : B = (qFrame p)ᴴ * Y * qFrame p := mubChannelMatrix_eq_qFrame_conj p w
  have hYH : Yᴴ = Y := mubYChannel_conjTranspose p w
  have hBH : Bᴴ = B := by
    rw [hBY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hYH, Matrix.mul_assoc]
  have hBstar : ∀ m n : Fin (2 * p), star (B m n) = B n m := by
    intro m n
    have := congrArg (fun M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ => M n m) hBH
    simpa [Matrix.conjTranspose_apply] using this
  -- Key identity: ((B ∘ B̄) c)_m = Tr(frameAtomMat p m * Y * frameSpanMapC p c * Y)
  have htrace_mulVec : ∀ (c : Fin (2 * p) → ℂ) (m : Fin (2 * p)),
      (hadamard B (B.map star)).mulVec c m =
        Matrix.trace (frameAtomMat p m * Y * frameSpanMapC p c * Y) := by
    intro c m
    simp only [Matrix.mulVec, dotProduct, hadamard, Matrix.of_apply, Matrix.map_apply, hBstar]
    have hlin :
        Matrix.trace (frameAtomMat p m * Y * frameSpanMapC p c * Y) =
          ∑ n : Fin (2 * p), c n * Matrix.trace (frameAtomMat p m * Y * frameAtomMat p n * Y) := by
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
    rw [hlin]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (c n)]
    congr 1
    -- Show `B m n * B n m = Tr(frameAtomMat p m * Y * frameAtomMat p n * Y)`
    rw [hBY]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      frameAtomMat, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ b : Fin p, (∑ a : Fin p, star (qFrame p a m) * Y a b) * qFrame p b n) *
          (∑ a' : Fin p, (∑ c' : Fin p, star (qFrame p c' n) * Y c' a') * qFrame p a' m)
          = ∑ a' : Fin p, ∑ c' : Fin p, ∑ b : Fin p, ∑ a : Fin p,
              qFrame p a' m * star (qFrame p a m) * Y a b * (qFrame p b n * star (qFrame p c' n)) *
                Y c' a' := by
            rw [Finset.sum_mul]
            calc
              _ = ∑ b : Fin p, ∑ a' : Fin p,
                    ((∑ a : Fin p, star (qFrame p a m) * Y a b) * qFrame p b n) *
                      ((∑ c' : Fin p, star (qFrame p c' n) * Y c' a') * qFrame p a' m) := by
                    refine Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
              _ = ∑ a' : Fin p, ∑ b : Fin p,
                    ((∑ a : Fin p, star (qFrame p a m) * Y a b) * qFrame p b n) *
                      ((∑ c' : Fin p, star (qFrame p c' n) * Y c' a') * qFrame p a' m) :=
                    Finset.sum_comm
              _ = ∑ a' : Fin p, ∑ c' : Fin p, ∑ b : Fin p, ∑ a : Fin p,
                    qFrame p a' m * star (qFrame p a m) * Y a b *
                      (qFrame p b n * star (qFrame p c' n)) * Y c' a' := by
                    refine Finset.sum_congr rfl fun a' _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    · simp_rw [Finset.sum_mul, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun c' _ =>
                        Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a' : Fin p, ∑ c' : Fin p,
            (∑ b : Fin p,
              (∑ a : Fin p, qFrame p a' m * star (qFrame p a m) * Y a b) *
                (qFrame p b n * star (qFrame p c' n))) * Y c' a' := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
  -- Show ker ((B ∘ B̄).mulVecLin) = ker (frameSpanMapC p)
  have hker_eq : LinearMap.ker (hadamard B (B.map star)).mulVecLin =
      LinearMap.ker (frameSpanMapC p) := by
    ext c
    constructor
    · intro hc
      rw [LinearMap.mem_ker] at hc ⊢
      set Z : Matrix (Fin p) (Fin p) ℂ := frameSpanMapC p c
      have htr0 : Matrix.trace (Zᴴ * Y * Z * Y) = 0 := by
        have hZH : Zᴴ = ∑ m : Fin (2 * p), star (c m) • frameAtomMat p m := by
          dsimp [Z, frameSpanMapC]
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.conjTranspose_smul, frameAtomMat_conjTranspose]
          rfl
        rw [hZH]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hm := congrArg (fun v : Fin (2 * p) → ℂ => v m) hc
        change (hadamard B (B.map star)).mulVec c m = 0 at hm
        rw [htrace_mulVec c m] at hm
        change star (c m) * Matrix.trace (frameAtomMat p m * Y * Z * Y) = 0
        rw [hm, mul_zero]
      -- Expand Y = ∑_{t,j} w_{t,j} v_{t,j} v_{t,j}^* in Tr(Zᴴ Y Z Y)
      have hquad_re :
          (Matrix.trace (Zᴴ * Y * Z * Y)).re =
            ∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p, ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p,
              (w t₁ j₁ * w t₂ j₂) *
                Complex.normSq
                  (∑ a : Fin p, ∑ b : Fin p,
                    star (mubVec p (t₁.val + 1) j₁.val a) * Z a b *
                      mubVec p (t₂.val + 1) j₂.val b) := by
        have htr_atom : ∀ (u v : Fin p → ℂ),
            Matrix.trace (Zᴴ * Matrix.vecMulVec u (star u) * Z * Matrix.vecMulVec v (star v)) =
              (Complex.normSq (∑ a : Fin p, ∑ b : Fin p, star (u a) * Z a b * v b) : ℂ) := by
          intro u v
          rw [← mul_star_self_eq_normSq]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul, star_star]
          calc
            ∑ i : Fin p, ∑ d : Fin p,
                (∑ c' : Fin p, (∑ a : Fin p, star (Z a i) * (u a * star (u c'))) * Z c' d) *
                  (v d * star (v i))
                = ∑ i : Fin p, ∑ d : Fin p, ∑ c' : Fin p, ∑ a : Fin p,
                    (star (u c') * Z c' d * v d) * (u a * star (Z a i) * star (v i)) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun c' _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = (∑ c' : Fin p, ∑ d : Fin p, star (u c') * Z c' d * v d) *
                  (∑ a : Fin p, ∑ i : Fin p, star (v i) * (star (Z a i) * u a)) := by
                  rw [Finset.sum_mul]
                  calc
                    ∑ i : Fin p, ∑ d : Fin p, ∑ c' : Fin p, ∑ a : Fin p,
                        (star (u c') * Z c' d * v d) * (u a * star (Z a i) * star (v i))
                        = ∑ c' : Fin p, ∑ d : Fin p, ∑ a : Fin p, ∑ i : Fin p,
                            (star (u c') * Z c' d * v d) * (star (v i) * (star (Z a i) * u a)) := by
                          calc
                            _ = ∑ d : Fin p, ∑ i : Fin p, ∑ c' : Fin p, ∑ a : Fin p, _ :=
                                  Finset.sum_comm
                            _ = ∑ d : Fin p, ∑ c' : Fin p, ∑ i : Fin p, ∑ a : Fin p, _ := by
                                  refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
                            _ = ∑ c' : Fin p, ∑ d : Fin p, ∑ i : Fin p, ∑ a : Fin p, _ :=
                                  Finset.sum_comm
                            _ = ∑ c' : Fin p, ∑ d : Fin p, ∑ a : Fin p, ∑ i : Fin p, _ := by
                                  refine Finset.sum_congr rfl fun c' _ =>
                                    Finset.sum_congr rfl fun d _ => Finset.sum_comm
                            _ = _ := by
                                  refine Finset.sum_congr rfl fun c' _ =>
                                    Finset.sum_congr rfl fun d _ =>
                                      Finset.sum_congr rfl fun a _ =>
                                        Finset.sum_congr rfl fun i _ => by ring
                    _ = ∑ c' : Fin p,
                          (∑ d : Fin p, star (u c') * Z c' d * v d) *
                            (∑ a : Fin p, ∑ i : Fin p, star (v i) * (star (Z a i) * u a)) := by
                          refine Finset.sum_congr rfl fun c' _ => ?_
                          rw [Finset.sum_mul]
                          refine Finset.sum_congr rfl fun d _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun a _ => ?_
                          rw [Finset.mul_sum]
        have hY_exp :
            Matrix.trace (Zᴴ * Y * Z * Y) =
              ∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p, ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p,
                ((w t₁ j₁ * w t₂ j₂ : ℝ) : ℂ) *
                  (Complex.normSq
                    (∑ a : Fin p, ∑ b : Fin p,
                      star (mubVec p (t₁.val + 1) j₁.val a) * Z a b *
                        mubVec p (t₂.val + 1) j₂.val b) : ℂ) := by
          dsimp [Y, mubYChannel, mubYMat]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_sum, Matrix.trace_smul]
          -- Note: outer sums are (t₂, j₂) from rightmost Y, inner sums are (t₁, j₁) from middle Y
          have hswap4 :
              ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p, (w t₂ j₂ : ℂ) *
                  (∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p, (w t₁ j₁ : ℂ) *
                    Matrix.trace (Zᴴ * Matrix.vecMulVec (mubVec p (t₁.val + 1) j₁.val)
                      (star (mubVec p (t₁.val + 1) j₁.val)) * Z *
                      Matrix.vecMulVec (mubVec p (t₂.val + 1) j₂.val)
                        (star (mubVec p (t₂.val + 1) j₂.val)))) =
                ∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p, ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p,
                  ((w t₁ j₁ * w t₂ j₂ : ℝ) : ℂ) *
                    (Complex.normSq
                      (∑ a : Fin p, ∑ b : Fin p,
                        star (mubVec p (t₁.val + 1) j₁.val a) * Z a b *
                          mubVec p (t₂.val + 1) j₂.val b) : ℂ) := by
            calc
              _ = ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p, ∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p,
                    ((w t₁ j₁ * w t₂ j₂ : ℝ) : ℂ) *
                      (Complex.normSq
                        (∑ a : Fin p, ∑ b : Fin p,
                          star (mubVec p (t₁.val + 1) j₁.val a) * Z a b *
                            mubVec p (t₂.val + 1) j₂.val b) : ℂ) := by
                    refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun t₁ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j₁ _ => ?_
                    rw [htr_atom]
                    push_cast
                    ring
              _ = ∑ t₂ : Fin (p - 1), ∑ t₁ : Fin (p - 1), ∑ j₂ : Fin p, ∑ j₁ : Fin p, _ := by
                    refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_comm
              _ = ∑ t₁ : Fin (p - 1), ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p, ∑ j₁ : Fin p, _ :=
                    Finset.sum_comm
              _ = ∑ t₁ : Fin (p - 1), ∑ t₂ : Fin (p - 1), ∑ j₁ : Fin p, ∑ j₂ : Fin p, _ := by
                    refine Finset.sum_congr rfl fun t₁ _ =>
                      Finset.sum_congr rfl fun t₂ _ => Finset.sum_comm
              _ = ∑ t₁ : Fin (p - 1), ∑ j₁ : Fin p, ∑ t₂ : Fin (p - 1), ∑ j₂ : Fin p, _ := by
                    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
          exact hswap4
        rw [hY_exp, Complex.re_sum]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hre0 : (Matrix.trace (Zᴴ * Y * Z * Y)).re = 0 := by rw [htr0]; simp
      rw [hquad_re] at hre0
      have h0lt : 0 < p - 1 := by have := hp.two_le; omega
      let t0 : Fin (p - 1) := ⟨0, h0lt⟩
      have hform0 : ∀ j₁ j₂ : Fin p,
          ∑ a : Fin p, ∑ b : Fin p,
            star (mubVec p 1 j₁.val a) * Z a b * mubVec p 1 j₂.val b = 0 := by
        intro j₁ j₂
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t₁ _ =>
          Finset.sum_nonneg fun j₁' _ => Finset.sum_nonneg fun t₂ _ =>
            Finset.sum_nonneg fun j₂' _ =>
              mul_nonneg (mul_nonneg (le_of_lt (hw_pos t₁ j₁')) (le_of_lt (hw_pos t₂ j₂')))
                (Complex.normSq_nonneg _))).mp hre0 t0 (Finset.mem_univ t0)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j₁' _ =>
          Finset.sum_nonneg fun t₂ _ => Finset.sum_nonneg fun j₂' _ =>
            mul_nonneg (mul_nonneg (le_of_lt (hw_pos t0 j₁')) (le_of_lt (hw_pos t₂ j₂')))
              (Complex.normSq_nonneg _))).mp h1 j₁ (Finset.mem_univ j₁)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun t₂ _ =>
          Finset.sum_nonneg fun j₂' _ =>
            mul_nonneg (mul_nonneg (le_of_lt (hw_pos t0 j₁)) (le_of_lt (hw_pos t₂ j₂')))
              (Complex.normSq_nonneg _))).mp h2 t0 (Finset.mem_univ t0)
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j₂' _ =>
          mul_nonneg (mul_nonneg (le_of_lt (hw_pos t0 j₁)) (le_of_lt (hw_pos t0 j₂')))
            (Complex.normSq_nonneg _))).mp h3 j₂ (Finset.mem_univ j₂)
        have hwne : w t0 j₁ * w t0 j₂ ≠ 0 :=
          mul_ne_zero (ne_of_gt (hw_pos t0 j₁)) (ne_of_gt (hw_pos t0 j₂))
        exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hwne)
      ext a₀ b₀
      have hrec : (p : ℂ) * (p : ℂ) * Z a₀ b₀ =
          ∑ j₁ : Fin p, ∑ j₂ : Fin p,
            mubVec p 1 j₁.val a₀ * star (mubVec p 1 j₂.val b₀) *
              (∑ a : Fin p, ∑ b : Fin p,
                star (mubVec p 1 j₁.val a) * Z a b * mubVec p 1 j₂.val b) := by
        symm
        calc
          ∑ j₁ : Fin p, ∑ j₂ : Fin p,
              mubVec p 1 j₁.val a₀ * star (mubVec p 1 j₂.val b₀) *
                (∑ a : Fin p, ∑ b : Fin p,
                  star (mubVec p 1 j₁.val a) * Z a b * mubVec p 1 j₂.val b)
              = ∑ a : Fin p, ∑ b : Fin p,
                ((∑ j₁ : Fin p, mubVec p 1 j₁.val a₀ * star (mubVec p 1 j₁.val a)) *
                  (∑ j₂ : Fin p, mubVec p 1 j₂.val b * star (mubVec p 1 j₂.val b₀))) * Z a b := by
                simp_rw [Finset.mul_sum]
                calc
                  ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ a : Fin p, ∑ b : Fin p,
                      mubVec p 1 j₁.val a₀ * star (mubVec p 1 j₂.val b₀) *
                        (star (mubVec p 1 j₁.val a) * Z a b * mubVec p 1 j₂.val b)
                      = ∑ a : Fin p, ∑ b : Fin p, ∑ j₁ : Fin p, ∑ j₂ : Fin p,
                          (mubVec p 1 j₁.val a₀ * star (mubVec p 1 j₁.val a)) *
                            (mubVec p 1 j₂.val b * star (mubVec p 1 j₂.val b₀)) * Z a b := by
                        calc
                          _ = ∑ j₁ : Fin p, ∑ a : Fin p, ∑ j₂ : Fin p, ∑ b : Fin p, _ := by
                                refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
                          _ = ∑ a : Fin p, ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ b : Fin p, _ :=
                                Finset.sum_comm
                          _ = ∑ a : Fin p, ∑ j₁ : Fin p, ∑ b : Fin p, ∑ j₂ : Fin p, _ := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
                          _ = ∑ a : Fin p, ∑ b : Fin p, ∑ j₁ : Fin p, ∑ j₂ : Fin p, _ := by
                                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                          _ = _ := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun b _ =>
                                    Finset.sum_congr rfl fun j₁ _ =>
                                      Finset.sum_congr rfl fun j₂ _ => by ring
                  _ = _ := by
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                        rw [Finset.sum_mul, Finset.sum_comm]
                        refine Finset.sum_congr rfl fun j₂ _ => ?_
                        rw [← Finset.sum_mul, ← Finset.sum_mul]
          _ = ∑ a : Fin p, ∑ b : Fin p,
                ((if a₀ = a then (p : ℂ) else 0) * (if b = b₀ then (p : ℂ) else 0)) * Z a b := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                have h1 := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M a₀ a)
                  (sum_mubVec_outer_eq_p_one p hp.pos 1)
                have h2 := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M b b₀)
                  (sum_mubVec_outer_eq_p_one p hp.pos 1)
                simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                  Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 h2
                rw [h1, h2]
                by_cases ha : a₀ = a <;> by_cases hb : b = b₀ <;> simp [ha, hb]
          _ = (p : ℂ) * (p : ℂ) * Z a₀ b₀ := by
                rw [Finset.sum_eq_single a₀]
                · rw [Finset.sum_eq_single b₀]
                  · simp
                  · intro b _ hbb₀; simp [hbb₀]
                  · intro h; exact absurd (Finset.mem_univ b₀) h
                · intro a _ haa₀; simp [haa₀.symm]
                · intro h; exact absurd (Finset.mem_univ a₀) h
      simp_rw [hform0, mul_zero, Finset.sum_const_zero] at hrec
      have hpC : (p : ℂ) * (p : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact (mul_eq_zero.mp hrec).resolve_left hpC
    · intro hc
      rw [LinearMap.mem_ker] at hc ⊢
      ext m
      change (hadamard B (B.map star)).mulVec c m = 0
      rw [htrace_mulVec c m, hc, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.rank]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (hadamard B (B.map star)).mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (frameSpanMapC p)
  rw [hker_eq] at hrn1
  rw [finrank_range_frameSpanMapC p hp.pos] at hrn2
  omega

/-! ### Section 5: Range of `Qᴴ` and Björck injection into cyclic `p`-roots -/

/-- Every atom vector `x a` in a toroidal decomposition of `Qᴴ Y Q` lies in `range Qᴴ`,
uniquely represented as `(qFrame p)ᴴ.mulVec c` with `c z = x a z`. -/
lemma toroidal_atom_in_range_qFrame
    {p N : ℕ} (Y : Matrix (Fin p) (Fin p) ℂ)
    (w : Fin N → ℝ) (x : Fin N → Fin (2 * p) → ℂ)
    (hw_pos : ∀ a, 0 < w a)
    (hB : (qFrame p)ᴴ * Y * qFrame p =
      ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a)))
    (a : Fin N) :
    x a = (qFrame p)ᴴ.mulVec (fun z : Fin p => x a ⟨z.val, by omega⟩) := by
  ext m
  by_cases hm : m.val < p
  · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single ⟨m.val, hm⟩]
    · simp [qFrame, hm]
    · intro z _ hzm
      have hne : z.val ≠ m.val := fun h => hzm (Fin.ext h)
      simp [qFrame, hm, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Construct η ∈ ker(qFrame p): η_r = -Q_{r, m} for r < p, η_m = 1, 0 elsewhere
    let η : Fin (2 * p) → ℂ := fun j =>
      if h : j.val < p then -qFrame p ⟨j.val, h⟩ m
      else if j = m then 1 else 0
    have hQη : (qFrame p).mulVec η = 0 := by
      ext z
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Fintype.sum_equiv (finSplitEquiv p) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      dsimp [finSplitEquiv]
      have hleft :
          ∑ r : Fin p, qFrame p z ⟨r.val, by omega⟩ * η ⟨r.val, by omega⟩ = -qFrame p z m := by
        rw [Finset.sum_eq_single z]
        · simp [η, qFrame_topLeft, z.isLt]
        · intro r _ hrz; simp [qFrame_topLeft, hrz.symm]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      have hright :
          ∑ k : Fin p, qFrame p z ⟨p + k.val, by omega⟩ * η ⟨p + k.val, by omega⟩ =
            qFrame p z m := by
        let k₀ : Fin p := ⟨m.val - p, by omega⟩
        have hk₀ : (⟨p + k₀.val, by omega⟩ : Fin (2 * p)) = m := by ext; dsimp [k₀]; omega
        rw [Finset.sum_eq_single k₀]
        · rw [hk₀]
          simp [η, hm]
        · intro k _ hkk₀
          have hnot : ¬ p + k.val < p := by omega
          have hne : (⟨p + k.val, by omega⟩ : Fin (2 * p)) ≠ m := by
            intro heq
            apply hkk₀
            ext
            have := congrArg Fin.val heq
            dsimp [k₀] at this ⊢
            omega
          simp [η, hnot, hne]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      rw [hleft, hright, neg_add_cancel]
    -- Compute ηᴴ * B * η = 0 from Q η = 0
    have hηBη : ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
        star (η i) * ((qFrame p)ᴴ * Y * qFrame p) i j * η j = 0 := by
      have hstep :
          ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
            star (η i) * ((qFrame p)ᴴ * Y * qFrame p) i j * η j =
          ∑ i : Fin (2 * p), star (η i) * ((qFrame p)ᴴ.mulVec (Y.mulVec ((qFrame p).mulVec η))) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep, hQη, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp
    -- Also expand ηᴴ * (∑ b, w b x_b x_b^*) * η = ∑ b, w b |ηᴴ x_b|^2
    rw [hB] at hηBη
    have hquad :
        (∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
            star (η i) *
              (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re =
          ∑ b : Fin N, w b * Complex.normSq (∑ i : Fin (2 * p), star (η i) * x b i) := by
      have hC :
          ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
              star (η i) *
                (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j =
            ∑ b : Fin N, (w b : ℂ) *
              ((∑ i : Fin (2 * p), star (η i) * x b i) *
                star (∑ i : Fin (2 * p), star (η i) * x b i)) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          _ = ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), ∑ b : Fin N,
                (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ b : Fin N, ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
                (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                rw [Finset.sum_comm]
                calc
                  ∑ j : Fin (2 * p), ∑ i : Fin (2 * p), ∑ b : Fin N, _
                      = ∑ j : Fin (2 * p), ∑ b : Fin N, ∑ i : Fin (2 * p), _ := by
                        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                  _ = ∑ b : Fin N, ∑ j : Fin (2 * p), ∑ i : Fin (2 * p), _ := Finset.sum_comm
                  _ = ∑ b : Fin N, ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), _ := by
                        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hpull :
                    ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
                        (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) =
                      (w b : ℂ) * ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
                        ((star (η i) * x b i) * (star (x b j) * η j)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre0 : (∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
        star (η i) *
          (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re = 0 := by
      rw [hηBη]; simp
    rw [hquad] at hre0
    have hterm0 : w a * Complex.normSq (∑ i : Fin (2 * p), star (η i) * x a i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (le_of_lt (hw_pos b)) (Complex.normSq_nonneg _))).mp hre0 a (Finset.mem_univ a)
    have hdot0 : ∑ i : Fin (2 * p), star (η i) * x a i = 0 :=
      Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos a)))
    -- Split ∑ i, star (η i) * x a i = - ∑ z, star (Q z m) * x a z + x a m
    rw [← Fintype.sum_equiv (finSplitEquiv p) _ _ (fun _ => rfl), Fintype.sum_sum_type] at hdot0
    dsimp [finSplitEquiv] at hdot0
    have hL :
        ∑ r : Fin p, star (η ⟨r.val, by omega⟩) * x a ⟨r.val, by omega⟩ =
          -(∑ r : Fin p, star (qFrame p r m) * x a ⟨r.val, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [η, r.isLt]
    have hR :
        ∑ k : Fin p, star (η ⟨p + k.val, by omega⟩) * x a ⟨p + k.val, by omega⟩ = x a m := by
      let k₀ : Fin p := ⟨m.val - p, by omega⟩
      have hk₀ : (⟨p + k₀.val, by omega⟩ : Fin (2 * p)) = m := by ext; dsimp [k₀]; omega
      rw [Finset.sum_eq_single k₀]
      · rw [hk₀]; simp [η, hm]
      · intro k _ hkk₀
        have hnot : ¬ p + k.val < p := by omega
        have hne : (⟨p + k.val, by omega⟩ : Fin (2 * p)) ≠ m := by
          intro heq
          apply hkk₀
          ext
          have := congrArg Fin.val heq
          dsimp [k₀] at this ⊢
          omega
        simp [η, hnot, hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    change (∑ r : Fin p, star (η ⟨r.val, by omega⟩) * x a ⟨r.val, by omega⟩) +
      (∑ k : Fin p, star (η ⟨p + k.val, by omega⟩) * x a ⟨p + k.val, by omega⟩) = 0 at hdot0
    rw [hL, hR] at hdot0
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hdot0)

/-- Björck ratio map `c ↦ (k ↦ c((k + 1) mod p) * star (c k))`. -/
def bjorckMap (p : ℕ) (c : Fin p → ℂ) : Fin p → ℂ :=
  fun k => c ⟨(k.val + 1) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ * star (c k)

/-- Normalized bi-unimodular vectors map into cyclic `p`-roots under `bjorckMap`. -/
lemma bjorckMap_is_cyclicPRoot
    (p : ℕ) (hp : 0 < p) (c : Fin p → ℂ)
    (hc_unim : ∀ m : Fin (2 * p), ‖(qFrame p)ᴴ.mulVec c m‖ = 1) :
    (∀ m : ℕ, 1 ≤ m → m ≤ p - 1 →
      ∑ k : Fin p,
        ∏ r ∈ Finset.range m,
          bjorckMap p c ⟨(k.val + r) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = 0) ∧
    (∏ k : Fin p, bjorckMap p c k = 1) := by
  have hc_norm : ∀ z : Fin p, ‖c z‖ = 1 := by
    intro z
    have h := hc_unim ⟨z.val, by omega⟩
    have heq : (qFrame p)ᴴ.mulVec c ⟨z.val, by omega⟩ = c z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single z]
      · simp [qFrame_topLeft]
      · intro x _ hxz; simp [qFrame_topLeft, hxz]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    rwa [heq] at h
  -- Telescoping product: ∏_{r=0}^{m-1} bjorckMap p c (k + r) = c(k + m) * star (c k)
  have htele : ∀ (k : Fin p) (m : ℕ),
      ∏ r ∈ Finset.range m,
          bjorckMap p c ⟨(k.val + r) % p, Nat.mod_lt _ hp⟩ =
        c ⟨(k.val + m) % p, Nat.mod_lt _ hp⟩ * star (c k) := by
    intro k m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, add_zero]
      have hmod : (⟨k.val % p, Nat.mod_lt _ hp⟩ : Fin p) = k := by
        ext; exact Nat.mod_eq_of_lt k.isLt
      rw [hmod, mul_star_eq_one_of_norm_eq_one (hc_norm k)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      dsimp [bjorckMap]
      have hidx : ((k.val + m) % p + 1) % p = (k.val + (m + 1)) % p := by
        calc
          ((k.val + m) % p + 1) % p = (k.val + m + 1) % p := by simp [Nat.add_mod]
          _ = (k.val + (m + 1)) % p := by rw [Nat.add_assoc]
      have hfin : (⟨((k.val + m) % p + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
          ⟨(k.val + (m + 1)) % p, Nat.mod_lt _ hp⟩ := Fin.ext hidx
      rw [hfin]
      calc
        c ⟨(k.val + m) % p, Nat.mod_lt _ hp⟩ * star (c k) *
            (c ⟨(k.val + (m + 1)) % p, Nat.mod_lt _ hp⟩ *
              star (c ⟨(k.val + m) % p, Nat.mod_lt _ hp⟩))
            = (c ⟨(k.val + m) % p, Nat.mod_lt _ hp⟩ *
                star (c ⟨(k.val + m) % p, Nat.mod_lt _ hp⟩)) *
              (c ⟨(k.val + (m + 1)) % p, Nat.mod_lt _ hp⟩ * star (c k)) := by ring
        _ = c ⟨(k.val + (m + 1)) % p, Nat.mod_lt _ hp⟩ * star (c k) := by
              rw [mul_star_eq_one_of_norm_eq_one (hc_norm _), one_mul]
  constructor
  · -- Vanishing of periodic autocorrelation A_m for 1 ≤ m ≤ p - 1 by inverse DFT
    intro m hm1 hmp
    simp_rw [htele]
    -- For each frequency f : Fin p, |⟨f_f, c⟩|^2 = 1
    have hdft_norm1 : ∀ f : Fin p,
        (p : ℂ)⁻¹ * ∑ z : Fin p, ∑ w : Fin p,
          (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w)) = 1 := by
      intro f
      have hf := mul_star_eq_one_of_norm_eq_one (hc_unim ⟨p + f.val, by omega⟩)
      have hnot : ¬ p + f.val < p := by omega
      have hsub : p + f.val - p = f.val := by omega
      have hval : (qFrame p)ᴴ.mulVec c ⟨p + f.val, by omega⟩ =
          ((Real.sqrt p : ℂ))⁻¹ *
            ∑ z : Fin p, (zeta p) ^ (-((f.val : ℤ) * (z.val : ℤ))) * c z := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, qFrame, Matrix.of_apply,
          hnot, ↓reduceIte, hsub, star_mul, star_inv₀, star_ofReal_C, star_zeta_pow]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by push_cast; ring
      rw [hval] at hf
      have hsq := inv_sqrt_mul_inv_sqrt p
      rw [← hf]
      rw [star_mul, star_inv₀, star_ofReal_C]
      calc
        (p : ℂ)⁻¹ * ∑ z : Fin p, ∑ w : Fin p,
            (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w))
            = (((Real.sqrt p : ℂ))⁻¹ * ((Real.sqrt p : ℂ))⁻¹) *
                ((∑ z : Fin p, (zeta p) ^ (-((f.val : ℤ) * (z.val : ℤ))) * c z) *
                  star (∑ w : Fin p, (zeta p) ^ (-((f.val : ℤ) * (w.val : ℤ))) * c w)) := by
              rw [hsq]
              congr 1
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [star_mul, star_zeta_zpow]
              calc
                (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w))
                    = ((zeta p) ^ (-((f.val : ℤ) * (z.val : ℤ))) *
                        (zeta p) ^ (-(-((f.val : ℤ) * (w.val : ℤ))))) * (c z * star (c w)) := by
                      rw [← zpow_add₀ (zeta_ne_zero p)]
                      congr 2
                      ring
                _ = (zeta p) ^ (-((f.val : ℤ) * (z.val : ℤ))) * c z *
                      (star (c w) * (zeta p) ^ (-(-((f.val : ℤ) * (w.val : ℤ))))) := by ring
        _ = _ := by ring
    -- Multiply hdft_norm1 f by ζ^{m * f} and sum over f : Fin p
    have hsum_lhs : ∑ f : Fin p, (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) * (1 : ℂ) = 0 := by
      simp_rw [mul_one]
      rw [sum_zeta_zpow p hp (m : ℤ)]
      have hndvd : ¬ (p : ℤ) ∣ (m : ℤ) := by
        intro h
        have hN : p ∣ m := by exact_mod_cast h
        exact absurd (Nat.le_of_dvd (by omega) hN) (by omega)
      simp [hndvd]
    have hsum_rhs :
        ∑ f : Fin p, (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
            ((p : ℂ)⁻¹ * ∑ z : Fin p, ∑ w : Fin p,
              (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w))) =
          ∑ w : Fin p, c ⟨(w.val + m) % p, Nat.mod_lt _ hp⟩ * star (c w) := by
      have hswap :
          ∑ f : Fin p, (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
              ((p : ℂ)⁻¹ * ∑ z : Fin p, ∑ w : Fin p,
                (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w))) =
            (p : ℂ)⁻¹ * ∑ w : Fin p, ∑ z : Fin p,
              (c z * star (c w)) *
                ∑ f : Fin p, (zeta p) ^ ((((w.val : ℤ) + (m : ℤ)) - (z.val : ℤ)) * (f.val : ℤ)) := by
        rw [Finset.mul_sum]
        calc
          ∑ f : Fin p, (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
              ((p : ℂ)⁻¹ * ∑ z : Fin p, ∑ w : Fin p,
                (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) * (c z * star (c w)))
              = ∑ f : Fin p, ∑ z : Fin p, ∑ w : Fin p,
                  (p : ℂ)⁻¹ * ((c z * star (c w)) *
                    (zeta p) ^ ((((w.val : ℤ) + (m : ℤ)) - (z.val : ℤ)) * (f.val : ℤ))) := by
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                have hexp : (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
                    (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) =
                    (zeta p) ^ ((((w.val : ℤ) + (m : ℤ)) - (z.val : ℤ)) * (f.val : ℤ)) := by
                  rw [← zpow_add₀ (zeta_ne_zero p)]
                  congr 1; ring
                calc
                  (zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
                      ((p : ℂ)⁻¹ * ((zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)) *
                        (c z * star (c w))))
                      = (p : ℂ)⁻¹ * ((c z * star (c w)) *
                          ((zeta p) ^ ((m : ℤ) * (f.val : ℤ)) *
                            (zeta p) ^ (((w.val : ℤ) - (z.val : ℤ)) * (f.val : ℤ)))) := by ring
                  _ = _ := by rw [hexp]
          _ = ∑ w : Fin p, ∑ z : Fin p, ∑ f : Fin p,
                (p : ℂ)⁻¹ * ((c z * star (c w)) *
                  (zeta p) ^ ((((w.val : ℤ) + (m : ℤ)) - (z.val : ℤ)) * (f.val : ℤ))) := by
                calc
                  _ = ∑ z : Fin p, ∑ f : Fin p, ∑ w : Fin p, _ := Finset.sum_comm
                  _ = ∑ z : Fin p, ∑ w : Fin p, ∑ f : Fin p, _ := by
                        refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
                  _ = ∑ w : Fin p, ∑ z : Fin p, ∑ f : Fin p, _ := Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
      rw [hswap]
      simp_rw [sum_zeta_zpow p hp]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      let z₀ : Fin p := ⟨(w.val + m) % p, Nat.mod_lt _ hp⟩
      rw [Finset.sum_eq_single z₀]
      · have hdvd : (p : ℤ) ∣ ((w.val : ℤ) + (m : ℤ) - (z₀.val : ℤ)) := by
          have hmod : ((w.val + m : ℕ) : ℤ) ≡ (z₀.val : ℤ) [ZMOD (p : ℤ)] := by
            rw [Int.ModEq]
            dsimp [z₀]
            norm_cast
            simp
          simpa using Int.modEq_iff_dvd.mp hmod.symm
        simp only [hdvd, ↓reduceIte]
        dsimp [z₀]
        field_simp [hpC]
      · intro z _ hzz₀
        have hndvd : ¬ (p : ℤ) ∣ ((w.val : ℤ) + (m : ℤ) - (z.val : ℤ)) := by
          intro h
          have h1 : ((w.val + m : ℕ) : ℤ) ≡ (z.val : ℤ) [ZMOD (p : ℤ)] :=
            (Int.modEq_iff_dvd.mpr (by simpa using h)).symm
          have h2 : (w.val + m) % p = z.val % p := by
            have := h1
            rw [Int.ModEq] at this
            exact_mod_cast this
          rw [Nat.mod_eq_of_lt z.isLt] at h2
          exact hzz₀ (Fin.ext h2.symm)
        simp [hndvd]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    simp_rw [hdft_norm1] at hsum_rhs
    rw [hsum_lhs] at hsum_rhs
    exact hsum_rhs.symm
  · -- Product over all k : Fin p equals 1
    simp only [bjorckMap, Finset.prod_mul_distrib]
    let succEquiv : Fin p ≃ Fin p :=
      { toFun := fun k => ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩
        invFun := fun k => ⟨(k.val + p - 1) % p, Nat.mod_lt _ hp⟩
        left_inv := fun k => by
          ext
          dsimp
          by_cases hk : k.val + 1 < p
          · rw [Nat.mod_eq_of_lt hk]
            have h1 : k.val + 1 + p - 1 = k.val + p := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hkeq : k.val + 1 = p := by omega
            rw [hkeq, Nat.mod_self, zero_add]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
        right_inv := fun k => by
          ext
          dsimp
          by_cases hk0 : k.val = 0
          · have hlt : p - 1 < p := by omega
            have h1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt hlt
            have h2 : p - 1 + 1 = p := by omega
            rw [hk0, zero_add, h1, h2, Nat.mod_self]
          · have h1 : (k.val + p - 1) % p = k.val - 1 := by
              have : k.val + p - 1 = (k.val - 1) + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : k.val - 1 + 1 = k.val := by omega
            rw [this, Nat.mod_eq_of_lt k.isLt] }
    have hprod_eq : (∏ k : Fin p, c ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) = ∏ k : Fin p, c k :=
      Fintype.prod_equiv succEquiv _ c (fun _ => rfl)
    rw [hprod_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    exact mul_star_eq_one_of_norm_eq_one (hc_norm k)

/-- `bjorckMap` is injective on unit-modulus vectors normalized at `c 0 = 1`. -/
lemma bjorckMap_injective_of_norm_one
    (p : ℕ) (hp : 0 < p) {c₁ c₂ : Fin p → ℂ}
    (_h1 : ∀ z, ‖c₁ z‖ = 1) (h2 : ∀ z, ‖c₂ z‖ = 1)
    (h01 : c₁ ⟨0, hp⟩ = 1) (h02 : c₂ ⟨0, hp⟩ = 1)
    (heq : bjorckMap p c₁ = bjorckMap p c₂) :
    c₁ = c₂ := by
  have hstep : ∀ n : ℕ, (hn : n < p) → c₁ ⟨n, hn⟩ = c₂ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; rw [h01, h02]
    | succ n ih =>
      intro hn
      have hn' : n < p := Nat.lt_of_succ_lt hn
      have hprev := ih hn'
      have hb := congrArg (fun f : Fin p → ℂ => f ⟨n, hn'⟩) heq
      dsimp [bjorckMap] at hb
      have hmod : (n + 1) % p = n + 1 := Nat.mod_eq_of_lt hn
      have hfin : (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ := Fin.ext hmod
      rw [hfin, hprev] at hb
      have hne : star (c₂ ⟨n, hn'⟩) ≠ 0 := by
        intro h0
        have := h2 ⟨n, hn'⟩
        rw [← norm_star, h0, norm_zero] at this
        norm_num at this
      exact mul_right_cancel₀ hne hb
  ext z
  exact hstep z.val z.isLt

/-- The set of admissible rank-1 correlation atoms `x x^*` with `x ∈ 𝕋^{2p} ∩ range Qᴴ`
is finite whenever `CyclicPRootFinite p` holds. -/
lemma admissible_atoms_finite
    (p : ℕ) (hp : 0 < p) (hfin : CyclicPRootFinite p) :
    { E : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ |
        ∃ x : Fin (2 * p) → ℂ,
          (∀ m, ‖x m‖ = 1) ∧
          (∃ c : Fin p → ℂ, x = (qFrame p)ᴴ.mulVec c) ∧
          E = Matrix.vecMulVec x (star x) }.Finite := by
  let NormBiUnim : Set (Fin p → ℂ) :=
    { c : Fin p → ℂ |
        c ⟨0, hp⟩ = 1 ∧ ∀ m : Fin (2 * p), ‖(qFrame p)ᴴ.mulVec c m‖ = 1 }
  have hNorm_fin : NormBiUnim.Finite := by
    apply Set.Finite.of_finite_image (f := bjorckMap p)
    · refine hfin.subset ?_
      rintro z ⟨c, ⟨_, hc_unim⟩, rfl⟩
      exact bjorckMap_is_cyclicPRoot p hp c hc_unim
    · intro c₁ hc₁ c₂ hc₂ heq
      have hn1 : ∀ z : Fin p, ‖c₁ z‖ = 1 := by
        intro z
        have h := hc₁.2 ⟨z.val, by omega⟩
        have hval : (qFrame p)ᴴ.mulVec c₁ ⟨z.val, by omega⟩ = c₁ z := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single z]
          · simp [qFrame_topLeft]
          · intro x _ hxz; simp [qFrame_topLeft, hxz]
          · intro hz; exact absurd (Finset.mem_univ z) hz
        rwa [hval] at h
      have hn2 : ∀ z : Fin p, ‖c₂ z‖ = 1 := by
        intro z
        have h := hc₂.2 ⟨z.val, by omega⟩
        have hval : (qFrame p)ᴴ.mulVec c₂ ⟨z.val, by omega⟩ = c₂ z := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single z]
          · simp [qFrame_topLeft]
          · intro x _ hxz; simp [qFrame_topLeft, hxz]
          · intro hz; exact absurd (Finset.mem_univ z) hz
        rwa [hval] at h
      exact bjorckMap_injective_of_norm_one p hp hn1 hn2 hc₁.1 hc₂.1 heq
  let toAtom : (Fin p → ℂ) → Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ := fun c =>
    Matrix.vecMulVec ((qFrame p)ᴴ.mulVec c) (star ((qFrame p)ᴴ.mulVec c))
  refine (hNorm_fin.image toAtom).subset ?_
  rintro E ⟨x, hx_unim, ⟨c, rfl⟩, rfl⟩
  have hc0_norm : ‖c ⟨0, hp⟩‖ = 1 := by
    let z0 : Fin p := ⟨0, hp⟩
    have h := hx_unim ⟨z0.val, by omega⟩
    have hval : (qFrame p)ᴴ.mulVec c ⟨z0.val, by omega⟩ = c z0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single z0]
      · simp [qFrame_topLeft]
      · intro x _ hx0; simp [qFrame_topLeft, hx0]
      · intro h0; exact absurd (Finset.mem_univ z0) h0
    rwa [hval] at h
  let α : ℂ := star (c ⟨0, hp⟩)
  have hα_norm : ‖α‖ = 1 := by rw [norm_star, hc0_norm]
  let c' : Fin p → ℂ := α • c
  refine ⟨c', ⟨?_, ?_⟩, ?_⟩
  · simp only [c', Pi.smul_apply, smul_eq_mul, α]
    exact star_mul_eq_one_of_norm_eq_one hc0_norm
  · intro m
    have hmul : (qFrame p)ᴴ.mulVec c' m = α * (qFrame p)ᴴ.mulVec c m := by
      simp only [c', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hmul, norm_mul, hα_norm, one_mul]
    exact hx_unim m
  · dsimp [toAtom, c']
    ext m l
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, star_mul]
    calc
      α * (qFrame p)ᴴ.mulVec c m * (star ((qFrame p)ᴴ.mulVec c l) * star α)
          = (α * star α) * ((qFrame p)ᴴ.mulVec c m * star ((qFrame p)ᴴ.mulVec c l)) := by ring
      _ = (qFrame p)ᴴ.mulVec c m * star ((qFrame p)ᴴ.mulVec c l) := by
            rw [mul_star_eq_one_of_norm_eq_one hα_norm, one_mul]

end SchurMixedUnitaryRank
