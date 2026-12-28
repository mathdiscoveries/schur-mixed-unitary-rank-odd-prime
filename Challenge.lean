/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Palomar Challenge: Quadratic Mixed-Unitary Rank `p² - 2p + 2` for Odd-Prime Schur Channels

Definitions verbatim as in `SchurMixedUnitaryRank/Defs.lean`; six compared theorems
matched by `Solution.lean` via `comparator.json`.

Five theorems are unconditional (`schur_mixed_unitary_iff_toroidal`,
`mub_atoms_unimodular`, `mub_span_finrank_eq`, `zv01_p3_simplex_mixed_unitary_rank`,
`zv01_p3_explicit_rank_five`); the general odd-prime theorem
`zv02_odd_prime_mixed_unitary_rank` is parameterized solely by the atomic external
citation hypothesis `CyclicPRootFinite p` (Haagerup, arXiv:0803.2629, Theorem 3.5).
-/

@[expose] public section

namespace SchurMixedUnitaryRank

open scoped BigOperators Matrix

/-- Entrywise (Hadamard / Schur) product of two `n × n` complex matrices. -/
def hadamard {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i j * B i j

/-- A complex `n × n` matrix `B` is a correlation matrix if it is Hermitian,
positive semidefinite, and has all diagonal entries equal to `1`. -/
def IsCorrelationMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Bᴴ = B ∧
  (∀ v : Fin n → ℂ, 0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (v i) * B i j * v j).re) ∧
  (∀ i : Fin n, B i i = 1)

/-- The Schur channel `X ↦ hadamard B X` admits a mixed-unitary decomposition
of length `N` with strictly positive weights summing to `1`. -/
def HasMixedUnitaryDecomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (U : Fin N → Matrix (Fin n) (Fin n) ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a, U a * (U a)ᴴ = 1 ∧ (U a)ᴴ * U a = 1) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      hadamard B X = ∑ a : Fin N, (w a : ℂ) • (U a * X * (U a)ᴴ))

/-- A toroidal decomposition of length `N` expresses `B` as a convex combination of
`N` outer products `x_a x_a^*` of unimodular vectors with strictly positive weights.
Each outer product has rank one for `n ≥ 1`. Under the empty-matrix convention
for `n = 0`, each has rank zero. -/
def HasToroidalDecomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (x : Fin N → Fin n → ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a i, ‖x a i‖ = 1) ∧
    B = ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))

/-- `N` is the exact mixed-unitary rank of the Schur channel `X ↦ hadamard B X`. -/
def IsMixedUnitaryRank {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  HasMixedUnitaryDecomp B N ∧ ∀ M, HasMixedUnitaryDecomp B M → N ≤ M

/-- Primitive `p`-th root of unity `ζ_p = exp(2πi / p)`. -/
noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- Unnormalized quadratic chirp `v_{t, j}(z) = ζ_p^{t z² + j z}` on `Fin p`.
For an odd prime `p` and `1 ≤ t < p`, divide by `√p` and take `0 ≤ j < p` to obtain the basis. -/
noncomputable def mubVec (p t j : ℕ) : Fin p → ℂ :=
  fun z => (zeta p) ^ (t * z.val ^ 2 + j * z.val)

/-- The `p × 2p` frame matrix `Q = [e_0, …, e_{p-1}, f_0, …, f_{p-1}]`
combining the standard and discrete Fourier orthonormal bases of `ℂ^p`. -/
noncomputable def qFrame (p : ℕ) : Matrix (Fin p) (Fin (2 * p)) ℂ :=
  Matrix.of fun z m =>
    if m.val < p then
      if z.val = m.val then 1 else 0
    else
      ((Real.sqrt p : ℂ))⁻¹ * (zeta p) ^ ((m.val - p) * z.val)

/-- The `2p`-component correlation atom vector `u_{t, j}(m) = ⟨q_m, v_{t, j}⟩`. -/
noncomputable def mubAtomVec (p t j : ℕ) : Fin (2 * p) → ℂ :=
  fun m => ∑ z : Fin p, star (qFrame p z m) * mubVec p t j z

/-- The `2p × 2p` outer product `E_{t, j} = u_{t, j} u_{t, j}^*`. For an odd prime `p` and
`1 ≤ t < p` it is a rank-1 correlation matrix. -/
noncomputable def mubAtomMat (p t j : ℕ) : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
  Matrix.vecMulVec (mubAtomVec p t j) (star (mubAtomVec p t j))

/-- Weighted combination `B_w = ∑_{t=1}^{p-1} ∑_{j=0}^{p-1} w_{t,j} E_{t,j}`
of the `p(p - 1)` MUB correlation atoms. -/
noncomputable def mubChannelMatrix (p : ℕ) (w : Fin (p - 1) → Fin p → ℝ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
  ∑ t : Fin (p - 1), ∑ j : Fin p, (w t j : ℂ) • mubAtomMat p (t.val + 1) j.val

/-- Multiplicity of the minimum entry of a real vector `v : Fin n → ℝ`. -/
noncomputable def minMultiplicity {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun j : Fin n => ∀ j' : Fin n, v j ≤ v j').card

/-- Explicit rational weight vector `(1, 2, 2, 1, 2, 2) / 10` for `p = 3`. -/
noncomputable def zv01WitnessWeights : Fin 2 → Fin 3 → ℝ :=
  fun _ j => if j = 0 then (1 : ℝ) / 10 else (2 : ℝ) / 10

/-- Atomic external citation hypothesis (Haagerup, arXiv:0803.2629, Theorem 3.5):
the set of cyclic `p`-roots in `ℂ^p` is finite. -/
def CyclicPRootFinite (p : ℕ) : Prop :=
  { z : Fin p → ℂ |
      (∀ m : ℕ, 1 ≤ m → m ≤ p - 1 →
        ∑ k : Fin p,
          ∏ r ∈ Finset.range m,
            z ⟨(k.val + r) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = 0) ∧
      (∏ k : Fin p, z k = 1) }.Finite

/-- Theorem 1 (Girard et al., arXiv:2003.14405, Prop. 12 — proved unconditionally):
For every correlation matrix `B`, the Schur channel `X ↦ hadamard B X` admits a
mixed-unitary decomposition of length `N` if and only if `B` admits a toroidal
decomposition of length `N`. -/
theorem schur_mixed_unitary_iff_toroidal
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsCorrelationMatrix B) (N : ℕ) :
    HasMixedUnitaryDecomp B N ↔ HasToroidalDecomp B N := by
  sorry

/-- Theorem 2 (Gauss-sum unimodularity — proved unconditionally for every odd prime `p`):
Every entry of `mubAtomVec p t j` (`1 ≤ t < p`) has modulus `1`. -/
theorem mub_atoms_unimodular
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (t j : ℕ) (ht1 : 1 ≤ t) (htp : t < p) (m : Fin (2 * p)) :
    ‖mubAtomVec p t j m‖ = 1 := by
  sorry

/-- Theorem 3 (Discrete Fourier span dimension — proved unconditionally for every odd prime `p`):
The real linear span of the `p(p - 1)` rank-1 correlation atoms `mubAtomMat p (t + 1) j`
has exact real dimension `(p - 1)^2 + 1`. -/
theorem mub_span_finrank_eq
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun tj : Fin (p - 1) × Fin p =>
          mubAtomMat p (tj.1.val + 1) tj.2.val)) = (p - 1) ^ 2 + 1 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end SchurMixedUnitaryRank
