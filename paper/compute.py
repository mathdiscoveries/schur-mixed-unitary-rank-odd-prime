#!/usr/bin/env python3
"""Hermetic verification and table-emission script for `schur-mixed-unitary-rank-odd-prime`.

Uses pure Python stdlib only (zero third-party imports; zero reads of `.tex`, `.pdf`,
`paper.toml`, or `claims.*`) and recomputes from first principles:
1. Exact arithmetic in Q(i, omega) for the p = 3 MUB frame Q_3 = [I_3 | F_3], verifying
   all 6 cyclic 3-roots, all 6 MUB atoms u_{t,j}, exact unimodularity for all 36 entries,
   the 1-dimensional basis-exchange relation, the 5-term rational toroidal decomposition of
   B_{w*} at w* = (1, 2, 2, 1, 2, 2)/10, and the exact simplex rank formula
   6 - max(mu_1, mu_2) across representative strata plus the boundary point w not> 0.
2. Exact integer Gram-spectrum certification and numerical corroboration across odd primes
   p in {3, 5, 7, 11, 13}: exact integer eigenbasis verification of the Hilbert-Schmidt
   atom Gram matrix G_p (eigenvalues 4p^2(p-1) with mult 1, 4p^2 with mult (p-1)^2, and 0
   with mult p-2, certifying exact real span dimension (p-1)^2 + 1 with zero tolerance),
   numerical entrywise cross-check against G_{a,b} = |<u_a, u_b>|^2, Gauss-sum
   unimodularity of all p(p - 1) atoms u_{t,j} = Q_p^* v_{t,j}, pivoted Cholesky
   (1e-9 tolerance), Fourier diagonal matrices M_{t,d} support disjointness, Choi rank p,
   operator-system dimension 2p - 1, and comparison against Girard et al. (2022) and
   He (2026).
3. Exact rational verification at p = 5 for w_{t,0} = 1/36, w_{t,1..4} = 2/36:
   explicit 17-atom nonnegative MUB decomposition via row shift (-1,-1,-1,3)/36 and
   exhaustive check over all C(20, 4) = 4845 four-zero subsets of the 20 MUB atoms.
"""

from __future__ import annotations

# Standard Library
import cmath
from fractions import Fraction
import itertools
import math

# First Party
from ouropen_emit import Emitter, format_tex_int


# ---------------------------------------------------------------------------
# Exact Q(i, omega) arithmetic for p = 3 (basis {1, omega, i, i*omega})
# where omega^2 = -1 - omega, i^2 = -1, conj(omega) = -1 - omega, conj(i) = -i.
# ---------------------------------------------------------------------------
class Cyclo12:
    """Exact element a + b*omega + c*i + d*i*omega in Q(i, omega)."""

    __slots__ = ('a', 'b', 'c', 'd')

    def __init__(self, a=0, b=0, c=0, d=0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Cyclo12):
            return NotImplemented
        return (self.a, self.b, self.c, self.d) == (
            other.a, other.b, other.c, other.d
        )

    def __add__(self, other: Cyclo12) -> Cyclo12:
        return Cyclo12(
            self.a + other.a,
            self.b + other.b,
            self.c + other.c,
            self.d + other.d,
        )

    def __sub__(self, other: Cyclo12) -> Cyclo12:
        return Cyclo12(
            self.a - other.a,
            self.b - other.b,
            self.c - other.c,
            self.d - other.d,
        )

    def scale(self, q: Fraction) -> Cyclo12:
        return Cyclo12(self.a * q, self.b * q, self.c * q, self.d * q)

    def conj(self) -> Cyclo12:
        return Cyclo12(
            self.a - self.b,
            -self.b,
            -self.c + self.d,
            self.d,
        )

    def __mul__(self, other: Cyclo12) -> Cyclo12:
        def mul_w(x0, x1, y0, y1):
            return (
                x0 * y0 - x1 * y1,
                x0 * y1 + x1 * y0 - x1 * y1,
            )

        r0, r1 = mul_w(self.a, self.b, other.a, other.b)
        s0, s1 = mul_w(self.c, self.d, other.c, other.d)
        t0, t1 = mul_w(self.a, self.b, other.c, other.d)
        u0, u1 = mul_w(self.c, self.d, other.a, other.b)
        return Cyclo12(r0 - s0, r1 - s1, t0 + u0, t1 + u1)

    def inv(self) -> Cyclo12:
        """Exact multiplicative inverse in the field Q(i, omega)."""
        if self == ZERO12:
            raise ZeroDivisionError('Cannot invert zero in Q(i, omega)')
        conj_i = Cyclo12(self.a, self.b, -self.c, -self.d)
        prod_w = self * conj_i
        assert prod_w.c == 0 and prod_w.d == 0
        u, v = prod_w.a, prod_w.b
        norm_q = u * u - u * v + v * v
        assert norm_q != 0
        conj_w = Cyclo12(u - v, -v, 0, 0)
        res = (conj_i * conj_w).scale(Fraction(1) / norm_q)
        assert self * res == ONE12
        return res

    def to_complex(self) -> complex:
        w = complex(-0.5, math.sqrt(3.0) / 2.0)
        return (
            float(self.a)
            + float(self.b) * w
            + float(self.c) * 1j
            + float(self.d) * 1j * w
        )


def cyclo12_matrix_rank(mat: list[list[Cyclo12]]) -> int:
    """Exact matrix rank over Q(i, omega) via exact Gaussian elimination."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    work = [[mat[r][c] for c in range(n)] for r in range(m)]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if work[r][col] != ZERO12:
                piv = r
                break
        if piv is None:
            continue
        if piv != rank:
            work[rank], work[piv] = work[piv], work[rank]
        inv_p = work[rank][col].inv()
        work[rank] = [x * inv_p for x in work[rank]]
        for r in range(rank + 1, m):
            fac = work[r][col]
            if fac != ZERO12:
                work[r] = [
                    work[r][c] - fac * work[rank][c] for c in range(n)
                ]
        rank += 1
    return rank


def build_channel_matrix_exact(
    w_vec: list[Fraction], u_atoms: list[list[Cyclo12]]
) -> list[list[Cyclo12]]:
    """Build B_w = sum_a w_a u_a u_a^* in exact Q(i, omega) arithmetic."""
    n = len(u_atoms[0])
    mat = [[ZERO12 for _ in range(n)] for _ in range(n)]
    for w_a, u in zip(w_vec, u_atoms):
        if w_a == 0:
            continue
        for r in range(n):
            ur = u[r].scale(w_a)
            for c in range(n):
                mat[r][c] = mat[r][c] + ur * u[c].conj()
    return mat


ONE12 = Cyclo12(1, 0, 0, 0)
OMEGA12 = Cyclo12(0, 1, 0, 0)
OMEGA2_12 = Cyclo12(-1, -1, 0, 0)
I12 = Cyclo12(0, 0, 1, 0)
NEG_I12 = Cyclo12(0, 0, -1, 0)
ZERO12 = Cyclo12(0, 0, 0, 0)


def omega_pow(e: int) -> Cyclo12:
    r = e % 3
    if r == 0:
        return ONE12
    if r == 1:
        return OMEGA12
    return OMEGA2_12


def exact_p3_atom_vec(t: int, j: int) -> list[Cyclo12]:
    """Exact u_{t,j} in C^6 for p = 3, t in {1, 2}, j in {0, 1, 2}."""
    vec: list[Cyclo12] = []
    for z in range(3):
        vec.append(omega_pow(t * z * z + j * z))
    for k in range(3):
        d = (j - k) % 3
        if t == 1:
            vec.append(I12 * omega_pow(-(d * d)))
        else:
            vec.append(NEG_I12 * omega_pow(d * d))
    return vec


def exact_outer(u: list[Cyclo12]) -> list[list[Cyclo12]]:
    return [[ui * uj.conj() for uj in u] for ui in u]


def exact_lincomb(
    weights: list[Fraction], mats: list[list[list[Cyclo12]]]
) -> list[list[Cyclo12]]:
    n = len(mats[0])
    out = [[ZERO12 for _ in range(n)] for _ in range(n)]
    for w, m in zip(weights, mats):
        if w == 0:
            continue
        for r in range(n):
            for c in range(n):
                out[r][c] = out[r][c] + m[r][c].scale(w)
    return out


# ---------------------------------------------------------------------------
# Pure-stdlib complex/real linear algebra helpers
# ---------------------------------------------------------------------------
def build_mub_atoms_complex(p: int) -> list[list[complex]]:
    """Return list of p(p - 1) atom vectors u_{t,j} = Q_p^* v_{t,j} in C^{2p}."""
    zeta = cmath.exp(2j * math.pi / p)
    z_pows = [zeta ** e for e in range(p)]
    inv_sqrt_p = 1.0 / math.sqrt(p)
    u_list: list[list[complex]] = []
    for t in range(1, p):
        for j in range(p):
            v = [z_pows[(t * z * z + j * z) % p] for z in range(p)]
            u = list(v)
            for k in range(p):
                s = 0j
                for z in range(p):
                    s += z_pows[(-k * z) % p] * v[z]
                u.append(s * inv_sqrt_p)
            u_list.append(u)
    return u_list


def build_channel_matrix(
    weights: list[float], u_list: list[list[complex]]
) -> list[list[complex]]:
    n = len(u_list[0])
    b_mat = [[0j for _ in range(n)] for _ in range(n)]
    for w, u in zip(weights, u_list):
        if w == 0.0:
            continue
        uc = [x.conjugate() for x in u]
        for r in range(n):
            wu_r = w * u[r]
            row = b_mat[r]
            for c in range(n):
                row[c] += wu_r * uc[c]
    return b_mat


def complex_matrix_rank(
    mat: list[list[complex]], tol: float = 1e-9
) -> tuple[int, float, float]:
    """Complex Gaussian elimination with partial pivoting."""
    m = len(mat)
    n = len(mat[0])
    a = [list(row) for row in mat]
    rank = 0
    min_piv = float('inf')
    max_rem = 0.0
    col = 0
    while rank < m and col < n:
        best_r = rank
        best_val = abs(a[rank][col])
        for r in range(rank + 1, m):
            v = abs(a[r][col])
            if v > best_val:
                best_val = v
                best_r = r
        if best_val <= tol:
            max_rem = max(max_rem, best_val)
            col += 1
            continue
        if best_r != rank:
            a[rank], a[best_r] = a[best_r], a[rank]
        piv = a[rank][col]
        min_piv = min(min_piv, abs(piv))
        inv_piv = 1.0 / piv
        piv_row = a[rank]
        for r in range(rank + 1, m):
            factor = a[r][col] * inv_piv
            if factor == 0j:
                continue
            row = a[r]
            row[col] = 0j
            for c in range(col + 1, n):
                row[c] -= factor * piv_row[c]
        rank += 1
        col += 1
    for r in range(rank, m):
        for c in range(n):
            max_rem = max(max_rem, abs(a[r][c]))
    return rank, min_piv, max_rem


def hermitian_psd_pivoted_cholesky(
    mat: list[list[complex]], tol: float = 1e-9
) -> tuple[int, float, float, float]:
    """Pivoted Cholesky on Hermitian PSD matrix.

    Returns (rank, min_kept_pivot, max_dropped_diag, min_dropped_diag).
    """
    n = len(mat)
    a = [list(row) for row in mat]
    rank = 0
    min_piv = float('inf')
    for k in range(n):
        best_i = k
        best_d = a[k][k].real
        for i in range(k + 1, n):
            d = a[i][i].real
            if d > best_d:
                best_d = d
                best_i = i
        if best_d <= tol:
            break
        if best_i != k:
            a[k], a[best_i] = a[best_i], a[k]
            for r in range(n):
                a[r][k], a[r][best_i] = a[r][best_i], a[r][k]
        piv = a[k][k].real
        min_piv = min(min_piv, piv)
        inv_piv = 1.0 / piv
        for i in range(k + 1, n):
            lik = a[i][k] * inv_piv
            row_i = a[i]
            row_k = a[k]
            for j in range(k + 1, n):
                row_i[j] -= lik * row_k[j]
        rank += 1
    rem_diags = [a[i][i].real for i in range(rank, n)]
    max_rem = max(rem_diags) if rem_diags else 0.0
    min_rem = min(rem_diags) if rem_diags else 0.0
    return rank, min_piv, max_rem, min_rem


def exact_integer_gram_spectrum_check(
    p: int, u_list: list[list[complex]]
) -> tuple[bool, int, float]:
    """Certify exact integer Gram matrix G_p and its full integer eigenbasis.

    Because Q_p Q_p^* = 2 I_p, <E_{t,j}, E_{t',j'}>_HS = 4 |<v_{t,j}, v_{t',j'}>|^2,
    which equals 4p^2 delta_{j,j'} for t = t' and 4p for t != t'.
    Verifies exact integer eigenbasis G_p v = lambda v for:
      - 1 all-ones vector with eigenvalue 4 p^2 (p - 1),
      - (p - 1)^2 row-zero-sum vectors (unique pivots (r, j) for j >= 1) with eigenvalue 4 p^2,
      - (p - 2) basis-exchange null vectors (unique pivots on row r < p - 2) with eigenvalue 0,
    confirming exact real span rank (p - 1)^2 + 1 with zero floating-point tolerance,
    plus entrywise cross-check against the numerical Gram matrix |<u_a, u_b>|^2.
    """
    m = p * (p - 1)
    diag_val = 4 * p * p
    off_val = 4 * p
    gram_int = [
        [
            (diag_val if a == b else 0) if (a // p == b // p) else off_val
            for b in range(m)
        ]
        for a in range(m)
    ]

    def matvec_int(vec: list[int]) -> list[int]:
        return [
            sum(row[b] * vec[b] for b in range(m))
            for row in gram_int
        ]

    # (1) Leading eigenvector (all ones), eigenvalue 4 p^2 (p - 1)
    v_all = [1] * m
    lam_top = 4 * p * p * (p - 1)
    ok = matvec_int(v_all) == [lam_top * x for x in v_all]

    # (2) (p - 1)^2 row-zero-sum eigenvectors, eigenvalue 4 p^2
    row_vecs: list[list[int]] = []
    for r in range(p - 1):
        for j in range(1, p):
            v = [0] * m
            v[r * p + 0] = -1
            v[r * p + j] = 1
            row_vecs.append(v)
            if matvec_int(v) != [diag_val * x for x in v]:
                ok = False
            if sum(a * b for a, b in zip(v, v_all)) != 0:
                ok = False

    # (3) (p - 2) basis-exchange null vectors, eigenvalue 0
    null_vecs: list[list[int]] = []
    for r in range(p - 2):
        v = [0] * m
        for j in range(p):
            v[r * p + j] = 1
            v[(p - 2) * p + j] = -1
        null_vecs.append(v)
        if matvec_int(v) != [0] * m:
            ok = False
        if sum(a * b for a, b in zip(v, v_all)) != 0:
            ok = False

    # Cross-eigenspace orthogonality between row-zero-sum and null spaces
    for rv in row_vecs:
        for nv in null_vecs:
            if sum(a * b for a, b in zip(rv, nv)) != 0:
                ok = False

    # Exact basis-size identity: 1 + (p - 1)^2 + (p - 2) == p(p - 1)
    exact_rank = 1 + len(row_vecs)
    if exact_rank + len(null_vecs) != m:
        ok = False

    # Cross-check exact integer G_p against complex numerical Gram |<u_a, u_b>|^2
    n = len(u_list[0])
    uc_list = [[x.conjugate() for x in u] for u in u_list]
    max_diff = 0.0
    for i in range(m):
        ui_c = uc_list[i]
        for j in range(i, m):
            uj = u_list[j]
            ip = 0j
            for idx in range(n):
                ip += ui_c[idx] * uj[idx]
            val = ip.real * ip.real + ip.imag * ip.imag
            diff = abs(val - gram_int[i][j])
            if diff > max_diff:
                max_diff = diff
    return ok, exact_rank, max_diff


def real_gram_rank(
    u_list: list[list[complex]], tol: float = 1e-9
) -> tuple[int, float, float]:
    """Compute real span rank of {u_a u_a^*} via Gram matrix G_{a,b} = |<u_a, u_b>|^2."""
    k_cnt = len(u_list)
    n = len(u_list[0])
    uc_list = [[x.conjugate() for x in u] for u in u_list]
    gram: list[list[float]] = [[0.0] * k_cnt for _ in range(k_cnt)]
    for i in range(k_cnt):
        ui_c = uc_list[i]
        gram[i][i] = float(n * n)
        for j in range(i + 1, k_cnt):
            uj = u_list[j]
            ip = 0j
            for m_idx in range(n):
                ip += ui_c[m_idx] * uj[m_idx]
            val = ip.real * ip.real + ip.imag * ip.imag
            gram[i][j] = val
            gram[j][i] = val
    # Pivoted symmetric Cholesky on real PSD Gram matrix
    rank = 0
    min_piv = float('inf')
    for k in range(k_cnt):
        best_i = k
        best_d = gram[k][k]
        for i in range(k + 1, k_cnt):
            if gram[i][i] > best_d:
                best_d = gram[i][i]
                best_i = i
        if best_d <= tol:
            break
        if best_i != k:
            gram[k], gram[best_i] = gram[best_i], gram[k]
            for r in range(k_cnt):
                gram[r][k], gram[r][best_i] = gram[r][best_i], gram[r][k]
        piv = gram[k][k]
        min_piv = min(min_piv, piv)
        inv_piv = 1.0 / piv
        row_k = gram[k]
        for i in range(k + 1, k_cnt):
            lik = gram[i][k] * inv_piv
            if lik == 0.0:
                continue
            row_i = gram[i]
            for j in range(i, k_cnt):
                val = row_i[j] - lik * row_k[j]
                row_i[j] = val
                gram[j][i] = val
        rank += 1
    rem_diags = [abs(gram[i][i]) for i in range(rank, k_cnt)]
    max_rem = max(rem_diags) if rem_diags else 0.0
    return rank, min_piv, max_rem


def min_mult_exact(row: list[Fraction]) -> int:
    m = min(row)
    return sum(1 for x in row if x == m)


def box1_instant_witness_check() -> None:
    """Verbatim replay of Box 1 (pure Python stdlib, p = 3 witness w*)."""
    import cmath, math
    w = cmath.exp(2j * math.pi / 3)
    v = [[w**((t*z*z + j*z) % 3) for z in range(3)]
         for t in (1, 2) for j in range(3)]
    U = [vi + [sum(w**((-k*z)%3)*vi[z] for z in range(3))
               / math.sqrt(3) for k in range(3)] for vi in v]
    w6 = [1/10, 2/10, 2/10, 1/10, 2/10, 2/10]
    w5 = [1/5, 3/10, 3/10, 0, 1/10, 1/10]
    B = lambda c: [[sum(ci*u[r]*u[s].conjugate()
        for ci, u in zip(c, U)) for s in range(6)] for r in range(6)]
    assert all(abs(abs(x) - 1) < 1e-12 for u in U for x in u)
    assert all(abs(B(w6)[r][s] - B(w5)[r][s]) < 1e-12
               for r in range(6) for s in range(6))


def main() -> None:
    box1_instant_witness_check()
    em = Emitter()

    # ------------------------------------------------------------------
    # 1. Exact p = 3 verification in Q(i, omega)
    # ------------------------------------------------------------------
    p3_atoms_exact: list[list[list[Cyclo12]]] = []
    p3_vecs_exact: list[list[Cyclo12]] = []
    u3_num = build_mub_atoms_complex(3)

    max_exact_vs_num_err = 0.0
    for idx, (t, j) in enumerate([(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]):
        u_ex = exact_p3_atom_vec(t, j)
        p3_vecs_exact.append(u_ex)
        for m_idx, val in enumerate(u_ex):
            em.check(
                f'p3_exact_unimod_{t}_{j}_{m_idx}',
                val * val.conj() == ONE12,
                f'exact modulus^2 == 1 for u_{{{t},{j}}}({m_idx})',
            )
            err = abs(val.to_complex() - u3_num[idx][m_idx])
            max_exact_vs_num_err = max(max_exact_vs_num_err, err)
        p3_atoms_exact.append(exact_outer(u_ex))

    em.check(
        'p3_exact_matches_numeric',
        max_exact_vs_num_err < 1e-14,
        f'max error = {max_exact_vs_num_err:.3e}',
    )

    # Basis-exchange identity: sum_j E_{1,j} == sum_j E_{2,j}
    sum_t1 = exact_lincomb([Fraction(1)] * 3, p3_atoms_exact[:3])
    sum_t2 = exact_lincomb([Fraction(1)] * 3, p3_atoms_exact[3:])
    em.check(
        'p3_basis_exchange_exact',
        sum_t1 == sum_t2,
        'exact identity sum_j E_{1,j} = sum_j E_{2,j} in Q(i, omega)',
    )

    # All 6 cyclic 3-roots (permutations of {1, omega, omega^2})
    roots3 = [ONE12, OMEGA12, OMEGA2_12]
    cyc3_perms = list(itertools.permutations(roots3))
    for p_idx, (z0, z1, z2) in enumerate(cyc3_perms):
        em.check(
            f'cyc3_root_{p_idx}',
            (z0 + z1 + z2 == ZERO12)
            and (z0 * z1 + z1 * z2 + z2 * z0 == ZERO12)
            and (z0 * z1 * z2 == ONE12),
            f'cyclic 3-root permutation {p_idx}',
        )
    em.emit('p3CyclicRootsCount', len(cyc3_perms), note='exact count of cyclic 3-roots')
    em.emit(
        'p3AtomEntriesCount',
        len(p3_vecs_exact) * len(p3_vecs_exact[0]),
        note='6 atoms x 6 entries = 36 exact Q(i, omega) unimodular entries at p = 3',
    )

    # Explicit rational witness w* = (1, 2, 2, 1, 2, 2)/10 and 5-term decomposition
    w_star = [
        Fraction(1, 10), Fraction(2, 10), Fraction(2, 10),
        Fraction(1, 10), Fraction(2, 10), Fraction(2, 10),
    ]
    w_five = [
        Fraction(1, 5), Fraction(3, 10), Fraction(3, 10),
        Fraction(0), Fraction(1, 10), Fraction(1, 10),
    ]
    em.check('p3_wstar_sum', sum(w_star) == Fraction(1), 'sum(w*) == 1')
    em.check('p3_wfive_sum', sum(w_five) == Fraction(1), 'sum(w_five) == 1')
    b_wstar = exact_lincomb(w_star, p3_atoms_exact)
    b_wfive = exact_lincomb(w_five, p3_atoms_exact)
    em.check(
        'p3_five_term_exact_match',
        b_wstar == b_wfive,
        '5-term decomposition (1/5, 3/10, 3/10, 0, 1/10, 1/10) reproduces B_{w*} exactly',
    )
    for r in range(6):
        em.check(f'p3_bstar_diag_{r}', b_wstar[r][r] == ONE12, f'B_{{w*}}[{r},{r}] == 1')
        for c in range(6):
            em.check(
                f'p3_bstar_herm_{r}_{c}',
                b_wstar[r][c] == b_wstar[c][r].conj(),
                f'Hermitian entry ({r},{c})',
            )

    rank_b_wstar = cyclo12_matrix_rank(b_wstar)
    b_wstar_sq_exact = [[x * x.conj() for x in row] for row in b_wstar]
    s_b_wstar = cyclo12_matrix_rank(b_wstar_sq_exact)
    b_wstar_c = [[b_wstar[r][c].to_complex() for c in range(6)] for r in range(6)]
    _, _, _, min_rem_b = hermitian_psd_pivoted_cholesky(b_wstar_c, tol=1e-10)
    wstar_support = sum(1 for x in w_five if x > 0)
    em.check('p3_wstar_psd', min_rem_b > -1e-12, f'min remaining diag = {min_rem_b:.3e}')
    em.check('p3_wstar_choi_rank', rank_b_wstar == 3, f'exact Q(i,omega) rank(B_w*) = {rank_b_wstar}')
    em.check('p3_wstar_opsys_rank', s_b_wstar == 5, f'exact Q(i,omega) rank(B_w* o conj(B_w*)) = {s_b_wstar}')
    em.check('p3_wstar_five_support', wstar_support == 5, f'support(w_five) = {wstar_support}')

    # Representative p = 3 simplex table (including boundary remark)
    p3_profiles = [
        (
            'Uniform centre',
            '$(1,1,1,\\,1,1,1)/6$',
            [Fraction(1, 6)] * 6,
            True,
        ),
        (
            'One-row minimum tie',
            '$(1,1,3,\\,1,2,2)/10$',
            [Fraction(1, 10), Fraction(1, 10), Fraction(3, 10),
             Fraction(1, 10), Fraction(2, 10), Fraction(2, 10)],
            True,
        ),
        (
            'Both-row minimum tie',
            '$(1,1,3,\\,1,1,3)/10$',
            [Fraction(1, 10), Fraction(1, 10), Fraction(3, 10),
             Fraction(1, 10), Fraction(1, 10), Fraction(3, 10)],
            True,
        ),
        (
            'Explicit rank-$5$ witness',
            '$(1,2,2,\\,1,2,2)/10$',
            w_star,
            True,
        ),
        (
            'Boundary ($w \\not> 0$)',
            '$(0,1,1,\\,0,1,1)/4$',
            [Fraction(0), Fraction(1, 4), Fraction(1, 4),
             Fraction(0), Fraction(1, 4), Fraction(1, 4)],
            False,
        ),
    ]
    p3_table_lines: list[str] = []
    for label, w_tex, w_vec, strict_pos in p3_profiles:
        em.check(f'p3_profile_sum_{label}', sum(w_vec) == Fraction(1), label)
        mu1 = min_mult_exact(w_vec[:3])
        mu2 = min_mult_exact(w_vec[3:])
        m1 = min(w_vec[:3])
        m2 = min(w_vec[3:])
        cand_supps = []
        for lam in (-m1, Fraction(0), m2):
            shifted = [w_vec[j] + lam for j in range(3)] + [w_vec[3 + j] - lam for j in range(3)]
            if all(x >= 0 for x in shifted):
                cand_supps.append(sum(1 for x in shifted if x > 0))
        exact_n = min(cand_supps)
        b_mat_exact = build_channel_matrix_exact(w_vec, p3_vecs_exact)
        r_val = cyclo12_matrix_rank(b_mat_exact)
        b_sq_exact = [[x * x.conj() for x in row] for row in b_mat_exact]
        s_val = cyclo12_matrix_rank(b_sq_exact)
        em.check(f'p3_profile_r_{label}', r_val == 3, f'{label}: exact r={r_val}')
        em.check(f'p3_profile_s_{label}', s_val == 5, f'{label}: exact s={s_val}')
        if strict_pos:
            formula_n = 6 - max(mu1, mu2)
            em.check(
                f'p3_profile_formula_{label}',
                exact_n == formula_n,
                f'{label}: {exact_n} vs {formula_n}',
            )
            formula_str = f'${formula_n}$'
        else:
            em.check(f'p3_boundary_drop_{label}', exact_n == 4, 'boundary drop to 4')
            formula_str = 'n/a ($w \\not> 0$)'
        p3_table_lines.append(
            f'{label} & {w_tex} & $({mu1}, {mu2})$ & ${r_val}$ & ${s_val}$ '
            f'& {formula_str} & ${exact_n}$ \\\\'
        )
    em.emit_table('p3SimplexRows', '\n'.join(p3_table_lines))

    # ------------------------------------------------------------------
    # 2. Odd-prime scaling verification for p in {3, 5, 7, 11, 13}
    # ------------------------------------------------------------------
    primes = [3, 5, 7, 11, 13]
    scaling_rows: list[str] = []
    max_unimod_err_all = 0.0
    max_fourier_err_all = 0.0
    min_gram_piv_all = float('inf')
    max_gram_rem_all = 0.0

    for p in primes:
        u_atoms = build_mub_atoms_complex(p)
        num_atoms = p * (p - 1)
        expected_dim = (p - 1) ** 2 + 1
        expected_s = 2 * p - 1

        # (a) Unimodularity check
        unimod_err = max(abs(abs(entry) - 1.0) for u in u_atoms for entry in u)
        max_unimod_err_all = max(max_unimod_err_all, unimod_err)
        em.check(f'unimod_p{p}', unimod_err < 1e-12, f'p={p} err={unimod_err:.3e}')

        # (b) Exact integer Gram-spectrum certification + pivoted Cholesky corroboration
        int_ok, int_rank, gram_num_diff = exact_integer_gram_spectrum_check(p, u_atoms)
        em.check(
            f'exact_int_gram_spectrum_p{p}',
            int_ok and int_rank == expected_dim and gram_num_diff < 1e-11,
            f'p={p} exact_int_rank={int_rank} max_num_diff={gram_num_diff:.3e}',
        )
        real_rank, min_piv, max_rem = real_gram_rank(u_atoms, tol=1e-9)
        em.check(
            f'span_dim_p{p}',
            real_rank == expected_dim,
            f'p={p} rank={real_rank} expected={expected_dim}',
        )
        min_gram_piv_all = min(min_gram_piv_all, min_piv)
        max_gram_rem_all = max(max_gram_rem_all, max_rem)

        # (c) Discrete Fourier basis M_{t,d} disjoint support check
        zeta = cmath.exp(2j * math.pi / p)
        z_pows = [zeta ** e for e in range(p)]
        for t in range(1, p):
            v_rows = [
                [z_pows[(t * z * z + j * z) % p] for z in range(p)]
                for j in range(p)
            ]
            for d in range(p):
                ferr = 0.0
                for z0 in range(p):
                    for w0 in range(p):
                        acc = 0j
                        for j in range(p):
                            acc += (
                                z_pows[(-j * d) % p]
                                * v_rows[j][z0]
                                * v_rows[j][w0].conjugate()
                            )
                        val = acc / p
                        if (z0 - w0) % p == d:
                            exp_val = z_pows[(t * d * (z0 + w0)) % p]
                        else:
                            exp_val = 0j
                        ferr = max(ferr, abs(val - exp_val))
                max_fourier_err_all = max(max_fourier_err_all, ferr)
                em.check(f'fourier_p{p}_t{t}_d{d}', ferr < 1e-12, f'ferr={ferr:.3e}')

        # (d) Positive rational channel matrix B_w
        denom = (p - 1) * (2 * p - 1)
        w_test = [
            1.0 / denom if j == 0 else 2.0 / denom
            for _ in range(1, p)
            for j in range(p)
        ]
        b_mat = build_channel_matrix(w_test, u_atoms)
        choi_r, _, _ = complex_matrix_rank(b_mat, tol=1e-9)
        b_sq = [[x * x.conjugate() for x in row] for row in b_mat]
        op_s, _, _ = complex_matrix_rank(b_sq, tol=1e-9)
        em.check(f'choi_rank_p{p}', choi_r == p, f'p={p} r={choi_r}')
        em.check(f'opsys_rank_p{p}', op_s == expected_s, f'p={p} s={op_s}')

        # (e) Table row (Girard et al. Ex. 17 unconditional only when d = p - 1 is a prime power)
        quad_lb = p * p - 2 * p + 2
        he_ub = p * p - p
        gap = he_ub - quad_lb
        em.check(f'quad_formula_p{p}', quad_lb == expected_dim and gap == p - 2, f'p={p}')
        if p in (3, 5):
            ex17_str = f'${2 * p - 2}$'
        else:
            ex17_str = '---'
        scaling_rows.append(
            f'${p}$ & ${2 * p}$ & ${format_tex_int(num_atoms)}$ & ${expected_s}$ '
            f'& {ex17_str} & ${format_tex_int(quad_lb)}$ '
            f'& ${format_tex_int(he_ub)}$ & ${gap}$ \\\\'
        )

        if p == 5:
            em.emit('linearP5', 2 * p - 2, note='Girard et al. Example 17 bound 2p - 2 at p = 5 (prime-power d = 4)')
            em.emit('quadLbP5', quad_lb, note='p^2 - 2p + 2 at p = 5')
            em.emit('heUbP5', he_ub, note='p^2 - p at p = 5')
            em.emit('atomsP5', num_atoms, note='p(p - 1) at p = 5')
            em.emit('opsysP5', expected_s, note='2p - 1 at p = 5')
        elif p == 7:
            em.emit('quadLbP7', quad_lb, note='p^2 - 2p + 2 at p = 7')
            em.emit('heUbP7', he_ub, note='p^2 - p at p = 7')
        elif p == 13:
            em.emit('quadLbP13', quad_lb, note='p^2 - 2p + 2 at p = 13')
            em.emit('heUbP13', he_ub, note='p^2 - p at p = 13')

    em.emit_table('primeScalingRows', '\n'.join(scaling_rows))
    em.emit('primeCountChecked', len(primes), note='number of odd primes verified numerically')

    # ------------------------------------------------------------------
    # 3. Computational illustration at p = 5: explicit weights (1,2,2,2,2)/36 per basis
    # ------------------------------------------------------------------
    p5_raw = [1 if j == 0 else 2 for _ in range(4) for j in range(5)]
    p5_denom = sum(p5_raw)
    w5 = [Fraction(val, p5_denom) for val in p5_raw]
    em.check('p5_w5_sum', sum(w5) == Fraction(1), 'sum(w5) == 1')
    # Explicit 17-atom nonnegative MUB decomposition via nullspace shift (-1, -1, -1, +3)/36
    p5_shifts = [Fraction(-1, p5_denom), Fraction(-1, p5_denom),
                 Fraction(-1, p5_denom), Fraction(3, p5_denom)]
    w5_17 = [w5[idx] + p5_shifts[idx // 5] for idx in range(len(w5))]
    em.check(
        'p5_explicit_17_mub_decomp',
        sum(p5_shifts) == Fraction(0)
        and all(x >= 0 for x in w5_17)
        and sum(w5_17) == Fraction(1)
        and sum(1 for x in w5_17 if x > 0) == 17,
        f'support={sum(1 for x in w5_17 if x > 0)} via shift (-1,-1,-1,+3)/36',
    )
    four_zero_feasible = 0
    total_four_subsets = 0
    for subset in itertools.combinations(range(len(w5)), 4):
        total_four_subsets += 1
        lam_req: dict[int, Fraction] = {}
        ok = True
        for idx_i in subset:
            blk = idx_i // 5
            val = -w5[idx_i]
            if val < Fraction(-1, p5_denom):
                ok = False
                break
            if blk in lam_req and lam_req[blk] != val:
                ok = False
                break
            lam_req[blk] = val
        if ok and len(lam_req) == 4 and sum(lam_req.values()) == Fraction(0):
            four_zero_feasible += 1
    em.check(
        'p5_no_16_mub_decomp',
        four_zero_feasible == 0 and total_four_subsets == 4845,
        f'checked {total_four_subsets} 4-zero subsets, feasible={four_zero_feasible}',
    )
    em.emit('p5FourSubsetsCount', total_four_subsets, note='C(20, 4) = 4845 4-zero MUB subsets at p = 5')
    em.emit('p5WitnessDenom', p5_denom, note='denominator of explicit p = 5 weight vector (1,2,2,2,2)/36 per basis')

    em.check(
        'gram_pivot_gap_clean',
        min_gram_piv_all > 0.5 and max_gram_rem_all < 1e-10,
        f'min_piv={min_gram_piv_all:.4f}, max_rem={max_gram_rem_all:.3e}',
    )
    em.save()


if __name__ == '__main__':
    main()
