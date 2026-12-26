#!/usr/bin/env python3
"""Generate body figure: p = 3 simplex rank strata and real-span singular-value cliff."""

from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon


def build_mub_real_coords(p: int) -> np.ndarray:
    zeta = np.exp(2j * np.pi / p)
    z = np.arange(p)[:, None]
    k = np.arange(p)[None, :]
    f_mat = (zeta ** (z * k)) / np.sqrt(p)
    q_frame = np.hstack([np.eye(p, dtype=np.complex128), f_mat])
    zv = np.arange(p)
    n = 2 * p
    rows = []
    for t in range(1, p):
        for j in range(p):
            v = zeta ** ((t * zv * zv + j * zv) % p)
            u = q_frame.conj().T @ v
            mat = np.outer(u, u.conj())
            coords = []
            for i in range(n):
                coords.append(float(mat[i, i].real))
                for col in range(i + 1, n):
                    coords.append(math.sqrt(2.0) * float(mat[i, col].real))
                    coords.append(math.sqrt(2.0) * float(mat[i, col].imag))
            rows.append(coords)
    return np.array(rows, dtype=np.float64)


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'p3_simplex_and_spectrum.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    fig = plt.figure(figsize=(10.2, 3.9), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 2, width_ratios=[1.16, 1.24], wspace=0.22,
                          left=0.02, right=0.98, top=0.88, bottom=0.15)

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    crimson = '#B91C1C'

    # ------------------------------------------------------------------
    # Panel A: p = 3 symmetric slice (w_1 = w_2)
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_aspect('equal')
    ax_a.axis('off')
    ax_a.set_title(r'A. Exact Rank Strata on $p=3$ Slice ($w_1 = w_2$)',
                   fontsize=9.6, fontweight='bold', color=navy, loc='left', pad=6)

    v0 = np.array([0.5, np.sqrt(3) / 2])
    v1 = np.array([0.0, 0.0])
    v2 = np.array([1.0, 0.0])

    def bary(a: float, b: float, c: float) -> np.ndarray:
        s = a + b + c
        return (a / s) * v0 + (b / s) * v1 + (c / s) * v2

    tri = Polygon([v0, v1, v2], closed=True, facecolor='#CCFBF1',
                  edgecolor=navy, linewidth=1.4)
    ax_a.add_patch(tri)

    ctr = bary(1, 1, 1)
    for vx in (v0, v1, v2):
        ax_a.plot([ctr[0], vx[0]], [ctr[1], vx[1]], color=gold, lw=2.5, zorder=3)

    # Mark center (N=3), witness w* (N=5), tied-min point (1,1,3)/10 (N=4), boundary (0,1/4,1/4) (N=4)
    w_star = bary(1, 2, 2)
    w_tie = bary(1, 1, 3)
    w_bnd = bary(0, 1, 1)

    ax_a.scatter([ctr[0]], [ctr[1]], color=navy, s=55, zorder=6)
    ax_a.scatter([w_star[0]], [w_star[1]], color=crimson, marker='*', s=120, zorder=7)
    ax_a.scatter([w_tie[0]], [w_tie[1]], color='#92400E', marker='s', s=42, zorder=6)
    ax_a.scatter([w_bnd[0]], [w_bnd[1]], color='#475569', marker='D', s=42, zorder=6)

    ax_a.text(v0[0], v0[1] + 0.045, r'$(1/2, 0, 0)$', fontsize=7.6, ha='center', color=navy)
    ax_a.text(v1[0] - 0.04, v1[1] - 0.065, r'$(0, 1/2, 0)$', fontsize=7.6, ha='center', color=navy)
    ax_a.text(v2[0] + 0.04, v2[1] - 0.065, r'$(0, 0, 1/2)$', fontsize=7.6, ha='center', color=navy)

    ax_a.annotate('Uniform centre\n' + r'($N=3$, $\mu=3$)', xy=ctr, xytext=(0.74, 0.72),
                  fontsize=7.2, fontweight='bold', color=navy, ha='left',
                  arrowprops=dict(arrowstyle='->', color=navy, lw=0.9))
    ax_a.annotate('Tie ray ' + r'$(1,1,3)/10$' + '\n' + r'($N=4$, $\mu=2$)',
                  xy=w_tie, xytext=(0.86, 0.36),
                  fontsize=7.2, color='#92400E', fontweight='bold', ha='left',
                  arrowprops=dict(arrowstyle='->', color='#92400E', lw=0.9))
    ax_a.annotate('Witness ' + r'$w^*$' + '\n' + r'($N=5$, $\mu=1$)',
                  xy=w_star, xytext=(0.14, -0.17),
                  fontsize=7.2, color=crimson, fontweight='bold', ha='center',
                  arrowprops=dict(arrowstyle='->', color=crimson, lw=0.9))
    ax_a.annotate('Boundary ' + r'$(0,1/4,1/4)$' + '\n' + r'($N=4$, outside $w>0$)',
                  xy=w_bnd, xytext=(0.74, -0.18),
                  fontsize=7.1, color='#475569', ha='center',
                  arrowprops=dict(arrowstyle='->', color='#475569', lw=0.9))

    ax_a.annotate(r'$N = 5$' + '\n' + '(interior off\ntie rays & centre)',
                  xy=(0.35, 0.38), xytext=(-0.18, 0.45),
                  fontsize=6.9, fontweight='bold', color=teal, ha='center', va='center',
                  arrowprops=dict(arrowstyle='->', color=teal, lw=0.85))

    ax_a.set_xlim(-0.42, 1.48)
    ax_a.set_ylim(-0.27, 0.98)

    # ------------------------------------------------------------------
    # Panel B: Singular values of the p(p-1) MUB atoms in real Hermitian coords
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor('#F8FAFC')
    ax_b.set_title(r'B. Real-Span Rank Cliff of $\{E_{t,j}\}$ at $(p-1)^2 + 1$',
                   fontsize=9.6, fontweight='bold', color=navy, loc='left', pad=6)

    styles = [
        (3, navy, 'o', r'$p=3$: $6$ atoms, rank $5$ ($1$ null)'),
        (5, teal, 's', r'$p=5$: $20$ atoms, rank $17$ ($3$ null)'),
        (7, crimson, '^', r'$p=7$: $42$ atoms, rank $37$ ($5$ null)'),
    ]
    floor_sv = 1e-16
    for p_val, col, mk, lbl in styles:
        svs = np.linalg.svd(build_mub_real_coords(p_val), compute_uv=False)
        svs_plot = np.maximum(svs, floor_sv)
        idx = np.arange(1, len(svs) + 1)
        ax_b.semilogy(idx, svs_plot, marker=mk, markersize=4.2, linewidth=1.25,
                      color=col, label=lbl, alpha=0.92)
        cutoff = (p_val - 1) ** 2 + 1
        ax_b.axvline(cutoff + 0.5, color=col, linestyle=':', linewidth=1.0, alpha=0.65)

    ax_b.axhline(1e-12, color='#64748B', linestyle='--', linewidth=0.9, alpha=0.7)
    ax_b.text(20.5, 4e-12, r'plotting tolerance ($10^{-12}$)', fontsize=7.2, color='#475569')
    ax_b.text(
        27.6, 5e-2,
        r'exact plateau: $\sigma_1 = 2p\sqrt{p-1}$,' + '\n' + r'$\sigma_k = 2p$ ($2 \leq k \leq (p-1)^2+1$)',
        fontsize=6.7, color='#1E293B', ha='center', va='top',
        bbox=dict(facecolor='white', edgecolor='#CBD5E1', alpha=0.95, pad=2.5),
    )

    ax_b.set_xlabel('Singular-value index $k$', fontsize=8.5, color='#1E293B')
    ax_b.set_ylabel(r'Singular value $\sigma_k$ (log scale)', fontsize=8.5, color='#1E293B')
    ax_b.set_xlim(0.5, 43.5)
    ax_b.set_ylim(5e-17, 7e1)
    ax_b.tick_params(labelsize=7.8)
    ax_b.grid(True, which='major', linestyle=':', alpha=0.45, color='#CBD5E1')
    ax_b.legend(loc='center', bbox_to_anchor=(0.64, 0.50), fontsize=6.9, frameon=True,
                facecolor='white', framealpha=0.95, edgecolor='#CBD5E1')

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
