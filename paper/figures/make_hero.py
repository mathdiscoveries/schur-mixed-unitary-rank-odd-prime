#!/usr/bin/env python3
"""Generate Page-1 wide hero banner for `schur-mixed-unitary-rank-odd-prime`."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Polygon


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'hero_schur_mub_banner.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    # Target wide aspect ratio ~3.7:1 (11.1 x 3.0 in at 300 DPI)
    fig = plt.figure(figsize=(11.1, 3.0), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 3, width_ratios=[1.18, 1.34, 0.96], wspace=0.22,
                          left=0.02, right=0.985, top=0.87, bottom=0.14)

    navy = '#1B365D'
    gold = '#C58B2B'
    teal = '#0F766E'
    slate = '#475569'
    light_bg = '#F8FAFC'
    crimson = '#B91C1C'

    # ------------------------------------------------------------------
    # Panel A: MUB Frame Construction (Q_p = [I_p | F_p] -> T^{2p})
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_xlim(0, 10)
    ax_a.set_ylim(0, 6)
    ax_a.axis('off')
    ax_a.set_title('A. Odd-Prime MUB Frame Construction', fontsize=9.8,
                   fontweight='bold', color=navy, loc='left', pad=6)

    boxes = [
        (0.2, 4.15, 9.6, 1.45, '#EFF6FF', navy,
         r'Frame $Q_p = [I_p \mid F_p] \in M_{p,2p}(\mathbb{C})$',
         r'$p - 1$ quadratic MUBs: $v_{t,j}(z) = \zeta_p^{tz^2 + jz}$'),
        (0.2, 2.20, 9.6, 1.45, '#F0FDFA', teal,
         r'$p(p-1)$ Unimodular Atoms $u_{t,j} = Q_p^* v_{t,j} \in \mathbb{T}^{2p}$',
         r'Gauss sum $|u_{t,j}(m)| = 1$; $\dim_{\mathbb{R}}\mathrm{span}\{u_{t,j}u_{t,j}^*\} = (p-1)^2 + 1$'),
        (0.2, 0.25, 9.6, 1.45, '#FEF9EE', gold,
         r'Schur Channel $\Phi_{B_w}(X) = B_w \circ X$ on $M_{2p}(\mathbb{C})$',
         r'$\exists\, w > 0$ ($\mathbb{Q}$): $r = p$, $s = 2p - 1$, exact rank $N = p^2 - 2p + 2$'),
    ]
    for x, y, w, h, fc, ec, t1, t2 in boxes:
        rect = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.12,rounding_size=0.22',
                              facecolor=fc, edgecolor=ec, linewidth=1.2)
        ax_a.add_patch(rect)
        ax_a.text(x + 0.25, y + h - 0.44, t1, fontsize=8.0, fontweight='bold',
                  color=navy, va='center', ha='left')
        ax_a.text(x + 0.25, y + 0.42, t2, fontsize=7.25, color='#1E293B',
                  va='center', ha='left')

    for y_top, y_bot in [(4.12, 3.70), (2.17, 1.75)]:
        ax_a.annotate('', xy=(5.0, y_bot), xytext=(5.0, y_top),
                      arrowprops=dict(arrowstyle='-|>', color=slate, lw=1.3))

    # ------------------------------------------------------------------
    # Panel B: Quadratic Lower Bound vs Upper Bounds and Linear Baseline
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor(light_bg)
    ax_b.set_title('B. Odd-Prime Quadratic Window vs. Prior Bounds', fontsize=9.8,
                   fontweight='bold', color=navy, loc='left', pad=6)

    r_cont = np.linspace(2, 13.4, 200)
    ub_he = r_cont**2 - r_cont
    ub_girard = r_cont**2 - r_cont + 1
    lb_quad_curve = r_cont**2 - 2 * r_cont + 2
    r_graph = np.linspace(3, 13, 100)
    lb_graph = r_graph ** (np.log(4.0) / np.log(3.0))

    primes = np.array([3, 5, 7, 11, 13])
    quad_vals = primes**2 - 2 * primes + 2
    ex17_r = np.array([3, 5])
    ex17_n = np.array([4, 8])
    graph_r = np.array([3, 9])
    graph_n = np.array([4, 16])

    # Shaded optimal window [p^2 - 2p + 2, p^2 - p] for odd prime r >= 3
    r_win = np.linspace(3, 13, 120)
    ax_b.fill_between(r_win, r_win**2 - 2 * r_win + 2, r_win**2 - r_win,
                      color='#DBEAFE', alpha=0.72, label=r'Odd-prime window $[p^2-2p+2,\, p^2-p]$')

    ax_b.plot(r_cont, ub_girard, linestyle=':', color='#94A3B8', lw=1.0,
              label=r'Girard et al. upper $r^2-r+1$')
    ax_b.plot(r_cont, ub_he, linestyle='--', color=navy, lw=1.45,
              label=r'He (2026) upper $r^2-r$')
    ax_b.plot(r_cont, lb_quad_curve, linestyle=':', color=teal, lw=1.0, alpha=0.50)
    ax_b.scatter(primes, quad_vals, color=teal, edgecolor='white', linewidth=0.7,
                 s=44, zorder=5, label=r'This work (odd prime $p$): $p^2-2p+2$')
    ax_b.plot(r_graph, lb_graph, linestyle='-.', color='#7C3AED', lw=1.25, alpha=0.85,
              label=r'Graph-Schur tensor ($3^k \mapsto 4^k$, guide)')
    # Both families pass through (3, 4): an open square around a small triangle
    ax_b.scatter(ex17_r, ex17_n, facecolor='none', edgecolor=crimson, marker='s',
                 s=62, linewidth=1.5, zorder=6,
                 label=r'Girard et al. Ex. 17 ($d = p-1$ prime power)')
    ax_b.scatter(graph_r, graph_n, color='#7C3AED', marker='^', s=17, zorder=7)

    # Direct clean point labels with zero curve or axis collisions
    ax_b.annotate('(3, 5)', xy=(3, 5), xytext=(2.15, 34),
                  fontsize=7.1, fontweight='bold', color=teal,
                  arrowprops=dict(arrowstyle='->', color=teal, lw=0.8, shrinkA=1, shrinkB=4))
    ax_b.annotate('(5, 17)', xy=(5, 17), xytext=(3.65, 48),
                  fontsize=7.1, fontweight='bold', color=teal,
                  arrowprops=dict(arrowstyle='->', color=teal, lw=0.8, shrinkA=1, shrinkB=4))
    ax_b.annotate('(3, 4): Ex. 17 and graph-Schur coincide', xy=(3, 4), xytext=(5.75, -4.5),
                  fontsize=6.6, color='#334155', va='center', ha='left',
                  arrowprops=dict(arrowstyle='->', color='#334155', lw=0.7, shrinkA=1, shrinkB=5))
    ax_b.text(7.38, 30, '(7, 37)', fontsize=7.1, fontweight='bold', color=teal)
    ax_b.text(11.15, 84, '(11, 101)', fontsize=7.1, fontweight='bold', color=teal)
    ax_b.text(11.35, 176, '(13, 145)', fontsize=7.1, fontweight='bold', color=teal)

    ax_b.set_xlabel('Choi rank $r$', fontsize=8.5, color='#1E293B')
    ax_b.set_ylabel('Mixed-unitary rank $N$', fontsize=8.5, color='#1E293B')
    ax_b.set_xlim(2.0, 13.7)
    ax_b.set_ylim(-12, 232)
    ax_b.set_xticks([3, 5, 7, 9, 11, 13])
    ax_b.set_yticks([0, 40, 80, 120, 160, 200])
    ax_b.tick_params(labelsize=7.8)
    ax_b.grid(True, linestyle=':', alpha=0.45, color='#CBD5E1')
    ax_b.legend(loc='upper left', fontsize=6.9, frameon=True, facecolor='white',
                framealpha=0.92, edgecolor='#CBD5E1', handlelength=1.6, borderpad=0.30)

    # ------------------------------------------------------------------
    # Panel C: p = 3 Symmetric Simplex Slice (w_1 = w_2)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[0, 2])
    ax_c.set_aspect('equal')
    ax_c.axis('off')
    ax_c.set_title(r'C. Exact $p=3$ Rank Map ($w_1=w_2$)', fontsize=9.8,
                   fontweight='bold', color=navy, loc='left', pad=6)

    # Equilateral triangle vertices:
    # V0 = (1/2, 0, 0) top, V1 = (0, 1/2, 0) bottom-left, V2 = (0, 0, 1/2) bottom-right
    v0 = np.array([0.5, np.sqrt(3) / 2])
    v1 = np.array([0.0, 0.0])
    v2 = np.array([1.0, 0.0])

    def bary(a: float, b: float, c: float) -> np.ndarray:
        s = a + b + c
        return (a / s) * v0 + (b / s) * v1 + (c / s) * v2

    tri = Polygon([v0, v1, v2], closed=True, facecolor='#CCFBF1',
                  edgecolor=navy, linewidth=1.35, linestyle=(0, (4, 2.5)))
    ax_c.add_patch(tri)

    center = bary(1, 1, 1)
    # Three N = 4 rays: from center toward each vertex (where the OTHER two tie for minimum)
    for vx in (v0, v1, v2):
        ax_c.plot([center[0], vx[0]], [center[1], vx[1]],
                  color=gold, linewidth=2.3, zorder=3)

    # The formula covers the open simplex only: open circles at the excluded vertices
    ax_c.scatter([v0[0], v1[0], v2[0]], [v0[1], v1[1], v2[1]], facecolor='white',
                 edgecolor=navy, linewidth=1.1, s=26, zorder=6)
    ax_c.text(0.50, -0.085, 'open interior only', fontsize=6.8, style='italic',
              ha='center', va='center', color=slate)

    # Center N = 3 point
    ax_c.scatter([center[0]], [center[1]], color=navy, s=46, zorder=5)
    # Explicit witness w* = (1/10, 2/10, 2/10)
    w_pt = bary(1, 2, 2)
    ax_c.scatter([w_pt[0]], [w_pt[1]], color=crimson, marker='*', s=95, zorder=6)

    # Labels with zero overlap
    ax_c.text(v0[0], v0[1] + 0.055, r'$w_{t,0}=\frac{1}{2}$', fontsize=7.6, ha='center', color=navy)
    ax_c.text(v1[0] - 0.03, v1[1] - 0.08, r'$w_{t,1}=\frac{1}{2}$', fontsize=7.6, ha='center', color=navy)
    ax_c.text(v2[0] + 0.03, v2[1] - 0.08, r'$w_{t,2}=\frac{1}{2}$', fontsize=7.6, ha='center', color=navy)

    ax_c.annotate(r'$N=4$ (tie rays)', xy=(0.50, 0.62), xytext=(0.76, 0.72),
                  fontsize=7.2, fontweight='bold', color='#92400E', ha='left',
                  arrowprops=dict(arrowstyle='->', color='#92400E', lw=0.85))
    ax_c.annotate(r'$N=3$ ($\mu=3$)', xy=center, xytext=(0.82, 0.44),
                  fontsize=7.4, fontweight='bold', color=navy, ha='left',
                  arrowprops=dict(arrowstyle='->', color=navy, lw=0.9))
    ax_c.annotate(r'$w^*$ ($N=5$)', xy=w_pt, xytext=(0.91, 0.21),
                  fontsize=7.5, fontweight='bold', color=crimson, ha='left',
                  arrowprops=dict(arrowstyle='->', color=crimson, lw=0.9))
    ax_c.text(0.28, 0.26, r'$N=5$', fontsize=8.0, fontweight='bold', color=teal, ha='center')

    ax_c.set_xlim(-0.18, 1.38)
    ax_c.set_ylim(-0.14, 0.98)

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
