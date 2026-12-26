#!/usr/bin/env python3
"""Generate Section 1 Discovery & Proof Architecture schematic."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def draw_box(ax, x, y, w, h, title, lines, fc, ec, title_color='#1B365D'):
    patch = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.08,rounding_size=0.16',
                           facecolor=fc, edgecolor=ec, linewidth=1.25)
    ax.add_patch(patch)
    ax.text(x + 0.18, y + h - 0.22, title, fontsize=7.8, fontweight='bold',
            color=title_color, va='top', ha='left')
    y_cur = y + h - 0.60
    for line in lines:
        ax.text(x + 0.18, y_cur, line, fontsize=7.0, color='#1E293B', va='top', ha='left')
        y_cur -= 0.37


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'discovery_architecture.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(11.0, 4.65), dpi=300, facecolor='white')
    ax.set_xlim(0, 16.9)
    ax.set_ylim(0, 7.35)
    ax.axis('off')

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#B45309'
    slate = '#475569'

    # Header band
    ax.text(0.20, 7.02, 'Discovery & Proof Architecture: Quadratic Mixed-Unitary Rank for Odd-Prime Schur Channels',
            fontsize=10.3, fontweight='bold', color=navy, va='center')
    ax.text(0.20, 6.60, 'Six tracked Lean 4 statements (v4.35.0): 2 core theorems (1 unconditional, 1 conditional on CyclicPRootFinite p) + 4 unconditional supporting results',
            fontsize=7.7, color=slate, va='center')

    # Column 1: Core Algebraic & Fourier Engine (Unconditional Lean 4)
    draw_box(
        ax, 0.20, 4.02, 5.05, 2.15,
        '1. Frame & MUB Atoms',
        [
            r'• $Q_p = [I_p \mid F_p] \in M_{p,2p}(\mathbb{C})$ (std + DFT)',
            r'• Chirps $v_{t,j}(z) = \zeta_p^{tz^2+jz}$, $u_{t,j} = Q_p^* v_{t,j}$',
            r'• Prop. 5 (C01): mixed-unitary $\leftrightarrow$ toroidal',
            r'• Prop. 6 (C02): $|u_{t,j}(m)| = 1$ (Gauss sum)',
        ],
        fc='#EFF6FF', ec=navy,
    )
    draw_box(
        ax, 0.20, 1.38, 5.05, 2.15,
        '2. Fourier Inversion & Span',
        [
            r'• $M_{t,d}$: $j$-DFT of $v_{t,j} v_{t,j}^*$ (disjoint cyclic diag.)',
            r'• Thm. 7 (C03): $\dim_{\mathbb{R}}\mathrm{span}\{E_{t,j}\} = (p-1)^2+1$',
            r'• For $w > 0$: Choi rank $r = p$, $s = 2p - 1$',
            r'• Support trap: $u \in \mathbb{T}^{2p} \cap \mathrm{range}(Q_p^*) \Rightarrow u u^* \in \mathcal{E}_p$',
        ],
        fc='#F0FDFA', ec=teal,
    )

    # Column 2: Admissible Atom Finiteness (Two Tracks)
    draw_box(
        ax, 5.92, 4.02, 5.05, 2.15,
        '3a. p = 3 Vieta Classification',
        [
            r'• Björck ratios $z = (c_{k+1}\bar{c}_k)_k$: a cyclic $3$-root',
            r'• Vieta: $(u-z_0)(u-z_1)(u-z_2) = u^3 - 1$',
            r'• Exact 6 atoms $\mathcal{E} = \{E_{t,j}\}$, 1-D nullspace',
            r'• Proves CyclicPRootFinite 3 inside Lean 4',
        ],
        fc='#F0FDF4', ec='#15803D', title_color='#14532D',
    )
    draw_box(
        ax, 5.92, 1.38, 5.05, 2.15,
        '3b. General Odd Prime p',
        [
            r'• Björck injection into cyclic $p$-roots (Lean 4)',
            r'• Sole external citation: CyclicPRootFinite $p$',
            r'  (Haagerup, arXiv:0803.2629, Thm. 3.5)',
            r'• Rational $w$ with $B_w \notin \mathrm{aff}(U)$ for all $1 \leq |U| \leq D$',
        ],
        fc='#FEFCE8', ec=gold, title_color='#78350F',
    )

    # Column 3: Main Theorems
    draw_box(
        ax, 11.64, 4.02, 5.05, 2.15,
        '4a. Unconditional p = 3 Results',
        [
            r'• Thm. 2 (C04): $N(\Phi_{B_w}) = 6 - \max(\mu_1,\mu_2)$',
            r'  for every $w > 0$ ($\sum w = 1$), $r = 3$, $s = 5$',
            r'• Cor. 3 (C05): $w^* = (1,2,2,1,2,2)/10$',
            r'  attains $N = 5$ (rational-weight $6\times 6$ witness)',
        ],
        fc='#F0FDF4', ec='#15803D', title_color='#14532D',
    )
    draw_box(
        ax, 11.64, 1.38, 5.05, 2.15,
        '4b. Odd-Prime Lower Bound',
        [
            r'• Thm. 1 (C06): $\exists\ w \in \mathbb{Q}_{>0}^{p(p-1)}$ ($\sum w = 1$)',
            r'  with $r = p$, $s = 2p - 1$, $N = p^2 - 2p + 2$',
            r'• Upper bound via Carathéodory in dim $D+1$',
            r'• With He (2026): $N_{\max}(p) \in [p^2-2p+2, p^2-p]$',
        ],
        fc='#EFF6FF', ec=navy,
    )

    # Clean non-crossing arrows entirely within inter-column white space
    arrow_kw = dict(arrowstyle='-|>', color=slate, lw=1.35)
    ax.annotate('', xy=(2.72, 3.63), xytext=(2.72, 3.94), arrowprops=arrow_kw)
    ax.annotate('', xy=(5.82, 4.78), xytext=(5.35, 2.88), arrowprops=arrow_kw)
    ax.annotate('', xy=(5.82, 2.45), xytext=(5.35, 2.45), arrowprops=arrow_kw)
    ax.annotate('', xy=(11.54, 5.08), xytext=(11.07, 5.08), arrowprops=arrow_kw)
    ax.annotate('', xy=(11.54, 2.45), xytext=(11.07, 2.45), arrowprops=arrow_kw)

    # Plain full-width footer note (borderless, no pill button)
    ax.plot([0.20, 16.69], [0.98, 0.98], color='#CBD5E1', lw=0.9)
    ax.text(
        0.20, 0.68,
        'Verification scope: 82 Lean 4 declarations checked (0 sorry outside Challenge.lean, 0 native_decide, standard axioms only); 33 Sanity checks.',
        fontsize=7.3, fontweight='bold', color=navy, va='center', ha='left',
    )
    ax.text(
        0.20, 0.30,
        r'Not settled here: the exact value in $[p^2 - 2p + 2,\, p^2 - p]$ and the composite case (padding gives $\Omega(r^2)$). Still to do: a Lean proof of Haagerup’s finiteness theorem for $p \geq 5$.',
        fontsize=7.35, color='#475569', va='center', ha='left',
    )

    fig.savefig(out_png, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)
    print(f'WROTE {out_png.name}')


if __name__ == '__main__':
    main()
