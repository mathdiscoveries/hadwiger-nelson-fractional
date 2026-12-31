#!/usr/bin/env python3
"""Generate all four print-ready (300 DPI) figures for the Hadwiger-Nelson
fractional chromatic number paper."""

import argparse
import hashlib
import math
import pathlib
import sys
import time

import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np


HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_OUTDIR = HERE

# compute.py, one folder up, holds the exact arithmetic of Q(sqrt(3), sqrt(11)).
sys.path.insert(0, str(HERE.parent))
import compute as exact  # noqa: E402

# Dual weights from FractionalCertificates.lean (G26) and CompactExtensions.lean (G23).
G26_WEIGHTS = (
    1, 3, 2, 3, 5, 2, 2, 2, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
)
G23_WEIGHTS = (1,) * 18 + (3,) + (1,) * 4

# The 26 vertices of G_26 among the 47 points of the capped trapezoid.
G26_INDICES = (
    0, 1, 2, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 36,
)

# G_23 in twelfths of (1, sqrt(3), sqrt(11), sqrt(33)), as in compute.py.
G23_Z12 = (
    ((40, 0, 0, 0), (0, 6, 2, 0)),
    ((26, 0, 0, 0), (0, 12, -2, 0)),
    ((19, 0, 0, -1), (0, 5, -1, 0)),
    ((19, 0, 0, 1), (0, 7, -1, 0)),
    ((24, 0, 0, 0), (0, 0, 0, 0)),
    ((24, 0, 0, 0), (0, 12, 0, 0)),
    ((23, 0, 0, -1), (0, 11, 1, 0)),
    ((25, 0, 0, -1), (0, 11, -1, 0)),
    ((25, 0, 0, 1), (0, 1, -1, 0)),
    ((29, 0, 0, -1), (0, 5, 1, 0)),
    ((29, 0, 0, 1), (0, 7, 1, 0)),
    ((36, 0, 0, 0), (0, 0, 0, 0)),
    ((36, 0, 0, 0), (0, 12, 0, 0)),
    ((18, 0, 0, 0), (0, 6, 0, 0)),
    ((31, 0, 0, -1), (0, 5, -1, 0)),
    ((31, 0, 0, 1), (0, 7, -1, 0)),
    ((35, 0, 0, -1), (0, 11, 1, 0)),
    ((35, 0, 0, 1), (0, 1, 1, 0)),
    ((30, 0, 0, 0), (0, 6, 0, 0)),
    ((20, 0, 0, 0), (0, 6, -2, 0)),
    ((42, 0, 0, 0), (0, 6, 0, 0)),
    ((28, 0, 0, 0), (0, 6, 2, 0)),
    ((32, 0, 0, 0), (0, 6, -2, 0)),
)

# Editorial color palette harmonized with hughes-article.cls
NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#C88E12'
GOLD_BRIGHT = '#D49B1A'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'
SLATE_BLUE = '#5B8FB9'


def sha256_file(path):
    """Return hex SHA-256 digest of a file."""
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def configure_style():
    """Set crisp, publication-grade matplotlib defaults."""
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.9,
        'axes.labelcolor': INK,
        'xtick.color': INK,
        'ytick.color': INK,
        'text.color': INK,
        'grid.color': '#D7E0E8',
        'grid.linewidth': 0.7,
        'grid.linestyle': '--',
        'savefig.facecolor': 'white',
        'figure.facecolor': 'white',
    })


def k4_to_float(elem):
    """Convert 4-tuple (a, b, c, d) in Q(sqrt(3), sqrt(11)) to float."""
    s3 = math.sqrt(3.0)
    s11 = math.sqrt(11.0)
    a, b, c, d = elem
    return float(a) + float(b) * s3 + float(c) * s11 + float(d) * s3 * s11


def points_to_float(pts):
    """Convert exact points to an array of floating-point coordinates."""
    return np.array([(k4_to_float(x), k4_to_float(y)) for x, y in pts])


def lattice_points(coords):
    """Return the exact points a + b * omega_1 of the triangular lattice."""
    return [
        exact._pt_add(
            exact._pt_scale(exact._qone(a), (exact._Q_ONE, exact._Q_ZERO)),
            exact._pt_scale(exact._qone(b), exact._OMEGA1),
        )
        for a, b in coords
    ]


def spin(pt, hinge):
    """Turn a point about a hinge by the Moser-spindle angle."""
    return exact._pt_add(
        hinge, exact._pt_cmul(exact._pt_sub(pt, hinge), exact._OMEGA3))


def build_g26_points():
    """Return the 26 exact points of G_26."""
    coords = (
        [(a, 0) for a in range(5)]
        + [(a, 1) for a in range(4)]
        + [(a, 2) for a in range(3)]
    )
    pts = lattice_points(coords)
    index = {c: i for i, c in enumerate(coords)}
    for a, b in coords:
        for corners in (
            ((1, 0), (0, 1), (1, 1)),
            ((0, -1), (1, -1), (1, -2)),
            ((1, 0), (1, -1), (2, -1)),
        ):
            diamond = [(a + da, b + db) for da, db in corners]
            if not all(c in index for c in diamond):
                continue
            for c in diamond:
                capped = spin(pts[index[c]], pts[index[a, b]])
                if capped not in pts:
                    pts.append(capped)
    return [pts[i] for i in G26_INDICES]


def build_fu57_layers():
    """Return the points of inward G_FU,57 and its three nested edge sets."""
    core = lattice_points([
        (0, 2), (1, 2), (0, 1), (1, 1), (2, 1),
        (0, 0), (1, 0), (2, 0), (3, 0), (1, -1), (2, -1), (3, -1),
    ])
    center = exact._pt_scale(
        exact._qone(exact.Fraction(1, 3)),
        exact._pt_add(
            exact._pt_scale(exact._qone(4), (exact._Q_ONE, exact._Q_ZERO)),
            exact._OMEGA1),
    )
    diamonds = [
        (9, 2, 5, 6), (10, 3, 6, 7), (11, 4, 7, 8),
        (6, 0, 2, 3), (7, 1, 3, 4),
    ]
    pts = list(core)
    turned = list(core)
    turn_of = {}
    comb = set(exact._build_udg(core)[0])
    for turn in range(3):
        at = [core.index(p) for p in turned]
        for hinge, tip, left, right in diamonds:
            hinge, tip = at[hinge], at[tip]
            e, f, g = range(len(pts), len(pts) + 3)
            for i in (at[left], at[right], tip):
                turn_of[len(pts)] = turn
                pts.append(spin(core[i], core[hinge]))
            comb.update(
                [(hinge, e), (hinge, f), (e, f), (e, g), (f, g), (tip, g)])
        turned = [
            exact._pt_add(center, exact._pt_cmul(
                exact._pt_sub(p, center), exact._OMEGA1_SQ))
            for p in turned
        ]
    full = exact._build_udg(pts)[0]
    par = comb | {
        (u, v) for u, v in full
        if u in turn_of and turn_of[u] == turn_of.get(v)
    }
    # The returned sets do not preserve sorted edge order. The drawing loops
    # and zorder place the comb, parallel and cross edges in the paper's layer order.
    return pts, set(sorted(comb)), set(sorted(par)), set(full)


def load_exact_embeddings():
    """Build the exact Q(sqrt(3), sqrt(11))^2 embeddings of G26, G23, FU57."""
    g26 = build_g26_points()
    g23 = exact._pts_from_z12(G23_Z12)
    edges26 = exact._build_udg(g26)[0]
    edges23 = exact._build_udg(g23)[0]
    pts57, comb57, par57, full57 = build_fu57_layers()
    assert len(g26) == 26 and len(edges26) == 68
    assert len(g23) == 23 and len(edges23) == 60 and sum(G23_WEIGHTS) == 25
    assert len(pts57) == 57 and len(comb57) == 114
    assert len(par57) == 177 and len(full57) == 198
    return {
        'g26': (points_to_float(g26), edges26, G26_WEIGHTS),
        'g23': (points_to_float(g23), edges23, G23_WEIGHTS),
        'fu57': (points_to_float(pts57), comb57, par57, full57),
    }


HERO_PAD_PX = 14


def _trim_vertical_margin(path, pad_px):
    """Crop pure-white top/bottom margin, keeping `pad_px` rows of padding.

    Only rows are removed (width and horizontal scale are untouched), and
    no non-white pixel is ever dropped, so labels and ticks stay intact.
    Returns the new pixel height.
    """
    from PIL import Image, ImageChops
    im = Image.open(path)
    rgb = im.convert('RGB')
    bbox = ImageChops.difference(rgb, Image.new('RGB', im.size,
                                                (255, 255, 255))).getbbox()
    top = max(0, bbox[1] - pad_px)
    bottom = min(im.size[1], bbox[3] + pad_px)
    im.crop((0, top, im.size[0], bottom)).save(path, dpi=im.info.get('dpi'))
    return bottom - top


def make_hero_graphic(outpath, dpi=300):
    """Unnumbered graphical abstract on a 6.19 by 1.66 inch canvas before cropping.

    Width, scale and font sizes in the receipt are nominal layout estimates.
    The document sets the rendered width independently.
    """


    fig_w, fig_h = 6.19, 1.66
    print_width_in = 6.193
    scale = print_width_in / fig_w
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=dpi)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.14, 1.04, 1.12],
        left=0.112, right=0.985, top=0.835, bottom=0.265, wspace=0.41,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])

    font_sizes_used = []

    def fpt(sz):
        font_sizes_used.append(float(sz))
        return sz

    # Panel A uses Lean graph values and the order-nine upper bound. The paper pads by isolated points for equality.
    rows_a = [
        (r'$G_{69}$', 202 / 55, '202/55', RED, 'D'),
        (r'$G_{\mathrm{FU},57}$', 311 / 86, '311/86', NAVY, 's'),
        (r'$G_{23}$', 25 / 7, '25/7', TEAL, 'D'),
        (r'$G_{26}$', 39 / 11, '39/11', NAVY, 's'),
        (r'$M_7,\Phi(9)$', 3.5, '7/2', GREEN, 'o'),
        (r'$K_3$', 3.0, '3', MUTED, 'o'),
    ]
    y_a = np.arange(len(rows_a))
    ax_a.axvline(3.5, color=GREEN, linestyle=':', linewidth=1.0, zorder=1)
    for idx, (_, val, lbl, col, mk) in enumerate(rows_a):
        if val > 3.5:
            ax_a.plot([3.5, val], [idx, idx], color=col, linewidth=1.35, alpha=0.65, zorder=2)
        ax_a.scatter([val], [idx], color=col, marker=mk, s=28,
                     edgecolors='white', linewidths=0.5, zorder=4)
        ax_a.text(val + 0.036, idx, lbl, va='center', ha='left',
                  fontsize=fpt(8.0), fontweight='bold' if idx in (0, 1, 2, 4, 5) else 'normal',
                  color=DARK_NAVY if col == NAVY else (
                      GREEN if col == GREEN else (
                          MUTED if col == MUTED else (RED if col == RED else TEAL))))
    ax_a.set_yticks(y_a)
    ax_a.set_yticklabels([r[0] for r in rows_a], fontsize=fpt(8.0))
    ax_a.set_ylim(5.55, -0.55)
    ax_a.set_xlim(2.92, 4.06)
    ax_a.set_xticks([3.0, 3.5, 4.0])
    ax_a.set_xlabel(r'Exact $\chi_f(G)$', fontsize=fpt(8.0), fontweight='bold', labelpad=2)
    ax_a.set_title('(A) Planar UDG Ladder', fontsize=fpt(8.6),
                   fontweight='bold', color=DARK_NAVY, pad=5)
    ax_a.grid(axis='x', zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)
    ax_a.tick_params(axis='x', labelsize=fpt(8.0), pad=1.5)
    ax_a.tick_params(axis='y', pad=1.5)

    # --- Panel B: FU57 3-Layer & Inward vs Outward Hinge Dichotomy ---
    xs_b = [0, 1, 2]
    ax_b.plot([0, 1], [3.5, 32 / 9], color=NAVY, linewidth=1.6, zorder=3)
    ax_b.plot([1, 2], [32 / 9, 311 / 86], color=RED, linewidth=1.8, zorder=4)
    ax_b.plot([1, 2], [32 / 9, 32 / 9], color=GOLD, linestyle='--', linewidth=1.5, zorder=3)

    ax_b.scatter([0, 1], [3.5, 32 / 9], color=NAVY, s=30, zorder=5, edgecolors='white', lw=0.5)
    ax_b.scatter([2], [311 / 86], color=RED, marker='s', s=36, zorder=6, edgecolors='white', lw=0.5)
    ax_b.scatter([2], [32 / 9], color=GOLD, marker='o', s=32, zorder=5, edgecolors='white', lw=0.5)

    ax_b.text(0.06, 3.492, '7/2', fontsize=fpt(8.0), fontweight='bold',
              color=DARK_NAVY, va='top', ha='left')
    ax_b.text(0.95, 32 / 9 + 0.012, '32/9', fontsize=fpt(8.0), fontweight='bold',
              color=DARK_NAVY, va='bottom', ha='right')
    ax_b.text(1.94, 311 / 86 + 0.008, 'In: 311/86', fontsize=fpt(8.0), fontweight='bold',
              color=RED, va='bottom', ha='right')
    ax_b.text(1.94, 32 / 9 - 0.014, 'Out: 32/9', fontsize=fpt(8.0), fontweight='bold',
              color='#8C5B00', va='top', ha='right')
    ax_b.annotate('', xy=(2.0, 311 / 86 - 0.006), xytext=(2.0, 32 / 9 + 0.006),
                  arrowprops=dict(arrowstyle='<->', color=RED, lw=1.0))
    ax_b.text(2.06, (311 / 86 + 32 / 9) / 2, r'+$\frac{47}{774}$', fontsize=fpt(8.0),
              color=RED, fontweight='bold', va='center', ha='left')

    ax_b.set_xticks(xs_b)
    ax_b.set_xticklabels(['114e', '177e', '198e'], fontsize=fpt(8.0))
    ax_b.set_xlim(-0.22, 2.74)
    ax_b.set_ylim(3.465, 3.655)
    ax_b.set_yticks([3.50, 3.55, 3.60, 3.65])
    ax_b.set_yticklabels(['3.50', '3.55', '3.60', '3.65'], fontsize=fpt(8.0))
    ax_b.set_xlabel(r'$G_{\mathrm{FU},57}$ Edge Layer', fontsize=fpt(8.0),
                    fontweight='bold', labelpad=2)
    ax_b.set_title('(B) Hinge Chirality Split', fontsize=fpt(8.6),
                   fontweight='bold', color=DARK_NAVY, pad=5)
    ax_b.grid(axis='y', zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)
    ax_b.tick_params(pad=1.5)

    # --- Panel C: p-Adic & Torus Phase Transitions ---
    ax_c.axvline(3.5, color=GREEN, linestyle=':', linewidth=1.0, zorder=1)
    ax_c.axvline(4.0, color=MUTED, linestyle='--', linewidth=0.9, zorder=1)
    rows_c = [
        (r'$\mathrm{UD}(\mathbb{F}_7^2)$', 3.5, '7/2', GREEN, 'o'),
        (r'$\mathrm{UD}(\mathbb{F}_{19}^2)$', 361 / 99, r'$\geq$361/99', NAVY, '>'),
        (r'$\mathrm{UD}(\mathbb{F}_{11}^2)$', 121 / 34, r'$\geq$121/34', NAVY, '>'),
        (r'$\mathcal{S}(T/3T)$', 3.75, '15/4 (full)', RED, 's'),
    ]
    y_c = np.arange(len(rows_c))
    ax_c.scatter([3.5], [3], color=GREEN, marker='o', s=24,
                 edgecolors='white', linewidths=0.5, zorder=4)
    ax_c.annotate('', xy=(3.72, 3), xytext=(3.53, 3),
                  arrowprops=dict(arrowstyle='->', color=RED, lw=1.1))
    for idx, (_, val, lbl, col, mk) in enumerate(rows_c):
        ax_c.scatter([val], [idx], color=col, marker=mk, s=30,
                     edgecolors='white', linewidths=0.5, zorder=5)
        ax_c.text(val + 0.055, idx, lbl, va='center', ha='left',
                  fontsize=fpt(8.0), fontweight='bold',
                  color=DARK_NAVY if col == NAVY else col)
    ax_c.scatter([121 / 28], [2], color=GOLD, marker='D', s=28,
                 edgecolors='white', linewidths=0.5, zorder=6)
    ax_c.text(121 / 28 - 0.05, 2.27, '121/28', va='top', ha='right',
              fontsize=fpt(7.8), fontweight='bold', color='#8C5B00')
    ax_c.set_yticks(y_c)
    ax_c.set_yticklabels([r[0] for r in rows_c], fontsize=fpt(8.0))
    ax_c.set_ylim(3.45, -0.45)
    ax_c.set_xlim(3.38, 4.46)
    ax_c.set_xticks([3.5, 4.0, 4.4])
    ax_c.set_xlabel(r'Exact / Certified $\chi_f$', fontsize=fpt(8.0),
                    fontweight='bold', labelpad=2)
    ax_c.set_title('(C) Residue & Torus', fontsize=fpt(8.6),
                   fontweight='bold', color=DARK_NAVY, pad=5)
    ax_c.grid(axis='x', zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)
    ax_c.tick_params(axis='x', labelsize=fpt(8.0), pad=1.5)
    ax_c.tick_params(axis='y', pad=1.5)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    px_h = _trim_vertical_margin(outpath, pad_px=HERO_PAD_PX)
    fig_h = px_h / dpi
    min_mpl = min(font_sizes_used)
    max_mpl = max(font_sizes_used)
    return {
        'figsize_in': (fig_w, round(fig_h, 4)),
        'aspect': round(fig_w / fig_h, 2),
        'pixels': (int(round(fig_w * dpi)), px_h),
        'print_width_in': print_width_in,
        'print_scale': round(scale, 4),
        'min_print_font_pt': round(min_mpl * scale, 2),
        'max_print_font_pt': round(max_mpl * scale, 2),
    }


def make_discovery_architecture(outpath, dpi=300):
    """Figure 1. Discovery, algebraic certification and Lean 4 architecture."""
    fig, ax = plt.subplots(figsize=(12.6, 5.55), dpi=dpi)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.985, bottom=0.015)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 5.55)
    ax.axis('off')

    ax.text(
        6.3, 5.30,
        'Discovery, Exact Algebraic Certification, and Pure-Kernel Lean 4 Architecture',
        ha='center', va='center', fontsize=14.4, fontweight='bold', color=DARK_NAVY,
    )

    def draw_box(x0, y0, w, h, title, body_lines, edge=NAVY, fill=TINT, title_bg=NAVY):
        rect = mpatches.FancyBboxPatch(
            (x0, y0), w, h, boxstyle='round,pad=0.03,rounding_size=0.09',
            linewidth=1.3, edgecolor=edge, facecolor=fill, zorder=2,
        )
        ax.add_patch(rect)
        hdr = mpatches.FancyBboxPatch(
            (x0, y0 + h - 0.42), w, 0.42, boxstyle='round,pad=0.03,rounding_size=0.09',
            linewidth=0, facecolor=title_bg, zorder=3,
        )
        ax.add_patch(hdr)
        ax.text(x0 + w / 2, y0 + h - 0.21, title, ha='center', va='center',
                fontsize=10.5, fontweight='bold', color='white', zorder=4)
        y_curr = y0 + h - 0.56
        for line, fw, col in body_lines:
            ax.text(x0 + 0.13, y_curr, line, ha='left', va='top',
                    fontsize=8.55, fontweight=fw, color=col, zorder=4)
            y_curr -= 0.268

    # Column 1: What Was Established
    draw_box(
        0.15, 1.24, 3.88, 3.80,
        '1. What Was Established (Pillars 1–4)',
        [
            ('Pillar 1: Subfields & Prime Residue Planes', 'bold', DARK_NAVY),
            ('  K = Q(√3,√11) tower; G_27 ord. χ_f=3 vs χ_gf=4', 'normal', INK),
            ('  Unit C_5 ⊂ Q(√11)^2 ([5/2,7/2]); UD_p (p≤31)', 'normal', INK),
            ('  Unique min. split p=7 (7/2); mod-49=7/2; p≥43*', 'normal', '#8C5B00'),
            ('Pillar 2: Small-Order & Two-Circle Barriers', 'bold', DARK_NAVY),
            ('  Φ(1..9) exact (n*∈[10,23]), G_8*, G_9* non-UDG', 'normal', INK),
            ('  Two-Circle |C_i|≥3; n≤11 dual<4 (+Pritikin/LP* <4)', 'normal', INK),
            ('Pillar 3: Compact Planar Witness Ladder', 'bold', DARK_NAVY),
            ('  α(G_10)=4; G_26=39/11; G_23=25/7; G_69=202/55', 'normal', INK),
            ('  FU57 layers: 7/2 -> 32/9 -> 311/86 (outward 32/9)', 'normal', INK),
            ('Pillar 4: Spindle Collapse vs Torus Jumps', 'bold', DARK_NAVY),
            ('  M^(m)=S^(k)(T)=7/2; S_3=15/4 (full), 6|m=7/2, odd 3|m', 'normal', INK),
        ],
        edge=NAVY, fill=TINT, title_bg=NAVY,
    )

    # Column 2: How It Was Found & Certified
    draw_box(
        4.36, 1.24, 3.88, 3.80,
        '2. How It Was Found & Certified',
        [
            ('Exact Zero-Float Number-Field Engine', 'bold', DARK_NAVY),
            ('  Q(√3,√11) & Fraction arithmetic (0 float/complex)', 'normal', INK),
            ('  p-Adic Hensel lifts in Z_2, Z_7 & O_π/(π) ≅ F_4', 'normal', INK),
            ('Spectral & Combinatorial Search', 'bold', DARK_NAVY),
            ('  SO_2(F_p) kernels (p≤31), 148-leaf U_11, mod-49 row', 'normal', INK),
            ('  Weil Kloosterman bound (p≥43, p≡3 mod 4)*', 'normal', '#8C5B00'),
            ('  Sharded {K_4,K_{2,3},W_5}-free census (1,323 reps)', 'normal', GREEN),
            ('  (7:2)-CSP shrinking & C_3-reduced rational LP', 'normal', INK),
            ('Independent Adversarial Cross-Checks', 'bold', DARK_NAVY),
            ('  Hermetic Python replay & (m^2+3)-set G_m-mix', 'normal', INK),
            ('  1,155/1,155 Lean decls (71 comp. + 185 Sanity + 899)', 'normal', GREEN),
            ('  Cross-family fidelity & blind referee audit', 'normal', GREEN),
        ],
        edge=TEAL, fill='#EEF6F6', title_bg=TEAL,
    )

    # Column 3: Proof Tiers & Verification Coverage (75 Claims)
    draw_box(
        8.57, 1.24, 3.88, 3.80,
        '3. Proof Tiers & Coverage (75 Claims)',
        [
            ('Pure-Kernel Lean 4 — 71/71 Compared + 2 Lib.', 'bold', GREEN),
            ('  HadwigerNelson: v4.35.0, 31 files, 26,547 lines', 'normal', INK),
            ('  1,155/1,155 verified decls (71 comp. + 1,084 lib)', 'normal', INK),
            ('  0 sorry (sol.), 0 native_decide, 3 std axioms only', 'normal', INK),
            ('Main Results Split: 51/53 Lean + 2 Outside (E2–E3)', 'bold', NAVY),
            ('  Overall paper ledger: 73/75 claims proved in Lean 4', 'normal', INK),
            ('External-Literature Items Only (E2–E3*)', 'bold', '#8C5B00'),
            ('  E2*: Pritikin (v_5≥13) + finite LP strong duality', 'normal', INK),
            ('  E3*: Weil Kloosterman tail p≥43 (p≡3 mod 4)', 'normal', INK),
            ('  Zero compute barriers: Φ(1..9), U_11, mod-49, tori', 'normal', GREEN),
            ('Explicitly Open Targets (Reported Plainly)', 'bold', RED),
            ('  χ_f(Q(√11)^2)∈[5/2,7/2], n*∈[10,23], Φ(10), α(UD_19)', 'normal', INK),
        ],
        edge=GREEN, fill=GREEN_BG, title_bg=GREEN,
    )

    # Connecting arrows between columns
    for x_arr in (4.06, 8.27):
        ax.annotate(
            '', xy=(x_arr + 0.27, 3.14), xytext=(x_arr, 3.14),
            arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=2.2, mutation_scale=15),
            zorder=5,
        )

    # Bottom Ribbon: Two-Line Verified Exact Rational Ordering & Separate Bounds
    ribbon = mpatches.FancyBboxPatch(
        (0.15, 0.14), 12.30, 0.90, boxstyle='round,pad=0.03,rounding_size=0.08',
        linewidth=1.1, edgecolor=GOLD, facecolor=AMBER_BG, zorder=2,
    )
    ax.add_patch(ribbon)
    ax.text(
        6.3, 0.85,
        'Verified Exact Values & Separate Pure-Kernel Lean Bounds (* = Outside-Lean; [27] = External Ref.)',
        ha='center', va='center', fontsize=9.3, fontweight='bold', color=DARK_NAVY, zorder=4,
    )
    ax.text(
        6.3, 0.56,
        'Exact: 5/2 (C_5) < 3 (K_3) < 10/3 (G_10) < 7/2 (M_7, Φ(9), UD_7, Q_d, S(T)) '
        '< 39/11 (G_26) < 32/9 (FU57^out) < 25/7 (G_23, S_5)',
        ha='center', va='center', fontsize=8.5, fontweight='bold', color=INK, zorder=4,
    )
    ax.text(
        6.3, 0.29,
        '< 311/86 (FU57) < 202/55 (G_69) < 15/4 (S_3, fully capped) < 4 (S_4; K^2 [27]) < 121/28 (UD_11)  |  '
        'Bounds: S_9≤180/49, UD_19≥361/99, UD_31≥961/240, UD_23≥529/131',
        ha='center', va='center', fontsize=7.65, fontweight='bold', color=INK, zorder=4,
    )

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (12.6, 5.55), 'pixels': (int(12.6 * dpi), int(5.55 * dpi))}


def make_padic_finite_field(outpath, dpi=300):
    """Figure 2. Prime residue planes, unit pentagon and subfields."""
    fig = plt.figure(figsize=(11.8, 4.45), dpi=dpi)
    gs = fig.add_gridspec(
        1, 2, width_ratios=[1.22, 1.05],
        left=0.068, right=0.985, top=0.90, bottom=0.14, wspace=0.22,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])

    # --- Panel A: Prime Residue Planes UD(F_p^2), p == 3 (mod 4) ---
    p_cont = np.linspace(3.0, 86.0, 400)
    weil_curve = 1.0 + (p_cont + 1.0) / (2.0 * np.sqrt(p_cont))
    ax_a.plot(p_cont, weil_curve, color=SLATE_BLUE, linewidth=1.7,
              label=r'Weil–Hoffman LB $1 + \frac{p+1}{2\sqrt{p}}$', zorder=2)
    ax_a.axhline(4.0, color=RED, linestyle='--', linewidth=1.0, zorder=1)
    ax_a.axhline(3.5, color=GREEN, linestyle=':', linewidth=1.1, zorder=1)
    ax_a.text(85.5, 4.04, r'$\chi = 4$', ha='right', va='bottom',
              fontsize=8.6, color=RED, fontweight='bold')
    ax_a.text(85.5, 3.53, r'$7/2 = 3.5$', ha='right', va='bottom',
              fontsize=8.6, color=GREEN, fontweight='bold')

    # Exact low primes: all inert primes use uniform INERT_COL matching legend!
    inert_col = '#687785'
    ax_a.scatter([3], [3.0], color=inert_col, marker='o', s=52,
                 edgecolors='white', linewidths=0.8, zorder=6)
    ax_a.annotate(r'$p=3$: $3$', xy=(3, 3.0), xytext=(7, -4), textcoords='offset points',
                  fontsize=8.3, fontweight='bold', color=DARK_NAVY)

    ax_a.scatter([7], [3.5], color=GREEN, marker='^', s=64,
                 edgecolors='white', linewidths=0.8, zorder=7)
    ax_a.annotate('p=7: 7/2\n(unique opt.)', xy=(7, 3.54), xytext=(1.2, 3.68),
                  fontsize=8.1, fontweight='bold', color=GREEN, va='bottom', ha='left',
                  arrowprops=dict(arrowstyle='->', color=GREEN, lw=0.9, shrinkA=1, shrinkB=2))

    # p=11: show Lean >= 121/34 and Lean exact 121/28 (C71)
    ax_a.scatter([11], [121 / 34], color=NAVY, marker='s', s=46,
                 edgecolors='white', linewidths=0.7, zorder=6)
    ax_a.annotate(r'$p=11$: $\geq 121/34$', xy=(11, 121 / 34), xytext=(19.5, 2.92),
                  fontsize=8.0, fontweight='bold', color=NAVY,
                  arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.8))
    ax_a.scatter([11], [121 / 28], color=GOLD, marker='D', s=54,
                 edgecolors='white', linewidths=0.8, zorder=6,
                 label=r'Ramified: $(\frac{11}{11})=0$')
    ax_a.annotate(r'$p=11$: $=121/28$', xy=(11, 121 / 28 + 0.04), xytext=(1.8, 4.78),
                  fontsize=8.2, fontweight='bold', color=DARK_NAVY,
                  arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.85))

    # Lean-certified lower bounds (0 asterisks) with uniform inert circle color
    ax_a.scatter([19], [361 / 99], color=NAVY, marker='^', s=58,
                 edgecolors='white', linewidths=0.7, zorder=6)
    ax_a.annotate(r'$p=19$: $\geq 361/99$', xy=(19, 361 / 99), xytext=(28, 3.22),
                  fontsize=8.3, fontweight='bold', color=DARK_NAVY,
                  arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.85))

    ax_a.scatter([23], [529 / 131], color=inert_col, marker='o', s=52,
                 edgecolors='white', linewidths=0.7, zorder=6)
    ax_a.annotate(r'$p=23$: $\geq 529/131$', xy=(23, 529 / 131 + 0.03), xytext=(24.5, 4.66),
                  fontsize=8.1, color=MUTED, fontweight='bold', ha='left',
                  arrowprops=dict(arrowstyle='->', color=MUTED, lw=0.8))

    ax_a.scatter([31], [961 / 240], color=inert_col, marker='o', s=52,
                 edgecolors='white', linewidths=0.7, zorder=6)
    ax_a.annotate(r'$p=31$: $\geq 961/240$', xy=(31, 961 / 240), xytext=(39.5, 3.68),
                  fontsize=8.1, color=MUTED, fontweight='bold',
                  arrowprops=dict(arrowstyle='->', color=MUTED, lw=0.8))

    # Weil-certified primes p >= 43 (E3)
    split_hi = [43, 79, 83]
    inert_hi = [47, 59, 67, 71]
    ax_a.scatter(split_hi, [1 + (p + 1) / (2 * math.sqrt(p)) for p in split_hi],
                 color=NAVY, marker='^', s=52, edgecolors='white', linewidths=0.7,
                 label=r'Split: $(\frac{11}{p})=+1$', zorder=5)
    ax_a.scatter(inert_hi, [1 + (p + 1) / (2 * math.sqrt(p)) for p in inert_hi],
                 color=inert_col, marker='o', s=42, edgecolors='white', linewidths=0.6,
                 label=r'Inert: $(\frac{11}{p})=-1$', zorder=4)
    ax_a.annotate(r'$p=43$ (split, $>4.35$*)', xy=(43, 1 + 44 / (2 * math.sqrt(43))),
                  xytext=(34.5, 5.18), fontsize=8.2, fontweight='bold', color=DARK_NAVY,
                  arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.85))
    ax_a.annotate(r'$p=47$ (inert*)', xy=(47, 1 + 48 / (2 * math.sqrt(47))),
                  xytext=(54, 4.18), fontsize=8.1, color=MUTED,
                  arrowprops=dict(arrowstyle='->', color=MUTED, lw=0.8))

    ax_a.set_xlim(0, 88)
    ax_a.set_ylim(2.75, 5.95)
    ax_a.set_xlabel(r'Prime $p \equiv 3\;(\mathrm{mod}\;4)$', fontsize=9.8, fontweight='bold')
    ax_a.set_ylabel(r'Exact / Certified Lower Bound on $\chi_f(\mathrm{UD}(\mathbb{F}_p^2))$',
                    fontsize=9.4, fontweight='bold')
    ax_a.set_title(r'(A) Classification of $\mathrm{UD}(\mathbb{F}_p^2)$ ($p \equiv 3\;(\mathrm{mod}\;4)$)',
                   fontsize=10.5, fontweight='bold', color=DARK_NAVY, pad=7)
    ax_a.legend(loc='upper left', fontsize=7.9, frameon=True, facecolor='white', edgecolor=RULE)
    ax_a.grid(True, zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)

    # --- Panel B: Unit C_5 in Q(sqrt(11))^2 + Galois Subfield Tower ---
    s11 = math.sqrt(11.0)
    c5 = np.array([
        (0.0, 0.0),
        (0.0, 1.0),
        (0.0, 2.0),
        (0.6, 1.2),
        ((3.0 + 2.0 * s11) / 10.0, (6.0 - s11) / 10.0),
    ])
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    for u, v in c5_edges:
        ax_b.plot([c5[u, 0], c5[v, 0]], [c5[u, 1], c5[v, 1]],
                  color=NAVY, linewidth=2.2, zorder=3)
    ax_b.scatter(c5[:, 0], c5[:, 1], color=GOLD_BRIGHT, s=75,
                 edgecolors=DARK_NAVY, linewidths=1.3, zorder=5)

    c5_labels = [
        (0, r'$p_0=(0,0)$', (-0.08, -0.20), 'left'),
        (1, r'$p_1=(0,1)$', (-0.09, 0.02), 'right'),
        (2, r'$p_2=(0,2)$', (-0.08, 0.16), 'left'),
        (3, r'$p_3=(\frac{3}{5},\frac{6}{5})$', (0.09, 0.06), 'left'),
        (4, r'$p_4=(\frac{3+2\sqrt{11}}{10},\frac{6-\sqrt{11}}{10})$', (0.06, -0.21), 'left'),
    ]
    for idx, txt, (dx, dy), ha in c5_labels:
        ax_b.text(c5[idx, 0] + dx, c5[idx, 1] + dy, txt, fontsize=8.1,
                  ha=ha, va='center', fontweight='bold', color=DARK_NAVY)

    # Unobstructed green verification badge placed cleanly beside C_5
    ax_b.text(
        1.82, 0.62,
        'Chordless unit $C_5 \\subset \\mathbb{Q}(\\sqrt{11})^2$\n'
        'All 5 edges exact dist = 1 (odd girth 5)\n'
        '$\\Rightarrow\\; \\chi_f(\\mathbb{Q}(\\sqrt{11})^2) \\geq 5/2$',
        ha='left', va='center', fontsize=7.7, color=GREEN, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.30', facecolor=GREEN_BG, edgecolor=GREEN, lw=0.95),
    )

    # Subfield ceiling callout box cleanly above badge
    tower_txt = (
        'Galois Tower of K = Q(√3, √11)\n'
        '─────────────────────────────\n'
        'K^2:    χ ≤ 4, χ_f ∈ [202/55,4] (=4 [27])\n'
        'Q(√11): χ ≤ 4 (=4 [27]), χ_f ∈ [5/2, 7/2]\n'
        'Q(√3):  χ = χ_f = 3  (p_3)\n'
        'Q(√33): χ = χ_f = 2  (Z_2)\n'
        'Q:      χ = χ_f = 2  (Z_2)'
    )
    ax_b.text(
        1.82, 1.66, tower_txt, ha='left', va='center', fontsize=7.15,
        family='monospace', color=INK,
        bbox=dict(boxstyle='round,pad=0.30', facecolor=TINT, edgecolor=NAVY, lw=1.0),
    )

    ax_b.set_aspect('equal', adjustable='box')
    ax_b.set_xlim(-0.88, 5.60)
    ax_b.set_ylim(-0.42, 2.38)
    ax_b.set_xlabel(r'$x \in \mathbb{Q}(\sqrt{11})$', fontsize=9.8, fontweight='bold')
    ax_b.set_ylabel(r'$y \in \mathbb{Q}(\sqrt{11})$', fontsize=9.8, fontweight='bold')
    ax_b.set_title(r'(B) Induced Unit $C_5 \subset \mathbb{Q}(\sqrt{11})^2$ & Subfield Ceilings',
                   fontsize=10.5, fontweight='bold', color=DARK_NAVY, pad=7)
    ax_b.grid(True, zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (11.8, 4.45), 'pixels': (int(11.8 * dpi), int(4.45 * dpi))}


def make_planar_ladder_figure(outpath, emb, dpi=300):
    """Figure 3. Exact unit-distance embeddings of G26, G23 and FU57."""
    fig = plt.figure(figsize=(12.2, 4.55), dpi=dpi)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.0, 1.0, 1.15],
        left=0.058, right=0.988, top=0.88, bottom=0.11, wspace=0.16,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])

    # --- Panel A: G26 (26v, 68e, chi_f = 39/11, Lean exact) ---
    pts26, edges26, w26 = emb['g26']
    for u, v in edges26:
        ax_a.plot([pts26[u, 0], pts26[v, 0]], [pts26[u, 1], pts26[v, 1]],
                  color=SLATE_BLUE, linewidth=0.95, alpha=0.80, zorder=2)
    w_colors = {1: NAVY, 2: TEAL, 3: GOLD_BRIGHT, 5: RED}
    w_sizes = {1: 28, 2: 44, 3: 60, 5: 84}
    for wt in (1, 2, 3, 5):
        idxs = [i for i, wv in enumerate(w26) if wv == wt]
        if idxs:
            ax_a.scatter(pts26[idxs, 0], pts26[idxs, 1], color=w_colors[wt],
                         s=w_sizes[wt], edgecolors='white', linewidths=0.7,
                         label=f'w={wt}', zorder=4)
    ax_a.set_aspect('equal', adjustable='box')
    ax_a.set_xlim(-0.35, 3.35)
    ax_a.set_ylim(-0.62, 2.70)
    ax_a.set_title(r'(A) $G_{26}$ ($26$v, $68$e, $\chi_f = 39/11$, Lean)',
                   fontsize=9.8, fontweight='bold', color=DARK_NAVY, pad=7)
    ax_a.legend(loc='lower right', fontsize=7.6, frameon=True, facecolor='white',
                edgecolor=RULE, ncol=2, columnspacing=0.6, handletextpad=0.25)
    ax_a.set_xlabel(r'$x$', fontsize=9.0, fontweight='bold')
    ax_a.set_ylabel(r'$y$', fontsize=9.0, fontweight='bold')
    ax_a.grid(True, alpha=0.45, zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)

    # Panel B shows G23 (23v, 60e, chi_f = 25/7 in g23_induced_and_chi_f_exact).
    pts23, edges23, w23 = emb['g23']
    for u, v in edges23:
        ax_b.plot([pts23[u, 0], pts23[v, 0]], [pts23[u, 1], pts23[v, 1]],
                  color=SLATE_BLUE, linewidth=0.95, alpha=0.82, zorder=2)
    idx1 = [i for i, wv in enumerate(w23) if wv == 1]
    idx3 = [i for i, wv in enumerate(w23) if wv == 3]
    ax_b.scatter(pts23[idx1, 0], pts23[idx1, 1], color=NAVY, s=32,
                 edgecolors='white', linewidths=0.7, label='w=1 (22v)', zorder=4)
    ax_b.scatter(pts23[idx3, 0], pts23[idx3, 1], color=RED, marker='D', s=76,
                 edgecolors='white', linewidths=0.9, label='w=3 (1v)', zorder=5)
    ax_b.set_aspect('equal', adjustable='box')
    ax_b.set_xlim(0.85, 3.78)
    ax_b.set_ylim(-0.62, 2.15)
    ax_b.set_title(r'(B) $G_{23}$ ($23$v, $60$e, $\chi_f = 25/7$, Lean)',
                   fontsize=9.8, fontweight='bold', color=DARK_NAVY, pad=7)
    ax_b.legend(loc='lower right', fontsize=7.8, frameon=True, facecolor='white',
                edgecolor=RULE, handletextpad=0.3)
    ax_b.set_xlabel(r'$x$', fontsize=9.0, fontweight='bold')
    ax_b.grid(True, alpha=0.45, zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)

    # --- Panel C: Inward G_FU,57 (57v, 198e, 3 layers: 114 / +63 / +21) ---
    pts57, comb57, par57, full57 = emb['fu57']
    par_only = par57 - comb57
    cross_only = full57 - par57
    assert len(comb57) == 114 and len(par_only) == 63 and len(cross_only) == 21

    for u, v in comb57:
        ax_c.plot([pts57[u, 0], pts57[v, 0]], [pts57[u, 1], pts57[v, 1]],
                  color='#B5C3D0', linewidth=0.75, alpha=0.85, zorder=1)
    for u, v in par_only:
        ax_c.plot([pts57[u, 0], pts57[v, 0]], [pts57[u, 1], pts57[v, 1]],
                  color=NAVY, linewidth=1.05, alpha=0.85, zorder=2)
    for u, v in cross_only:
        ax_c.plot([pts57[u, 0], pts57[v, 0]], [pts57[u, 1], pts57[v, 1]],
                  color=RED, linewidth=1.65, alpha=0.95, zorder=3)

    ax_c.plot([], [], color='#9FB1C2', lw=1.4, label='L1 comb: 114e (7/2)')
    ax_c.plot([], [], color=NAVY, lw=1.6, label='L2 par: +63e (32/9)')
    ax_c.plot([], [], color=RED, lw=1.9, label='L3 cross: +21e (311/86)')

    ax_c.scatter(pts57[12:, 0], pts57[12:, 1], color=NAVY, s=22,
                 edgecolors='white', linewidths=0.5, zorder=4)
    ax_c.scatter(pts57[:12, 0], pts57[:12, 1], color=GOLD_BRIGHT, s=38,
                 edgecolors=DARK_NAVY, linewidths=0.8, zorder=5)
    ax_c.set_aspect('equal', adjustable='box')
    ax_c.set_xlim(-0.85, 3.65)
    ax_c.set_ylim(-2.45, 2.55)
    ax_c.set_title(r'(C) Inward $G_{\mathrm{FU},57}$ ($57$v, $198$e, $\chi_f = 311/86$, Lean)',
                   fontsize=9.8, fontweight='bold', color=DARK_NAVY, pad=7)
    ax_c.legend(loc='lower right', fontsize=7.5, frameon=True, facecolor='white',
                edgecolor=RULE, handlelength=1.4, handletextpad=0.35)
    ax_c.set_xlabel(r'$x$', fontsize=9.0, fontweight='bold')
    ax_c.grid(True, alpha=0.45, zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (12.2, 4.55), 'pixels': (int(12.2 * dpi), int(4.55 * dpi))}


def build_parser():
    """Build CLI parser with paired single-letter and long options."""
    parser = argparse.ArgumentParser(
        description='Generate all 4 300-DPI figures for the Hadwiger-Nelson fractional paper.'
    )
    parser.add_argument(
        '-o',
        '--outdir',
        default=str(DEFAULT_OUTDIR),
        help='Output directory for PNGs and figures.out.',
    )
    parser.add_argument(
        '-d',
        '--dpi',
        type=int,
        default=300,
        help='Output raster DPI (default: 300).',
    )
    return parser


def main(argv=None):
    t_cpu0 = time.process_time()
    parser = build_parser()
    args = parser.parse_args(argv)
    configure_style()
    outdir = pathlib.Path(args.outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    emb = load_exact_embeddings()

    outputs = []
    p1 = outdir / 'hero_graphic.png'
    m1 = make_hero_graphic(p1, dpi=args.dpi)
    outputs.append(('hero_graphic.png', p1, m1))

    p2 = outdir / 'discovery_architecture.png'
    m2 = make_discovery_architecture(p2, dpi=args.dpi)
    outputs.append(('discovery_architecture.png', p2, m2))

    p3 = outdir / 'padic_finite_field.png'
    m3 = make_padic_finite_field(p3, dpi=args.dpi)
    outputs.append(('padic_finite_field.png', p3, m3))

    p4 = outdir / 'planar_unit_distance_ladder.png'
    m4 = make_planar_ladder_figure(p4, emb, dpi=args.dpi)
    outputs.append(('planar_unit_distance_ladder.png', p4, m4))

    elapsed_cpu = time.process_time() - t_cpu0
    lines = ['=== Hadwiger-Nelson Fractional Figures Receipt ===']
    lines.append(f'dpi: {args.dpi}')
    lines.append('Hero print width, scale and type sizes are nominal estimates for a 6.193 inch layout.')
    for fname, path, meta in outputs:
        lines.append(f'{fname}: sha256={sha256_file(path)} meta={meta}')
    lines.append(f'cpu_time_sec: {elapsed_cpu:.3f}')
    out_txt = '\n'.join(lines) + '\n'
    (outdir / 'figures.out').write_text(out_txt, encoding='utf-8')
    sys.stdout.write(out_txt)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
