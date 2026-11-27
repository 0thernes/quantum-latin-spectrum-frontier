# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Zero-Dependency Vector Figure Generator (Native TikZ/LaTeX + Standalone Okabe-Ito SVGs).

Generates 4 publication-grade vector figures directly from `data/*.json` and `results/*.json`:
  - `paper/figures/fig1_spectrum_closure.tex` & `.svg`
  - `paper/figures/fig2_mcisqls_matrices.tex` & `.svg`
  - `paper/figures/fig3_odd_order_poa5.tex` & `.svg`
  - `paper/figures/fig4_qgtl_moonlab_stack.tex` & `.svg`
"""
from __future__ import annotations

import json
import math
import pathlib
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
SITE_FIG_DIR = ROOT / "docs" / "site" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
SITE_FIG_DIR.mkdir(parents=True, exist_ok=True)

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_GREEN = "#009E73"
C_VERMILION = "#D55E00"
C_SKY = "#56B4E9"
C_GRAY = "#6C757D"
C_DARK = "#1F2933"


def write_svg(name: str, svg: str) -> None:
    content = svg.rstrip("\n") + "\n"
    (FIG_DIR / f"{name}.svg").write_text(content, encoding="utf-8", newline="\n")
    (SITE_FIG_DIR / f"{name}.svg").write_text(content, encoding="utf-8", newline="\n")


def write_tikz(name: str, tex: str) -> None:
    header = "% SPDX-License-Identifier: CC-BY-4.0\n% Copyright (c) 2026 Alexander Stephen Donahue\n"
    body = tex if tex.lstrip().startswith("% SPDX-License-Identifier:") else header + tex.lstrip("\n")
    (FIG_DIR / f"{name}.tex").write_text(body.rstrip("\n") + "\n", encoding="utf-8", newline="\n")


def gen_fig1() -> None:
    ledger = json.loads((ROOT / "data" / "spectrum_closure_ledger.json").read_text(encoding="utf-8"))
    open7_exact = {int(k) for k, v in ledger["v7"].items() if v["status"] == "EXACT"}
    open7_num = {int(k) for k, v in ledger["v7"].items() if v["status"] != "EXACT"}

    # --- SVG ---
    bars = [("v = 7", 19, 14, 5), ("v = 9", 13, 13, 0), ("v = 11", 73, 73, 0), ("v = 23", 1, 1, 0)]
    svg_parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 380" font-family="Georgia, serif">',
        '<rect width="920" height="380" fill="#ffffff"/>',
        '<text x="235" y="26" text-anchor="middle" font-size="14" font-weight="bold" fill="#1F2933">A. Resolution of Open QLS Cardinality Cases (v ≥ 8: 87/87 = 100%)</text>',
        '<line x1="60" y1="310" x2="430" y2="310" stroke="#1F2933" stroke-width="1.2"/>',
        '<line x1="60" y1="55" x2="60" y2="310" stroke="#1F2933" stroke-width="1.2"/>',
    ]
    for yv in [0, 20, 40, 60, 80]:
        yy = 310 - yv * 3.0
        svg_parts.append(f'<line x1="56" y1="{yy:.1f}" x2="430" y2="{yy:.1f}" stroke="#e2e8f0" stroke-dasharray="3,3"/>')
        svg_parts.append(f'<text x="50" y="{yy+4:.1f}" text-anchor="end" font-size="11" fill="#475569">{yv}</text>')
    for idx, (lbl, prior, closed, rem) in enumerate(bars):
        cx = 108 + idx * 88
        for dx, val, col in [(-24, prior, C_GRAY), (0, closed, C_BLUE), (24, rem, C_ORANGE)]:
            h = val * 3.0
            yy = 310 - h
            svg_parts.append(f'<rect x="{cx+dx-10}" y="{yy:.1f}" width="20" height="{h:.1f}" fill="{col}" rx="2"/>')
            svg_parts.append(f'<text x="{cx+dx}" y="{yy-5:.1f}" text-anchor="middle" font-size="10" font-weight="bold" fill="{C_DARK}">{val}</text>')
        svg_parts.append(f'<text x="{cx}" y="330" text-anchor="middle" font-size="11.5" fill="{C_DARK}">{lbl}</text>')
    # Legend left
    svg_parts += [
        f'<rect x="75" y="45" width="12" height="12" fill="{C_GRAY}"/><text x="92" y="55" font-size="10.5" fill="{C_DARK}">Open in arXiv:2607.19969v2</text>',
        f'<rect x="75" y="63" width="12" height="12" fill="{C_BLUE}"/><text x="92" y="73" font-size="10.5" fill="{C_DARK}">Exact algebraic closure (this work)</text>',
        f'<rect x="75" y="81" width="12" height="12" fill="{C_ORANGE}"/><text x="92" y="91" font-size="10.5" fill="{C_DARK}">Numerical 1e-15 tail (exact open)</text>',
        '<text x="690" y="26" text-anchor="middle" font-size="14" font-weight="bold" fill="#1F2933">B. Complete QLS(7) Spectrum Map (c = 7..49)</text>',
    ]
    for idx, c in enumerate(range(7, 50)):
        row = idx // 7
        col = idx % 7
        x0 = 495 + col * 54
        y0 = 48 + row * 38
        if c == 8:
            fill, tcol = C_DARK, "#ffffff"
        elif c in open7_exact:
            fill, tcol = C_BLUE, "#ffffff"
        elif c in open7_num:
            fill, tcol = C_ORANGE, C_DARK
        else:
            fill, tcol = C_SKY, C_DARK
        svg_parts.append(f'<rect x="{x0}" y="{y0}" width="48" height="32" rx="5" fill="{fill}"/>')
        svg_parts.append(f'<text x="{x0+24}" y="{y0+21}" text-anchor="middle" font-size="12" font-weight="bold" fill="{tcol}">{c}</text>')
    svg_parts += [
        f'<rect x="495" y="335" width="12" height="12" fill="{C_SKY}"/><text x="512" y="345" font-size="10.5" fill="{C_DARK}">Known (23)</text>',
        f'<rect x="590" y="335" width="12" height="12" fill="{C_BLUE}"/><text x="607" y="345" font-size="10.5" fill="{C_DARK}">Proved exact (14)</text>',
        f'<rect x="712" y="335" width="12" height="12" fill="{C_ORANGE}"/><text x="729" y="345" font-size="10.5" fill="{C_DARK}">1e-15 tail (5)</text>',
        f'<rect x="815" y="335" width="12" height="12" fill="{C_DARK}"/><text x="832" y="345" font-size="10.5" fill="{C_DARK}">Imposs. (1)</text>',
        "</svg>",
    ]
    write_svg("fig1_spectrum_closure", "\n".join(svg_parts))

    # --- Native TikZ ---
    tikz_cells = []
    for idx, c in enumerate(range(7, 50)):
        r = 6 - (idx // 7)
        col = idx % 7
        if c == 8:
            sty = "fill=oiDark,text=white"
        elif c in open7_exact:
            sty = "fill=oiBlue,text=white"
        elif c in open7_num:
            sty = "fill=oiOrange,text=oiDark"
        else:
            sty = "fill=oiSky!75,text=oiDark"
        tikz_cells.append(f"  \\node[draw=white,rounded corners=2pt,minimum width=0.62cm,minimum height=0.45cm,font=\\scriptsize\\bfseries,{sty}] at ({col*0.68:.2f},{r*0.52:.2f}) {{{c}}};")
    tex = r"""\begin{tikzpicture}[scale=0.95]
% Panel A: Bar chart of open vs closed QLS cases
\begin{scope}[xshift=0cm,yshift=0.3cm]
  \node[font=\small\bfseries] at (2.8,4.15) {A. Open QLS Cases Resolved ($v\ge 8$: $87/87 = 100\%$)};
  \draw[oiDark,thick] (0,0) -- (5.7,0);
  \draw[oiDark,thick] (0,0) -- (0,3.65);
  \foreach \y/\yl in {0/0, 0.9/20, 1.8/40, 2.7/60, 3.6/80} {
    \draw[gray!30,densely dotted] (0,\y) -- (5.7,\y);
    \node[left,font=\scriptsize] at (0,\y) {\yl};
  }
  \node[rotate=90,font=\scriptsize] at (-0.65,1.8) {Cardinality values};
  % v=7 (19,14,5), v=9 (13,13,0), v=11 (73,73,0), v=23 (1,1,0)  scale: 0.045 cm/unit
  \foreach \x/\lbl/\a/\b/\c in {0.8/$v=7$/19/14/5, 2.2/$v=9$/13/13/0, 3.6/$v=11$/73/73/0, 5.0/$v=23$/1/1/0} {
    \fill[oiGray!85] (\x-0.42,0) rectangle (\x-0.16,\a*0.045);
    \node[above,font=\tiny\bfseries] at (\x-0.29,\a*0.045) {\a};
    \fill[oiBlue] (\x-0.13,0) rectangle (\x+0.13,\b*0.045);
    \node[above,font=\tiny\bfseries,oiBlue] at (\x,\b*0.045) {\b};
    \fill[oiOrange] (\x+0.16,0) rectangle (\x+0.42,\c*0.045);
    \node[above,font=\tiny\bfseries,oiVermilion] at (\x+0.29,\c*0.045) {\c};
    \node[below,font=\scriptsize] at (\x,0) {\lbl};
  }
  \fill[oiGray!85] (0.2,3.25) rectangle (0.42,3.42); \node[right,font=\tiny] at (0.45,3.34) {Open in \cite{ZhangLvCao2026}};
  \fill[oiBlue] (0.2,2.95) rectangle (0.42,3.12); \node[right,font=\tiny] at (0.45,3.04) {Exact closure (this work)};
  \fill[oiOrange] (0.2,2.65) rectangle (0.42,2.82); \node[right,font=\tiny] at (0.45,2.74) {Numerical $10^{-15}$ tail (open)};
\end{scope}
% Panel B: QLS(7) complete spectrum grid
\begin{scope}[xshift=7.0cm,yshift=0.55cm]
  \node[font=\small\bfseries] at (2.05,3.90) {B. Complete $\mathrm{QLS}(7)$ Spectrum ($c=7\dots 49$)};
""" + "\n".join(tikz_cells) + r"""
  \node[fill=oiSky!75,minimum width=0.25cm,minimum height=0.2cm] at (0.0,-0.65) {}; \node[right,font=\tiny] at (0.16,-0.65) {Known (23)};
  \node[fill=oiBlue,minimum width=0.25cm,minimum height=0.2cm] at (1.35,-0.65) {}; \node[right,font=\tiny] at (1.51,-0.65) {Exact here (14)};
  \node[fill=oiOrange,minimum width=0.25cm,minimum height=0.2cm] at (2.95,-0.65) {}; \node[right,font=\tiny] at (3.11,-0.65) {$10^{-15}$ tail (5)};
  \node[fill=oiDark,minimum width=0.25cm,minimum height=0.2cm] at (4.35,-0.65) {}; \node[right,font=\tiny] at (4.51,-0.65) {$c=8$ imposs.};
\end{scope}
\end{tikzpicture}
"""
    write_tikz("fig1_spectrum_closure", tex)


def color_diverging(val: float, vmax: float) -> str:
    t = max(-1.0, min(1.0, val / max(vmax, 1e-9)))
    if abs(t) < 1e-6:
        return "#f8fafc"
    if t > 0:
        r = int(248 + (0 - 248) * t)
        g = int(250 + (114 - 250) * t)
        b = int(252 + (178 - 252) * t)
    else:
        u = -t
        r = int(248 + (213 - 248) * u)
        g = int(250 + (94 - 250) * u)
        b = int(252 + (0 - 252) * u)
    return f"#{r:02x}{g:02x}{b:02x}"


def gen_fig2() -> None:
    ew = json.loads((ROOT / "data" / "exact_witnesses.json").read_text(encoding="utf-8"))
    mc = ew["mcisqls"]
    keys = [
        ("n7_halfZ", "MCISQLS(7) (1/2)Z", 28),
        ("n8_zsqrt2", "MCISQLS(8) (1/2)Z[√2]", 36),
        ("n9_f32_golden", "MCISQLS(9) (1/6)Z[√5]", 45),
        ("n11_thirdZ", "MCISQLS(11) (1/3)Z", 66),
        ("n16_q_sqrt2_sqrt113", "MCISQLS(16) Q(√2,√113)", 136),
        ("n17_div17Z", "MCISQLS(17) (1/17)Z", 153),
        ("n19_div19Z", "MCISQLS(19) (1/19)Z", 190),
    ]
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 440" font-family="Georgia, serif">',
           '<rect width="920" height="440" fill="#ffffff"/>']
    tikz_panels = []
    for idx, (key, title, card) in enumerate(keys):
        ms = mc[key]["matrix_str"]
        m = len(ms)
        mat = [[float(sp.N(sp.sympify(s))) for s in row] for row in ms]
        vmax = max(abs(x) for row in mat for x in row)
        col_i = idx % 4
        row_i = idx // 4
        ox = 24 + col_i * 224
        oy = 36 + row_i * 208
        box = 162.0
        cell = box / m
        svg.append(f'<text x="{ox+box/2:.1f}" y="{oy-8}" text-anchor="middle" font-size="11.5" font-weight="bold" fill="{C_DARK}">{title} ({card}/{card})</text>')
        for r in range(m):
            for c in range(m):
                fill = color_diverging(mat[r][c], vmax)
                svg.append(f'<rect x="{ox+c*cell:.2f}" y="{oy+r*cell:.2f}" width="{cell:.2f}" height="{cell:.2f}" fill="{fill}" stroke="#e2e8f0" stroke-width="0.25"/>')
        svg.append(f'<rect x="{ox}" y="{oy}" width="{box}" height="{box}" fill="none" stroke="{C_DARK}" stroke-width="0.9"/>')

        # TikZ panel
        tx = col_i * 3.55
        ty = (1 - row_i) * 3.55
        tbox = 2.65
        tcell = tbox / m
        tex_title = title.replace("√", r"\sqrt{").replace("[", r"[").replace("]", r"]")
        # Clean LaTeX titles explicitly
        latex_titles = [
            r"$\mathrm{MCISQLS}(7)$, $\frac{1}{2}\mathbb{Z}$",
            r"$\mathrm{MCISQLS}(8)$, $\frac{1}{2}\mathbb{Z}[\sqrt{2}]$",
            r"$\mathrm{MCISQLS}(9)$, $\frac{1}{6}\mathbb{Z}[\sqrt{5}]$",
            r"$\mathrm{MCISQLS}(11)$, $\frac{1}{3}\mathbb{Z}$",
            r"$\mathrm{MCISQLS}(16)$, $\mathbb{Q}(\sqrt{2},\sqrt{113})$",
            r"$\mathrm{MCISQLS}(17)$, $\frac{1}{17}\mathbb{Z}$",
            r"$\mathrm{MCISQLS}(19)$, $\frac{1}{19}\mathbb{Z}$",
        ]
        p_lines = [f"  \\begin{{scope}}[xshift={tx:.2f}cm,yshift={ty:.2f}cm]",
                   f"    \\node[font=\\scriptsize\\bfseries] at ({tbox/2:.2f},{tbox+0.25:.2f}) {{{latex_titles[idx]}}};"]
        for r in range(m):
            for c in range(m):
                v = mat[r][c] / max(vmax, 1e-9)
                if abs(v) > 1e-6:
                    pct = int(min(100, max(12, round(abs(v) * 100))))
                    col_name = f"oiBlue!{pct}" if v > 0 else f"oiVermilion!{pct}"
                    p_lines.append(f"    \\fill[{col_name}] ({c*tcell:.3f},{(m-1-r)*tcell:.3f}) rectangle ({(c+1)*tcell:.3f},{(m-r)*tcell:.3f});")
        p_lines.append(f"    \\draw[oiDark,thin] (0,0) rectangle ({tbox:.2f},{tbox:.2f});")
        p_lines.append("  \\end{scope}")
        tikz_panels.append("\n".join(p_lines))

    # 8th panel: Mod-4 closure summary
    ox, oy = 24 + 3 * 224, 36 + 208
    svg.append(f'<text x="{ox+81}" y="{oy-8}" text-anchor="middle" font-size="11.5" font-weight="bold" fill="{C_DARK}">Mod-4 Residue Closure</text>')
    for idx_m, (lbl, prior) in enumerate([("n ≡ 0 mod 4", False), ("n ≡ 1 mod 4", False), ("n ≡ 2 mod 4", True), ("n ≡ 3 mod 4", False)]):
        yy = oy + 18 + idx_m * 36
        svg.append(f'<text x="{ox+2}" y="{yy+14}" font-size="10.5" fill="{C_DARK}">{lbl}</text>')
        svg.append(f'<rect x="{ox+76}" y="{yy}" width="84" height="20" rx="4" fill="{C_GREEN if not prior else C_SKY}"/>')
        svg.append(f'<text x="{ox+118}" y="{yy+14}" text-anchor="middle" font-size="9.5" font-weight="bold" fill="#ffffff">{"Prior" if prior else "Solved ∞"}</text>')
    svg.append("</svg>")
    write_svg("fig2_mcisqls_matrices", "\n".join(svg))

    tikz_panels.append(r"""  \begin{scope}[xshift=10.65cm,yshift=0.00cm]
    \node[font=\scriptsize\bfseries] at (1.32,2.90) {All Residue Classes $\bmod 4$};
    \foreach \y/\lbl/\st/\col in {2.10/$n\equiv 0$/Solved $\infty$/oiGreen, 1.45/$n\equiv 1$/Solved $\infty$/oiGreen, 0.80/$n\equiv 2$/Prior \cite{ZhangCao2026MCISQLS}/oiSky, 0.15/$n\equiv 3$/Solved $\infty$/oiGreen} {
      \node[right,font=\scriptsize] at (0.0,\y+0.18) {\lbl};
      \fill[\col,rounded corners=2pt] (1.15,\y) rectangle (2.65,\y+0.38);
      \node[font=\tiny\bfseries,text=white] at (1.90,\y+0.19) {\st};
    }
  \end{scope}""")
    tex = "\\begin{tikzpicture}[scale=0.92]\n" + "\n".join(tikz_panels) + "\n\\end{tikzpicture}\n"
    write_tikz("fig2_mcisqls_matrices", tex)


def gen_fig3() -> None:
    ew = json.loads((ROOT / "data" / "exact_witnesses.json").read_text(encoding="utf-8"))
    poa5 = ew["order5_blocks"]["poa5_golden_zsqrt5_div4"]
    s5 = math.sqrt(5.0)
    rows = [(f"({i},{j})", [(a + b * s5) / 4.0 for (a, b) in poa5[i][j]]) for i in range(5) for j in range(5) if poa5[i][j] is not None]

    # --- SVG ---
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 380" font-family="Georgia, serif">',
        '<rect width="920" height="380" fill="#ffffff"/>',
        f'<text x="230" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="{C_DARK}">A. Dual-Punctured Odd-Order Decomposition (v = 2m - 1)</text>',
        f'<rect x="45" y="48" width="155" height="135" fill="{C_SKY}" fill-opacity="0.3" stroke="{C_BLUE}" stroke-width="2"/>',
        f'<text x="122" y="110" text-anchor="middle" font-size="13" font-weight="bold" fill="{C_DARK}">W · A</text>',
        f'<text x="122" y="130" text-anchor="middle" font-size="11" fill="{C_DARK}">QLS(m-1) ⊂ C^(m-1)</text>',
        f'<rect x="208" y="48" width="215" height="135" fill="{C_ORANGE}" fill-opacity="0.25" stroke="{C_VERMILION}" stroke-width="2"/>',
        f'<text x="315" y="110" text-anchor="middle" font-size="13" font-weight="bold" fill="{C_DARK}">B(Q^(1))</text>',
        f'<text x="315" y="130" text-anchor="middle" font-size="11" fill="{C_DARK}">Rows 1..m-1 of QLS(m) ⊂ C^m</text>',
        f'<rect x="45" y="191" width="155" height="155" fill="{C_ORANGE}" fill-opacity="0.25" stroke="{C_VERMILION}" stroke-width="2"/>',
        f'<text x="122" y="262" text-anchor="middle" font-size="13" font-weight="bold" fill="{C_DARK}">D · B(Q^(2))^T</text>',
        f'<text x="122" y="282" text-anchor="middle" font-size="11" fill="{C_DARK}">Phase-twisted ⊂ C^m</text>',
        f'<rect x="208" y="191" width="215" height="155" fill="{C_SKY}" fill-opacity="0.3" stroke="{C_BLUE}" stroke-width="2"/>',
    ]
    for k in range(5):
        cx = 208 + k * 43
        cy = 191 + k * 31
        svg.append(f'<rect x="{cx}" y="{cy}" width="43" height="31" fill="{C_VERMILION}" stroke="#ffffff"/>')
        svg.append(f'<text x="{cx+21.5}" y="{cy+20}" text-anchor="middle" font-size="11" font-weight="bold" fill="#ffffff">|e{k}⟩</text>')
    svg += [
        f'<text x="358" y="232" text-anchor="middle" font-size="12" font-weight="bold" fill="{C_BLUE}">POA(m) ⊂ C^(m-1)</text>',
        f'<text x="276" y="325" text-anchor="middle" font-size="12" font-weight="bold" fill="{C_BLUE}">POA(m) ⊂ C^(m-1)</text>',
        f'<text x="700" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="{C_DARK}">B. Golden-Ratio POA(5) (20/20 Rays in (1/4)Z[√5])</text>',
    ]
    for r_i, (lbl, vec) in enumerate(rows):
        yy = 48 + r_i * 15.2
        svg.append(f'<text x="536" y="{yy+11:.1f}" text-anchor="end" font-size="9.5" fill="{C_DARK}">{lbl}</text>')
        for c_i, val in enumerate(vec):
            xx = 544 + c_i * 80
            fill = color_diverging(val, 1.0)
            svg.append(f'<rect x="{xx}" y="{yy:.1f}" width="78" height="14.2" fill="{fill}" stroke="#cbd5e1" stroke-width="0.4"/>')
            svg.append(f'<text x="{xx+39}" y="{yy+10.5:.1f}" text-anchor="middle" font-size="8.5" fill="{C_DARK if abs(val)<0.7 else "#ffffff"}">{val:+.3f}</text>')
    svg.append("</svg>")
    write_svg("fig3_odd_order_poa5", "\n".join(svg))

    # --- Native TikZ ---
    poa_tikz = []
    for r_i, (lbl, vec) in enumerate(rows):
        yy = (19 - r_i) * 0.22
        if r_i % 2 == 0:
            poa_tikz.append(f"    \\node[left,font=\\tiny] at (0,{yy+0.11:.2f}) {{{lbl}}};")
        for c_i, val in enumerate(vec):
            if abs(val) > 1e-6:
                pct = int(min(100, max(18, round(abs(val) * 100))))
                col = f"oiBlue!{pct}" if val > 0 else f"oiVermilion!{pct}"
                poa_tikz.append(f"    \\fill[{col}] ({c_i*0.95:.2f},{yy:.2f}) rectangle ({(c_i+1)*0.95:.2f},{yy+0.21:.2f});")
            poa_tikz.append(f"    \\draw[gray!35,very thin] ({c_i*0.95:.2f},{yy:.2f}) rectangle ({(c_i+1)*0.95:.2f},{yy+0.21:.2f});")
    tex = r"""\begin{tikzpicture}[scale=0.95]
\begin{scope}[xshift=0cm,yshift=0.1cm]
  \node[font=\small\bfseries] at (3.2,4.75) {A. Dual-Punctured Odd-Order Block ($v=2m-1$)};
  \fill[oiSky!25,draw=oiBlue,thick] (0,2.45) rectangle (2.6,4.35);
  \node[align=center,font=\scriptsize] at (1.3,3.40) {\textbf{$W\cdot A$}\\$\mathrm{QLS}(m-1)\subset\mathbb{C}^{m-1}$};
  \fill[oiOrange!22,draw=oiVermilion,thick] (2.75,2.45) rectangle (6.35,4.35);
  \node[align=center,font=\scriptsize] at (4.55,3.40) {\textbf{$B(Q^{(1)})$}\\Rows $1\dots m-1\subset\mathbb{C}^{m}$};
  \fill[oiOrange!22,draw=oiVermilion,thick] (0,0) rectangle (2.6,2.30);
  \node[align=center,font=\scriptsize] at (1.3,1.15) {\textbf{$D\cdot B(Q^{(2)})^\top$}\\Phase-twisted $\subset\mathbb{C}^{m}$};
  \fill[oiSky!25,draw=oiBlue,thick] (2.75,0) rectangle (6.35,2.30);
  \foreach \k in {0,1,2,3,4} {
    \fill[oiVermilion!85,draw=white] (2.75+\k*0.72,1.84-\k*0.46) rectangle (2.75+\k*0.72+0.72,2.30-\k*0.46);
    \node[font=\tiny\bfseries,text=white] at (2.75+\k*0.72+0.36,2.07-\k*0.46) {$|e_\k\rangle$};
  }
  \node[font=\scriptsize\bfseries,oiBlue] at (5.35,1.65) {$\mathrm{POA}(m)$};
  \node[font=\scriptsize\bfseries,oiBlue] at (3.75,0.45) {$\mathrm{POA}(m)\subset\mathbb{C}^{m-1}$};
\end{scope}
\begin{scope}[xshift=7.8cm,yshift=0.0cm]
  \node[font=\small\bfseries] at (1.9,4.85) {B. Golden-Ratio $\mathrm{POA}(5)$ ($20/20$ Rays)};
""" + "\n".join(poa_tikz) + r"""
  \foreach \c/\lb in {0/$e_0$,1/$e_1$,2/$e_2$,3/$e_3$} {
    \node[below,font=\scriptsize] at (\c*0.95+0.475,0) {\lb};
  }
\end{scope}
\end{tikzpicture}
"""
    write_tikz("fig3_odd_order_poa5", tex)


def gen_fig4() -> None:
    qgtl = json.loads((ROOT / "results" / "qgtl_metric_report.json").read_text(encoding="utf-8"))
    moon = json.loads((ROOT / "results" / "moonlab_ueb_report.json").read_text(encoding="utf-8"))

    def g_tt(t: float) -> float:
        D = t * t + 7.0
        D2 = D * D
        ap = (2.0 * D - 4.0 * t * (t - 1.0)) / D2
        bp = (2.0 * D - 4.0 * t * (t + 3.0)) / D2
        cp = (2.0 * t * D - 2.0 * t * (t * t - 1.0)) / D2
        return 3.0 * ap * ap + bp * bp + cp * cp

    # Curve points for SVG & TikZ
    pts = [(-5.0 + 10.0 * i / 80.0, g_tt(-5.0 + 10.0 * i / 80.0)) for i in range(81)]
    gmax = max(y for _, y in pts)

    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 360" font-family="Georgia, serif">',
        '<rect width="920" height="360" fill="#ffffff"/>',
        f'<text x="235" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="{C_DARK}">A. QGTL Fubini–Study Metric g_tt(t) on MCISQLS(7)(t)</text>',
        f'<line x1="60" y1="300" x2="420" y2="300" stroke="{C_DARK}" stroke-width="1.2"/>',
        f'<line x1="60" y1="50" x2="60" y2="300" stroke="{C_DARK}" stroke-width="1.2"/>',
    ]
    poly = " ".join(f"{60 + (t+5.0)/10.0*360:.1f},{300 - (y/(gmax*1.12))*245:.1f}" for (t, y) in pts)
    svg.append(f'<polyline fill="none" stroke="{C_BLUE}" stroke-width="2.4" points="{poly}"/>')
    for s in qgtl["mcisqls7_curve_samples"]:
        sx = 60 + (s["t"] + 5.0) / 10.0 * 360.0
        sy = 300 - (s["g_tt_qgtl"] / (gmax * 1.12)) * 245.0
        svg.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="4.2" fill="{C_VERMILION}"/>')
    svg += [
        f'<text x="240" y="335" text-anchor="middle" font-size="11" fill="{C_DARK}">Rational parameter t ∈ [-5, 5] (QGTL max err = {qgtl["mcisqls7_curve_max_g_tt_err"]:.2e})</text>',
        f'<text x="690" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="{C_DARK}">B. Moonlab 3-Qubit UEB &amp; Teleportation (-log10 residual)</text>',
    ]
    bars = [
        ("MCISQLS(8) Ortho", moon["max_ortho_err"]),
        ("MCISQLS(8) Sym", moon["max_sym_err"]),
        ("64-Op UEB Unitary", moon["max_ueb_unitary_err"]),
        ("64-Op UEB HS Ortho", moon["max_ueb_hs_err"]),
        ("3-Qubit Gate Inv.", moon["max_gate_invariance_dev"]),
        ("Born Completeness", moon["max_born_completeness_dev"]),
        ("Teleport |F - 1|", moon["max_teleport_fidelity_err"]),
    ]
    for i, (lbl, v) in enumerate(bars):
        yy = 56 + i * 35
        neglog = -math.log10(max(v, 1e-17))
        bw = neglog / 18.0 * 240.0
        svg.append(f'<text x="588" y="{yy+16}" text-anchor="end" font-size="10.5" fill="{C_DARK}">{lbl}</text>')
        svg.append(f'<rect x="596" y="{yy+2}" width="{bw:.1f}" height="20" rx="3" fill="{C_GREEN}"/>')
        svg.append(f'<text x="{596+bw+6:.1f}" y="{yy+16}" font-size="10" fill="{C_DARK}">{v:.1e}</text>')
    svg.append("</svg>")
    write_svg("fig4_qgtl_moonlab_stack", "\n".join(svg))

    # --- Native TikZ ---
    curve_coords = " ".join(f"({(t+5.0)*0.54:.3f},{(y/(gmax*1.12))*3.4:.3f})" for (t, y) in pts)
    samp_nodes = "\n".join(
        f"  \\fill[oiVermilion] ({(s['t']+5.0)*0.54:.3f},{(s['g_tt_qgtl']/(gmax*1.12))*3.4:.3f}) circle (1.8pt);"
        for s in qgtl["mcisqls7_curve_samples"]
    )
    bar_lines = []
    for i, (lbl, v) in enumerate(bars):
        yy = (6 - i) * 0.48
        nl = -math.log10(max(v, 1e-17))
        bw = nl / 18.0 * 3.5
        bar_lines.append(f"  \\node[left,font=\\tiny] at (0,{yy+0.15:.2f}) {{{lbl}}};")
        bar_lines.append(f"  \\fill[oiGreen!85,rounded corners=1pt] (0,{yy:.2f}) rectangle ({bw:.3f},{yy+0.30:.2f});")
        bar_lines.append(f"  \\node[right,font=\\tiny] at ({bw+0.05:.3f},{yy+0.15:.2f}) {{${v:.1e}$}};")
    tex = r"""\begin{tikzpicture}[scale=0.95]
\begin{scope}[xshift=0cm,yshift=0.15cm]
  \node[font=\small\bfseries] at (2.7,3.85) {A. QGTL Metric $g_{tt}(t)$ on $\mathrm{MCISQLS}(7)(t)$};
  \draw[oiDark,thick] (0,0) -- (5.5,0);
  \draw[oiDark,thick] (0,0) -- (0,3.55);
  \foreach \x/\t in {0/-5, 1.35/-2.5, 2.7/0, 4.05/2.5, 5.4/5} {
    \draw[gray!30,densely dotted] (\x,0) -- (\x,3.5);
    \node[below,font=\tiny] at (\x,0) {\t};
  }
  \node[below,font=\scriptsize] at (2.7,-0.38) {Rational parameter $t$};
  \node[rotate=90,font=\scriptsize] at (-0.52,1.75) {Fubini--Study $g_{tt}(t)$};
  \draw[oiBlue,very thick,smooth] plot coordinates {""" + curve_coords + r"""};
""" + samp_nodes + r"""
  \draw[oiGreen,dashed] (4.32,0) -- (4.32,2.7);
  \node[right,font=\tiny,oiGreen] at (4.34,2.55) {$t=3$};
\end{scope}
\begin{scope}[xshift=8.55cm,yshift=0.25cm]
  \node[font=\small\bfseries] at (1.7,3.75) {B. Moonlab 3-Qubit UEB ($-\log_{10}$ err)};
  \draw[oiVermilion,dashed] (2.33,-0.05) -- (2.33,3.35);
  \node[below,font=\tiny,oiVermilion] at (2.33,-0.08) {$10^{-12}$ tol};
""" + "\n".join(bar_lines) + r"""
\end{scope}
\end{tikzpicture}
"""
    write_tikz("fig4_qgtl_moonlab_stack", tex)


def main() -> None:
    gen_fig1()
    gen_fig2()
    gen_fig3()
    gen_fig4()
    print(f"Generated 4 native TikZ (.tex) + standalone Okabe-Ito SVG (.svg) vector figures in {FIG_DIR}")


if __name__ == "__main__":
    main()
