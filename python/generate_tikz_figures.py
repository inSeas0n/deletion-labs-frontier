"""Generate publication-grade 100% offline-native pure-TikZ vector figures from verified paper/data/*.dat.
Zero pgfplots dependency — compiles cleanly in offline tectonic and standard arXiv TeX Live!
"""

from __future__ import annotations

import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "paper" / "data"
FIGS = ROOT / "paper" / "figures"
FIGS.mkdir(parents=True, exist_ok=True)


def load_cols(path: Path) -> dict[str, list[float]]:
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    hdr = lines[0].split()
    cols: dict[str, list[float]] = {h: [] for h in hdr}
    for ln in lines[1:]:
        parts = ln.split()
        for h, v in zip(hdr, parts):
            try:
                cols[h].append(float(v))
            except ValueError:
                pass
    return cols


def poly_path(xs: list[float], ys: list[float], xmap, ymap) -> str:
    return " -- ".join(f"({xmap(x):.3f},{ymap(y):.3f})" for x, y in zip(xs, ys))


def build_fig1_legendre() -> str:
    d_th = load_cols(DATA / "fig1a_legendre_tau_theory.dat")
    d_em = load_cols(DATA / "fig1a_legendre_tau_emp3203.dat")
    d_sh = load_cols(DATA / "fig1b_legendre_shift_collapse.dat")

    W, H = 6.2, 4.3
    # Left panel: x in [0, 1], y in [0.1, 1.08]
    def lx(x): return x * W
    def ly(y): return (y - 0.10) / (1.08 - 0.10) * H

    # Right panel: x in [0, 0.5], y in [0.8, 6.4]
    def rx(x): return (x / 0.5) * W
    def ry(y): return (y - 0.80) / (6.40 - 0.80) * H

    p_r0 = poly_path(d_th["tau"], d_th["invF_r0"], lx, ly)
    p_rq = poly_path(d_th["tau"], d_th["invF_rq"], lx, ly)
    m_r0 = "\n".join(
        f"  \\draw[blue!75!black, fill=white, line width=0.6pt] ({lx(x):.3f},{ly(y):.3f}) circle (1.5pt);"
        for x, y in zip(d_em["tau"], d_em["emp_r0"])
    )
    m_rq = "\n".join(
        f"  \\fill[red!75!black] ({lx(x)-0.045:.3f},{ly(y)-0.045:.3f}) rectangle ({lx(x)+0.045:.3f},{ly(y)+0.045:.3f});"
        for x, y in zip(d_em["tau"], d_em["emp_rq"])
    )

    p_fint = poly_path(d_sh["r"], d_sh["F_int"], rx, ry)
    p_fdel = poly_path(d_sh["r"], d_sh["F_del"], rx, ry)

    return f"""\\begin{{tikzpicture}}[font=\\footnotesize]
% --- LEFT PANEL: 1/F_del(r, tau) vs p=3203 ---
\\begin{{scope}}
  % Grid
  \\foreach \\xg in {{0,0.25,0.5,0.75,1.0}} {{
    \\draw[gray!22, thin] ({{\\xg*{W:.2f}}}, 0) -- ({{\\xg*{W:.2f}}}, {H:.2f});
    \\node[below, font=\\scriptsize] at ({{\\xg*{W:.2f}}}, -0.06) {{\\xg}};
  }}
  \\foreach \\yg in {{0.2,0.4,0.6,0.8,1.0}} {{
    \\pgfmathsetmacro{{\\yy}}{{(\\yg-0.10)/0.98*{H:.2f}}}
    \\draw[gray!22, thin] (0, \\yy) -- ({W:.2f}, \\yy);
    \\node[left, font=\\scriptsize] at (-0.06, \\yy) {{\\yg}};
  }}
  \\draw[black!75, thin] (0,0) rectangle ({W:.2f},{H:.2f});
  \\draw[red!55!black, dashed, thin] (0,{ly(7/12):.3f}) -- ({W:.2f},{ly(7/12):.3f});
  \\node[red!65!black, font=\\scriptsize, anchor=north, fill=white, inner sep=1pt] at ({lx(0.5):.3f},{ly(7/12)-0.061:.3f}) {{$7/12 \\approx 0.5833$}};
  \\draw[blue!75!black, line width=1.1pt] {p_r0};
  \\draw[red!75!black, line width=1.1pt] {p_rq};
{m_r0}
{m_rq}
  % Axis labels
  \\node[below=10pt, font=\\small] at ({W/2:.2f}, 0) {{Deletion cut fraction $\\tau = p_0 / p$}};
  \\node[rotate=90, above=18pt, font=\\small] at (0, {H/2:.2f}) {{Inverse merit $1/\\Fdel(r,\\tau)$}};
  % Legend box
  \\fill[white, opacity=0.92] (0.18, {H-1.08:.2f}) rectangle (3.35, {H-0.12:.2f});
  \\draw[gray!45, thin] (0.18, {H-1.08:.2f}) rectangle (3.35, {H-0.12:.2f});
  \\draw[blue!75!black, line width=1.1pt] (0.30,{H-0.35:.2f}) -- (0.72,{H-0.35:.2f});
  \\draw[blue!75!black, fill=white, line width=0.6pt] (0.51,{H-0.35:.2f}) circle (1.5pt);
  \\node[right, font=\\scriptsize] at (0.76,{H-0.35:.2f}) {{$r=0$ exact ($p=3203$)}};
  \\draw[red!75!black, line width=1.1pt] (0.30,{H-0.78:.2f}) -- (0.72,{H-0.78:.2f});
  \\fill[red!75!black] (0.465,{H-0.825:.3f}) rectangle (0.555,{H-0.735:.3f});
  \\node[right, font=\\scriptsize] at (0.76,{H-0.78:.2f}) {{$r=\\tfrac{{1}}{{4}}$ exact ($p=3203$)}};
\\end{{scope}}

% --- RIGHT PANEL: F_int(r) vs F_del(r) ---
\\begin{{scope}}[xshift=7.85cm]
  \\foreach \\xg in {{0,0.1,0.2,0.3,0.4,0.5}} {{
    \\draw[gray!22, thin] ({{\\xg/0.5*{W:.2f}}}, 0) -- ({{\\xg/0.5*{W:.2f}}}, {H:.2f});
    \\node[below, font=\\scriptsize] at ({{\\xg/0.5*{W:.2f}}}, -0.06) {{\\xg}};
  }}
  \\foreach \\yg in {{1,2,3,4,5,6}} {{
    \\pgfmathsetmacro{{\\yy}}{{(\\yg-0.80)/5.60*{H:.2f}}}
    \\draw[gray!22, thin] (0, \\yy) -- ({W:.2f}, \\yy);
    \\node[left, font=\\scriptsize] at (-0.06, \\yy) {{\\yg}};
  }}
  \\draw[black!75, thin] (0,0) rectangle ({W:.2f},{H:.2f});
  \\draw[teal!70!black, line width=1.1pt, dashed] {p_fint};
  \\draw[red!75!black, line width=1.3pt] {p_fdel};
  \\draw[black!40, dotted] ({rx(0.25):.3f}, 0) -- ({rx(0.25):.3f}, {ry(6.0):.3f});
  \\node[teal!65!black, font=\\scriptsize, anchor=east] at ({rx(0.25)-0.14:.3f},{ry(6.0)-0.033:.3f}) {{$\\Fint(\\tfrac{{1}}{{4}}) = 6$}};
  \\node[red!75!black, font=\\scriptsize, anchor=south] at ({rx(0.25):.3f},{ry(1.92):.3f}) {{$\\Fdel(\\tfrac{{1}}{{4}}) = \\tfrac{{12}}{{7}}$ ($-71.4\\%$)}};
  \\node[below=10pt, font=\\small] at ({W/2:.2f}, 0) {{Cyclic shift fraction $r$}};
  \\node[rotate=90, above=14pt, font=\\small] at (0, {H/2:.2f}) {{Asymptotic merit factor $F$}};
  \\fill[white, opacity=0.94] (3.78, {H-1.00:.2f}) rectangle (6.08, {H-0.12:.2f});
  \\draw[gray!45, thin] (3.78, {H-1.00:.2f}) rectangle (6.08, {H-0.12:.2f});
  \\draw[teal!70!black, line width=1.1pt, dashed] (3.88,{H-0.35:.2f}) -- (4.28,{H-0.35:.2f});
  \\node[right, font=\\scriptsize] at (4.32,{H-0.35:.2f}) {{Intact $\\Fint(r)$}};
  \\draw[red!75!black, line width=1.3pt] (3.88,{H-0.76:.2f}) -- (4.28,{H-0.76:.2f});
  \\node[right, font=\\scriptsize] at (4.32,{H-0.76:.2f}) {{Deleted $\\Fdel(r)$}};
\\end{{scope}}
\\end{{tikzpicture}}
"""


def build_fig2_inversion_runs() -> str:
    d_ex = load_cols(DATA / "fig2_exact_frontier.dat")
    d_lv = load_cols(DATA / "fig2_live_48_80.dat")
    d_by = load_cols(DATA / "fig2_beyond_100_200.dat")
    d_fr = load_cols(DATA / "fig2_fresnel_immunity.dat")
    d_rn = load_cols(DATA / "fig4_run_length.dat")

    W, H = 6.3, 4.5
    # Left panel: log10(n) in [log10(16), log10(7500)], y in [1.0, 3.30]
    lx_lo, lx_hi = math.log10(15.0), math.log10(7500.0)
    def lx(n): return (math.log10(n) - lx_lo) / (lx_hi - lx_lo) * W
    def ly(f): return (f - 1.00) / (3.30 - 1.00) * H

    # Right panel: n in [12, 210], L_max in [4, 23]
    def rx(n): return (n - 12.0) / (210.0 - 12.0) * W
    def ry(L): return (L - 4.0) / (23.0 - 4.0) * H

    p_ex = poly_path(d_ex["n"], d_ex["F_del"], lx, ly)
    p_lv = poly_path(d_lv["n"], d_lv["F_del"], lx, ly)
    p_f1 = poly_path(d_fr["n"], d_fr["F_1del"], lx, ly)
    p_f2 = poly_path(d_fr["n"], d_fr["F_2del"], lx, ly)

    m_by = "\n".join(
        f"  \\fill[violet!80!black] ({lx(n):.3f},{ly(f)+0.085:.3f}) -- ({lx(n)+0.075:.3f},{ly(f):.3f}) -- ({lx(n):.3f},{ly(f)-0.085:.3f}) -- ({lx(n)-0.075:.3f},{ly(f):.3f}) -- cycle;"
        for n, f in zip(d_by["n"], d_by["F_del"])
    )
    m_f1 = "\n".join(
        f"  \\fill[teal!75!black] ({lx(n):.3f},{ly(f):.3f}) circle (1.4pt);"
        for n, f in zip(d_fr["n"], d_fr["F_1del"])
    )
    m_f2 = "\n".join(
        f"  \\draw[teal!55!black, fill=white, line width=0.5pt] ({lx(n):.3f},{ly(f):.3f}) circle (1.3pt);"
        for n, f in zip(d_fr["n"], d_fr["F_2del"])
    )

    # Right panel sqrt(2n) curve + dots
    s_ns = [16 + i * 2 for i in range(96)]
    p_sq = poly_path(s_ns, [math.sqrt(2.0 * x) for x in s_ns], rx, ry)
    m_rn = "\n".join(
        f"  \\fill[black!85] ({rx(n):.3f},{ry(L):.3f}) circle (1.25pt);"
        for n, L in zip(d_rn["n"], d_rn["L_max"])
    )

    xticks_l = [(20, "20"), (50, "50"), (100, "100"), (400, "400"), (1600, "1600"), (6400, "6400")]
    xg_l = "\n".join(
        f"  \\draw[gray!22, thin] ({lx(v):.3f}, 0) -- ({lx(v):.3f}, {H:.2f});\n"
        f"  \\node[below, font=\\scriptsize] at ({lx(v):.3f}, -0.06) {{{lbl}}};"
        for v, lbl in xticks_l
    )

    return f"""\\begin{{tikzpicture}}[font=\\footnotesize]
% --- LEFT PANEL: Analytic Hierarchy Inversion + Frontiers ---
\\begin{{scope}}
{xg_l}
  \\foreach \\yg in {{1.5,2.0,2.5,3.0}} {{
    \\pgfmathsetmacro{{\\yy}}{{(\\yg-1.00)/2.30*{H:.2f}}}
    \\draw[gray!22, thin] (0, \\yy) -- ({W:.2f}, \\yy);
    \\node[left, font=\\scriptsize] at (-0.06, \\yy) {{\\yg}};
  }}
  \\draw[black!75, thin] (0,0) rectangle ({W:.2f},{H:.2f});
  % Legendre t=1 (12/7) and t=2 (1.3061) ceilings + Fresnel zeta(5) floor (2.9411)
  \\draw[red!75!black, line width=1.0pt, dashed] (0,{ly(12/7):.3f}) -- ({W:.2f},{ly(12/7):.3f});
  \\node[red!70!black, font=\\scriptsize, anchor=south east] at ({W-0.06:.2f},{ly(12/7)+0.032:.3f}) {{Legendre $t{{=}}1$: $12/7$}};
  \\draw[orange!80!black, line width=0.85pt, dashdotted] (3.56,{ly(1.3061192):.3f}) -- ({W:.2f},{ly(1.3061192):.3f});
  \\node[orange!75!black, font=\\scriptsize, anchor=south east] at ({W-0.06:.2f},{ly(1.3061192)+0.036:.3f}) {{Legendre $t{{=}}2$: $1.306$}};
  \\draw[teal!55!black, line width=0.75pt, densely dotted] (3.58,{ly(2.941134):.3f}) -- ({W:.2f},{ly(2.941134):.3f});
  \\node[teal!65!black, font=\\scriptsize, anchor=south east] at ({W-0.06:.2f},{ly(2.941134)+0.042:.3f}) {{Fresnel $\\zeta(5)$: $2.941$}};
  % Curves
  \\draw[black, line width=1.0pt] {p_ex};
  \\draw[blue!70!black, line width=1.0pt, densely dotted] {p_lv};
  \\draw[teal!75!black, line width=1.1pt] {p_f1};
  \\draw[teal!55!black, line width=0.9pt, dashed] {p_f2};
{m_f1}
{m_f2}
{m_by}
  \\node[violet!80!black, font=\\scriptsize, anchor=south east] at ({lx(200)-0.066:.3f},{ly(3.0188)+0.070:.3f}) {{$n{{=}}200$: $3.0188$}};
  \\node[below=10pt, font=\\small] at ({W/2:.2f}, 0) {{Sequence length $n$ (log scale)}};
  \\node[rotate=90, above=16pt, font=\\small] at (0, {H/2:.2f}) {{Deletion merit factor $\\Fdel$}};
  % Legend (kept strictly below red t=1 line and well left of orange t=2 label)
  \\fill[white, opacity=0.95] (0.12, 0.12) rectangle (3.42, 1.28);
  \\draw[gray!45, thin] (0.12, 0.12) rectangle (3.42, 1.28);
  \\draw[black, line width=1.0pt] (0.20, 1.10) -- (0.50, 1.10);
  \\node[right, font=\\tiny] at (0.53, 1.10) {{Exact ($n=16..47$)}};
  \\draw[blue!70!black, line width=1.0pt, densely dotted] (0.20, 0.84) -- (0.50, 0.84);
  \\node[right, font=\\tiny] at (0.53, 0.84) {{Arena ($n=48..80$)}};
  \\fill[violet!80!black] (0.35, 0.64) -- (0.41, 0.58) -- (0.35, 0.52) -- (0.29, 0.58) -- cycle;
  \\node[right, font=\\tiny] at (0.53, 0.58) {{GPU $L_4$-Tabu ($100..200$)}};
  \\draw[teal!75!black, line width=1.1pt] (0.20, 0.32) -- (0.50, 0.32);
  \\node[right, font=\\tiny] at (0.53, 0.32) {{Fresnel ($t{{=}}1$; dashed $t{{=}}2$)}};
\\end{{scope}}

% --- RIGHT PANEL: Run-Length Scaling L_max(n) vs sqrt(2n) ---
\\begin{{scope}}[xshift=7.85cm]
  \\foreach \\xg in {{25,50,75,100,125,150,175,200}} {{
    \\pgfmathsetmacro{{\\xx}}{{(\\xg-12.0)/198.0*{W:.2f}}}
    \\draw[gray!22, thin] (\\xx, 0) -- (\\xx, {H:.2f});
    \\node[below, font=\\scriptsize] at (\\xx, -0.06) {{\\xg}};
  }}
  \\foreach \\yg in {{5,10,15,20}} {{
    \\pgfmathsetmacro{{\\yy}}{{(\\yg-4.0)/19.0*{H:.2f}}}
    \\draw[gray!22, thin] (0, \\yy) -- ({W:.2f}, \\yy);
    \\node[left, font=\\scriptsize] at (-0.06, \\yy) {{\\yg}};
  }}
  \\draw[black!75, thin] (0,0) rectangle ({W:.2f},{H:.2f});
  \\draw[teal!75!black, line width=1.2pt, dashed] {p_sq};
{m_rn}
  \\node[below=10pt, font=\\small] at ({W/2:.2f}, 0) {{Sequence length $n$}};
  \\node[rotate=90, above=14pt, font=\\small] at (0, {H/2:.2f}) {{Longest monotone run $\\ell_{{\\max}}(n)$}};
  \\fill[white, opacity=0.93] (0.16, {H-1.02:.2f}) rectangle (3.72, {H-0.14:.2f});
  \\draw[gray!45, thin] (0.16, {H-1.02:.2f}) rectangle (3.72, {H-0.14:.2f});
  \\draw[teal!75!black, line width=1.2pt, dashed] (0.28, {H-0.36:.2f}) -- (0.74, {H-0.36:.2f});
  \\node[right, font=\\scriptsize] at (0.78, {H-0.36:.2f}) {{Fresnel half-period $\\sqrt{{2n}}$}};
  \\fill[black!85] (0.51, {H-0.76:.2f}) circle (1.5pt);
  \\node[right, font=\\scriptsize] at (0.78, {H-0.76:.2f}) {{Exact / Arena / GPU optima}};
\\end{{scope}}
\\end{{tikzpicture}}
"""


def main() -> None:
    (FIGS / "fig1_legendre.tex").write_text(build_fig1_legendre(), encoding="utf-8", newline="\n")
    (FIGS / "fig2_inversion_runs.tex").write_text(build_fig2_inversion_runs(), encoding="utf-8", newline="\n")
    print(f"Wrote pure-TikZ vector figures to {FIGS}")


if __name__ == "__main__":
    main()
