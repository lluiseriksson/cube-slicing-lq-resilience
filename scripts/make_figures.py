"""
Generate 3 publication-grade 300-DPI STIX figures for:
  Quantitative Resilience of Ball's Cube Slicing in l_p and Szarek's Projection Inequality
  for l_q Balls: Breaking the 10^15 and 1 + 10^-12 Barriers
"""
from __future__ import annotations

import math
import pathlib
import numpy as np
from scipy import integrate, special
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
PAPER_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.8,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})


def phi_p(u: float, p: float) -> float:
    if u == 0.0:
        return 1.0
    if math.isinf(p):
        return math.sin(u) / u
    norm = 2.0 * special.gamma(1.0 + 1.0 / p)
    val, _ = integrate.quad(lambda x: math.cos(u * x) * math.exp(-(x**p)), 0.0, 2.5, limit=200)
    return 2.0 * val / norm


def phi_q(u: float, q: float) -> float:
    if u == 0.0:
        return 1.0
    if abs(q - 1.0) < 1e-12:
        return math.cos(u)
    invq = 1.0 / q
    g = special.gamma(invq)
    val, _ = integrate.quad(
        lambda t: math.cos(u * (t ** (1.0 - invq))) * (t ** (invq - 1.0)) * math.exp(-t),
        0.0,
        35.0,
        limit=250,
    )
    return val / g


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28)

    # Panel (a): B_p^n Slicing Landscape on log10(p) from 2 to 1e16
    ps = np.logspace(np.log10(2.1), 16.0, 600)
    gaps_p = []
    for p in ps:
        invp = 1.0 / p
        if invp < 1e-12:
            bh = 1.0 / math.sqrt(2.0)
            b0 = math.sqrt(3.0 / (2.0 * math.pi))
        else:
            g1 = special.gamma(1.0 + invp)
            bh = (2.0 ** (0.5 - invp)) / (2.0 * g1)
            m2 = special.gamma(1.0 + 3.0 * invp) / (3.0 * g1)
            b0 = 1.0 / math.sqrt(2.0 * math.pi * m2)
        gaps_p.append(bh - b0)
    gaps_p = np.array(gaps_p)

    p0 = 26.26503198
    ax1.axvspan(2.0, p0, color="#f8d7da", alpha=0.65, label=r"Fails ($p < p_0 \approx 26.265$, Oleszkiewicz)")
    ax1.axvspan(p0, 100.0, color="#fff3cd", alpha=0.75, label=r"Remaining open gap $(p_0, 100)$")
    ax1.axvspan(100.0, 1e15, color="#cfe2ff", alpha=0.65, label=r"New proved regime $p \geq 100$ ($10^{13}\!\times$ gain)")
    ax1.axvspan(1e15, 2e16, color="#d1e7dd", alpha=0.80, label=r"Prior record $p > 10^{15}$ (Duke 2024)")
    ax1.axhline(0.0, color="#333333", lw=0.9, ls="--")
    ax1.axvline(p0, color="#b02a37", lw=1.2, ls=":")
    ax1.axvline(100.0, color="#0d6efd", lw=1.6, ls="-")
    ax1.axvline(1e15, color="#198754", lw=1.4, ls="--")
    ax1.plot(ps, gaps_p, color="#0b2e59", lw=2.1, label=r"$B_p(\frac{1}{2}) - B_p(0^+)$")
    ax1.set_xscale("log")
    ax1.set_xlim(2.0, 2e16)
    ax1.set_ylim(-0.11, 0.035)
    ax1.set_xlabel(r"Exponent $p$ (log scale)")
    ax1.set_ylabel(r"Two-point vs. Gaussian gap $B_p(\frac{1}{2}) - B_p(0^+)$")
    ax1.set_title(r"(a) $B_p^n$ Cube-Slicing Resilience ($p \geq 100$ vs. $10^{15}$)")
    ax1.annotate(
        r"$13$ orders of magnitude",
        xy=(1e8, -0.052),
        xytext=(1e8, -0.052),
        ha="center",
        va="center",
        fontsize=9.2,
        fontweight="bold",
        color="#084298",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#0d6efd", alpha=0.92),
    )
    ax1.annotate(
        "",
        xy=(100.0, -0.036),
        xytext=(1e15, -0.036),
        arrowprops=dict(arrowstyle="<->", color="#0d6efd", lw=1.5),
    )
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=8.0)
    ax1.grid(True, which="major", alpha=0.22)

    # Panel (b): B_q^n Projection Landscape on log10(q - 1) from 1e-13 to 0.9
    eps = np.logspace(-13.0, np.log10(0.85), 600)
    gaps_q = []
    for e in eps:
        q = 1.0 + e
        invq = 1.0 / q
        g = special.gamma(invq)
        fh = (2.0 ** (0.5 - invq)) / g
        f0 = math.sqrt((2.0 / math.pi) * special.gamma(2.0 - invq) / g)
        gaps_q.append(f0 - fh)
    gaps_q = np.array(gaps_q)

    ax2.axvspan(1e-13, 1e-12, color="#d1e7dd", alpha=0.80, label=r"Prior record $q-1 < 10^{-12}$ (Duke 2024)")
    ax2.axvspan(1e-12, 1e-2, color="#cfe2ff", alpha=0.65, label=r"New proved regime $q-1 \leq 10^{-2}$ ($10^{10}\!\times$ gain)")
    ax2.axvspan(1e-2, 1.0 / 3.0, color="#fff3cd", alpha=0.75, label=r"Remaining open gap $(0.01, \frac{1}{3}]$")
    ax2.axvspan(1.0 / 3.0, 0.9, color="#f8d7da", alpha=0.65, label=r"Fails ($q > \frac{4}{3}$, Barthe–Naor)")
    ax2.axhline(0.0, color="#333333", lw=0.9, ls="--")
    ax2.axvline(1e-12, color="#198754", lw=1.4, ls="--")
    ax2.axvline(1e-2, color="#0d6efd", lw=1.6, ls="-")
    ax2.axvline(1.0 / 3.0, color="#b02a37", lw=1.2, ls=":")
    ax2.plot(eps, gaps_q, color="#0b2e59", lw=2.1, label=r"$F_q(0^+) - F_q(\frac{1}{2})$")
    ax2.set_xscale("log")
    ax2.set_xlim(1e-13, 0.9)
    ax2.set_ylim(-0.07, 0.125)
    ax2.set_xlabel(r"Perturbation $q - 1$ (log scale)")
    ax2.set_ylabel(r"Gaussian vs. two-point gap $F_q(0^+) - F_q(\frac{1}{2})$")
    ax2.set_title(r"(b) $B_q^n$ Projection Resilience ($q \leq 1.01$ vs. $1+10^{-12}$)")
    ax2.annotate(
        r"$10$ orders of magnitude",
        xy=(1e-7, 0.032),
        xytext=(1e-7, 0.032),
        ha="center",
        va="center",
        fontsize=9.2,
        fontweight="bold",
        color="#084298",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#0d6efd", alpha=0.92),
    )
    ax2.annotate(
        "",
        xy=(1e-12, 0.048),
        xytext=(1e-2, 0.048),
        arrowprops=dict(arrowstyle="<->", color="#0d6efd", lw=1.5),
    )
    ax2.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=8.0)
    ax2.grid(True, which="major", alpha=0.22)

    fig.savefig(PAPER_DIR / "fig1_resilience_phase_diagrams.png")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28)

    s_vals = np.linspace(0.015, 0.50, 65)
    # High-cutoff grid for B_p(s) so s=0.5 hits 0.0000 identically for both finite p and p=inf:
    us_p = np.linspace(0.0, 200.0, 10001)
    du_p = us_p[1] - us_p[0]

    styles_p = [
        (27.0, "#d95f02", "--", r"$p = 27$ (near $p_0$)"),
        (50.0, "#7570b3", "-.", r"$p = 50$"),
        (100.0, "#0d6efd", "-", r"$p = 100$ (certified threshold)"),
        (float("inf"), "#1b9e77", ":", r"$p = \infty$ (Ball 1986)"),
    ]
    for p, col, ls, lbl in styles_p:
        g1 = 1.0 if math.isinf(p) else special.gamma(1.0 + 1.0 / p)
        bh = (1.0 / math.sqrt(2.0)) if math.isinf(p) else (2.0 ** (0.5 - 1.0 / p)) / (2.0 * g1)
        if math.isinf(p):
            phis = np.ones_like(us_p)
            phis[1:] = np.abs(np.sin(us_p[1:]) / us_p[1:])
        else:
            # Split Gauss-Legendre at x=1 to resolve the sharp exp(-x^p) cliff cleanly to ~1e-14:
            x0, w0 = np.polynomial.legendre.leggauss(220)
            xs1 = 0.5 * (x0 + 1.0)
            ws1 = 0.5 * w0 * np.exp(-(xs1**p))
            xmax = min(2.2, 40.0 ** (1.0 / p))
            xs2 = 1.0 + 0.5 * (xmax - 1.0) * (x0 + 1.0)
            ws2 = 0.5 * (xmax - 1.0) * w0 * np.exp(-(xs2**p))
            xs = np.concatenate([xs1, xs2])
            ws = np.concatenate([ws1, ws2])
            ws = ws / ws.sum()
            phis = np.abs(np.cos(np.outer(us_p, xs)) @ ws)
        vals = []
        for s in s_vals:
            r = 1.0 / s
            if math.isinf(p):
                avg_sin_r = special.gamma(0.5 * (r + 1.0)) / (math.sqrt(math.pi) * special.gamma(0.5 * r + 1.0))
                tail_p = avg_sin_r / ((r - 1.0) * (200.0 ** (r - 1.0)))
            else:
                tail_p = 0.0
            v = (math.sqrt(r) / math.pi) * (np.trapezoid(phis**r, dx=du_p) + tail_p)
            vals.append(v - bh)
        ax1.plot(s_vals, vals, color=col, ls=ls, lw=2.0, label=lbl)

    ax1.axhline(0.0, color="#222222", lw=0.9, ls="--")
    ax1.set_xlim(0.0, 0.51)
    ax1.set_ylim(-0.044, 0.004)
    ax1.set_xlabel(r"Coordinate weight $s = \theta_i^2 \in (0, \frac{1}{2}]$")
    ax1.set_ylabel(r"$B_p(s) - B_p(\frac{1}{2})$")
    ax1.set_title(r"(a) Ball-Hölder Valley Driven by $\kappa_4(X^{(p)}) < -1$")
    ax1.legend(loc="upper center", frameon=True, framealpha=0.94, fontsize=8.4)
    ax1.grid(True, alpha=0.25)

    # High-cutoff grid for F_q(s) starting at u0=0.01 with exact analytic [0, u0] + [U, inf) tails:
    u0_q = 0.01
    us_q = np.linspace(u0_q, 120.0, 12000)
    du_q = us_q[1] - us_q[0]
    styles_q = [
        (1.0, "#1b9e77", ":", r"$q = 1$ (Szarek / Haagerup)"),
        (1.01, "#0d6efd", "-", r"$q = 1.01$ (certified threshold)"),
        (1.15, "#7570b3", "-.", r"$q = 1.15$"),
        (4.0 / 3.0, "#d95f02", "--", r"$q = 4/3$ (exact crossing $q_0$)"),
    ]
    for q, col, ls, lbl in styles_q:
        fh = (1.0 / math.sqrt(2.0)) if abs(q - 1.0) < 1e-12 else (2.0 ** (0.5 - 1.0 / q)) / special.gamma(1.0 / q)
        if abs(q - 1.0) < 1e-12:
            phis = np.abs(np.cos(us_q))
            m2q = 1.0
        else:
            m2q = special.gamma(2.0 - 1.0 / q) / special.gamma(1.0 / q)
            # Composite Gauss-Legendre on [0, 2] and [2, 25], normalized so phi_q(0) = 1 identically:
            x0, w0 = np.polynomial.legendre.leggauss(220)
            xs1 = 1.0 * (x0 + 1.0)
            ws1 = 1.0 * w0 * np.exp(-(xs1**q))
            xs2 = 2.0 + 11.5 * (x0 + 1.0)
            ws2 = 11.5 * w0 * np.exp(-(xs2**q))
            xs = np.concatenate([xs1, xs2])
            ws = np.concatenate([ws1, ws2])
            ws = ws / ws.sum()
            phis = np.abs(np.cos(np.outer(us_q, xs ** (q - 1.0))) @ ws)
        vals = []
        for s in s_vals:
            r = 1.0 / s
            head_q = 0.5 * r * m2q * u0_q
            if abs(q - 1.0) < 1e-12:
                avg_cos_r = special.gamma(0.5 * (r + 1.0)) / (math.sqrt(math.pi) * special.gamma(0.5 * r + 1.0))
                tail_q = (1.0 - avg_cos_r) / 120.0
            else:
                tail_q = 1.0 / 120.0
            v = (2.0 / (math.pi * math.sqrt(r))) * (head_q + np.trapezoid((1.0 - phis**r) / (us_q**2), dx=du_q) + tail_q)
            vals.append(v - fh)
        ax2.plot(s_vals, vals, color=col, ls=ls, lw=2.0, label=lbl)

    ax2.axhline(0.0, color="#222222", lw=0.9, ls="--")
    ax2.set_xlim(0.0, 0.51)
    ax2.set_ylim(-0.005, 0.098)
    ax2.set_xlabel(r"Coordinate weight $s = \theta_i^2 \in (0, \frac{1}{2}]$")
    ax2.set_ylabel(r"$F_q(s) - F_q(\frac{1}{2})$")
    ax2.set_title(r"(b) Dual Haagerup Excess Driven by $\kappa_4(W^{(q)}) < -1.6$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.4)
    ax2.grid(True, alpha=0.25)

    fig.savefig(PAPER_DIR / "fig2_valley_and_duality.png")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28)

    # Panel (a): Uniform-in-p Fourier sandwich on [0, 8] for p >= 100
    us = np.linspace(0.001, 8.0, 600)
    g1 = special.gamma(1.01)
    e_abs = (1.0 - 2.0 / math.e) + g1 - 2.0 * special.gammainc(1.01, 1.0) * g1
    eps_p = e_abs / g1
    m2 = special.gamma(1.03) / (3.0 * g1)
    ph100 = np.array([abs(phi_p(float(u), 100.0)) for u in us])
    sinc_g = np.abs(np.sin(us) / (us * g1))
    ub_env = np.minimum(1.0, np.minimum(sinc_g + eps_p, 1.0 / (us * g1)))
    lb_env = np.maximum(0.0, sinc_g - eps_p)
    gauss = np.exp(-0.5 * m2 * us * us)

    ax1.fill_between(us, lb_env, ub_env, color="#cfe2ff", alpha=0.75, label=r"Uniform corridor $|\mathrm{sinc}(u)/\Gamma| \pm \varepsilon_{100}$")
    ax1.plot(us, ph100, color="#0b2e59", lw=2.0, label=r"Exact $|\varphi_{100}(u)|$")
    ax1.plot(us[us <= 3.2], gauss[us <= 3.2], color="#b02a37", lw=2.0, ls="--", label=r"Gaussian cap $e^{-m_2 u^2 / 2}$ ($u \leq 16/5$)")
    ax1.plot(us[us >= 1.1], 1.0 / (us[us >= 1.1] * g1), color="#198754", lw=1.6, ls=":", label=r"Exp(1) sine decay $1/(u\Gamma(1+1/p))$")
    ax1.axvline(3.2, color="#b02a37", lw=1.0, ls=":")
    ax1.set_xlim(0.0, 8.0)
    ax1.set_ylim(0.0, 1.05)
    ax1.set_xlabel(r"Frequency $u$")
    ax1.set_ylabel(r"Modulus $|\varphi_p(u)|$")
    ax1.set_title(r"(a) Certified Uniform-in-$p$ Fourier Envelopes ($p \geq 100$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=8.3)
    ax1.grid(True, alpha=0.25)

    # Panel (b): Exact Case 2c Concavity Curvature (y - x) / ((a-1) x^2) >= 1
    fracs = np.linspace(0.005, 0.995, 300)
    for a, col, ls, lbl in [
        (50.0, "#0d6efd", "-", r"$a = 50$ ($p = 100$)"),
        (50.5, "#198754", "--", r"$a = 50.5$ ($q = 1.01, q' = 101$)"),
        (100.0, "#7570b3", "-.", r"$a = 100$ ($p = 200$)"),
        (500.0, "#d95f02", ":", r"$a = 500$ ($p = 1000$)"),
    ]:
        x_max = 2.0 ** (1.0 / a) - 1.0
        ratios = []
        for f in fracs:
            x = f * x_max
            w = (1.0 + x) ** a - 1.0
            y = 1.0 - (1.0 - w) ** (1.0 / a)
            ratios.append((y - x) / ((a - 1.0) * x * x))
        ax2.plot(fracs, ratios, color=col, ls=ls, lw=2.0, label=lbl)

    ax2.axhline(1.0, color="#b02a37", lw=1.5, ls="--", label=r"Universal lower bound $(y - x)/((a-1)x^2) \geq 1$")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.85, 3.5)
    ax2.set_xlabel(r"Normalized strip position $x / x_{\max}(a) \in (0, 1)$")
    ax2.set_ylabel(r"Curvature ratio $(y - x) / ((a - 1) x^2)$")
    ax2.set_title(r"(b) Universal Non-Asymptotic Case 2c Concavity Curvature")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=8.3)
    ax2.grid(True, alpha=0.25)

    fig.savefig(PAPER_DIR / "fig3_case2c_and_envelopes.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES_OK: fig1, fig2, fig3 generated in paper/")
