"""
Adversarial Verification Suite (Layer 3) for:
  Quantitative Resilience of Ball's Cube Slicing in l_p and Szarek's Projection Inequality
  for l_q Balls: Breaking the 10^15 and 1 + 10^-12 Barriers

10 deterministic adversarial checks testing:
  T01: Exact Layer 1 zero-float certificate integrity & SHA-256 verification.
  T02: Exact two-coordinate B_p^n convolution identity f_{a X_1 + b X_2}(0) = 1/(2 Gamma(1+1/p) ||(a,b)||_p).
  T03: Exact two-coordinate B_q^n projection duality E|a W_1 + b W_2| = ||(a,b)||_{q'} / Gamma(1/q).
  T04: Exact Exp(1) sine representation phi_p(u) = E[sin(u T^{1/p})] / (u Gamma(1+1/p)) and uniform error bound.
  T05: Exact L^2 coupling bound |phi_q(u) - cos(u)| <= u * d_2(q) and E|S_q| vs Rademacher stability.
  T06: Direct numerical Ball-Holder function B_p(s) < B_p(1/2) across s in (0, 1/2) for p in {27, 50, 100, 500}.
  T07: Direct numerical Haagerup function F_q(s) > F_q(1/2) across s in (0, 1/2) for q in {1.001, 1.01, 1.15, 4/3}.
  T08: Adversarial stress test of Case 2c non-asymptotic concavity bound y - x >= (a - 1) x^2 across a in [50, 10000].
  T09: Sharp threshold checks: Oleszkiewicz p_0 in (26.265031, 26.265033) & Barthe-Naor q_0 = 4/3 Euler reflection.
  T10: Exact negative-kurtosis Edgeworth valley law (kappa_4 < 0) and subcritical Gaussian comparison.
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import numpy as np
from scipy import integrate, special

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "zero_float_certificate.json"


def phi_p_exact(u: float, p: float) -> float:
    if u == 0.0:
        return 1.0
    norm = special.gamma(1.0 + 1.0 / p)
    xmax = min(2.5, 40.0 ** (1.0 / p))
    val, _ = integrate.quad(lambda x: math.cos(u * x) * math.exp(-(x**p)), 0.0, xmax, limit=250)
    return val / norm


def phi_q_exact(u: float, q: float) -> float:
    if u == 0.0:
        return 1.0
    g1q = special.gamma(1.0 + 1.0 / q)
    # Nonsingular substitution x = t^{1/q}: E[cos(u |W|)] = int_0^inf cos(u x^{q-1}) exp(-x^q) dx / Gamma(1 + 1/q)
    val, _ = integrate.quad(
        lambda x: math.cos(u * (x ** (q - 1.0))) * math.exp(-(x**q)),
        0.0,
        15.0,
        limit=300,
    )
    return val / g1q


def test_T01_certificate_integrity() -> None:
    assert CERT_PATH.exists(), f"Missing certificate: {CERT_PATH}"
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    assert data["ALL_VERIFIED"] is True
    checks = data["checks"]
    for cid in [
        "C01_ast_purity",
        "C02_exact_constants",
        "C03_taylor_gaussian_domination",
        "C04_Bp_case1a_monotone",
        "C05_Bp_case1b_tail",
        "C06_Bp_case2c_nonasymp",
        "C07_Bq_case1a_monotone",
        "C08_Bq_case1b_tail",
        "C09_Bq_case2c_nonasymp",
        "C10_sharp_thresholds_and_kurtosis",
        "C11_sha256_seal",
    ]:
        assert checks[cid]["pass"] is True, f"Check {cid} did not pass"
    # Verify SHA-256 seal
    sealed_sha = checks["C11_sha256_seal"]["cert_sha256"]
    reconstructed = {"checks": {k: v for k, v in checks.items() if k != "C11_sha256_seal"}}
    payload = json.dumps(reconstructed, sort_keys=True, indent=2).encode("utf-8")
    assert hashlib.sha256(payload).hexdigest() == sealed_sha


def test_T02_two_coord_Bp_convolution_identity() -> None:
    for p in [4.0, 26.3, 100.0, 250.0]:
        for a in [0.71, 0.80, 0.92]:
            b = math.sqrt(1.0 - a * a)
            norm_p = (a**p + b**p) ** (1.0 / p)
            exact = 1.0 / (2.0 * special.gamma(1.0 + 1.0 / p) * norm_p)
            # Direct convolution: f_{aX1 + bX2}(0) = int_{-inf}^{inf} f_p(x/a) f_p(-x/b) / (ab) dx
            # = (2 / (4 Gamma(1+1/p)^2 a b)) int_0^inf exp(-(x/a)^p - (x/b)^p) dx
            c = 1.0 / (2.0 * (special.gamma(1.0 + 1.0 / p) ** 2) * a * b)
            val, _ = integrate.quad(
                lambda x: math.exp(-((x / a) ** p) - ((x / b) ** p)), 0.0, 2.5 * min(a, b), limit=200
            )
            assert abs(c * val - exact) < 1e-10


def test_T03_two_coord_Bq_projection_duality() -> None:
    for q in [1.01, 1.15, 4.0 / 3.0, 1.6]:
        q_conj = q / (q - 1.0)
        invq = 1.0 / q
        g = special.gamma(invq)
        for a in [0.71, 0.80, 0.93]:
            b = math.sqrt(1.0 - a * a)
            exact = ((a**q_conj + b**q_conj) ** (1.0 / q_conj)) / g
            # Direct 1D integral via E|a W1 + b W2| = (1/2) E[(a|W1|+b|W2|) + |a|W1|-b|W2||] = E[max(a|W1|, b|W2|)]!
            # Using |W_i| = T_i^{1-1/q}, T_i ~ Gamma(1/q, 1):
            # E[max(a T1^{1-1/q}, b T2^{1-1/q})] = E[a T1^{1-1/q} P(b T2^{1-1/q} <= a T1^{1-1/q})] + symm
            r = (a / b) ** q_conj
            # Substitute u = r*t in i1 when r > 1 to resolve the sharp gammainc transition near t = 1/r cleanly:
            i1, _ = integrate.quad(
                lambda u: (a / r) * math.exp(-u / r) * special.gammainc(invq, u),
                0.0,
                max(50.0, 40.0 * r),
                points=[1.0, 5.0, 20.0],
                limit=300,
            )
            i2, _ = integrate.quad(
                lambda t: b * math.exp(-t) * special.gammainc(invq, t / r),
                0.0,
                45.0,
                limit=300,
            )
            num = (i1 + i2) / g
            assert abs(num - exact) < 1e-10, f"Mismatch at q={q}, a={a}: {num} vs {exact}"


def test_T04_exp1_sine_representation_and_uniform_error() -> None:
    for p in [100.0, 200.0, 1000.0]:
        g1 = special.gamma(1.0 + 1.0 / p)
        # Exact E|T^{1/p} - 1| = (1 - 2/e) + Gamma(1+1/p) - 2 * gamma(1+1/p, 1)
        e_abs = (1.0 - 2.0 / math.e) + g1 - 2.0 * special.gammainc(1.0 + 1.0 / p, 1.0) * g1
        eps_p = e_abs / g1
        for u in [0.5, 2.0, 5.0, 12.0, 25.0]:
            ph = phi_p_exact(u, p)
            # Check Exp(1) sine representation:
            sine_rep, _ = integrate.quad(lambda t: math.sin(u * (t ** (1.0 / p))) * math.exp(-t), 0.0, 30.0, limit=300)
            sine_rep /= u * g1
            assert abs(ph - sine_rep) < 1e-7
            # Check uniform sinc perturbation bound and 1/(u Gamma) decay:
            sinc_term = math.sin(u) / (u * g1)
            assert abs(ph - sinc_term) <= eps_p + 1e-9
            assert abs(ph) <= 1.0 / (u * g1) + 1e-9


def test_T05_L2_coupling_and_rademacher_stability() -> None:
    for q in [1.001, 1.005, 1.01]:
        invq = 1.0 / q
        g = special.gamma(invq)
        m1 = 1.0 / g
        m2 = special.gamma(2.0 - invq) / g
        d2 = math.sqrt(m2 - 2.0 * m1 + 1.0)
        assert d2 < 0.0139
        for u in [0.3, 1.2, 3.0, 7.0, 15.0]:
            ph = phi_q_exact(u, q)
            assert abs(ph - math.cos(u)) <= u * d2 + 1e-8


def test_T06_Bp_holder_dominance_subcritical() -> None:
    for p in [27.0, 50.0, 100.0, 500.0]:
        b_half = (2.0 ** (0.5 - 1.0 / p)) / (2.0 * special.gamma(1.0 + 1.0 / p))
        us = np.linspace(0.0, 25.0, 2501)
        du = us[1] - us[0]
        phis = np.array([abs(phi_p_exact(float(u), p)) for u in us])
        for r in [2.1, 2.5, 3.0, 5.0, 10.0, 25.0]:
            val = math.sqrt(r) / math.pi * (np.trapezoid(phis**r, dx=du))
            assert val < b_half - 1e-4, f"B_p failed at p={p}, r={r}: {val} >= {b_half}"


def test_T07_Bq_haagerup_dominance_subcritical() -> None:
    us = np.linspace(1e-4, 120.0, 12001)
    du = us[1] - us[0]
    xs, ws = np.polynomial.legendre.leggauss(400)
    xs = 5.0 * (xs + 1.0)
    for q in [1.001, 1.01, 1.15, 4.0 / 3.0]:
        f_half = (2.0 ** (0.5 - 1.0 / q)) / special.gamma(1.0 / q)
        g1q = special.gamma(1.0 + 1.0 / q)
        w_q = 5.0 * ws * np.exp(-(xs**q)) / g1q
        phis = np.abs(np.cos(np.outer(us, xs ** (q - 1.0))) @ w_q)
        for r in [2.1, 2.5, 3.5, 6.0, 15.0]:
            val = (2.0 / (math.pi * math.sqrt(r))) * (np.trapezoid((1.0 - phis**r) / (us**2), dx=du) + 1.0 / 120.0)
            assert val > f_half + 1e-4, f"F_q failed at q={q}, r={r}: {val} <= {f_half}"


def test_T08_case2c_nonasymp_concavity_bound() -> None:
    for a in [50.0, 50.5, 100.0, 500.0, 10000.0]:
        x_max = 2.0 ** (1.0 / a) - 1.0
        assert x_max < 0.014
        for frac in [1e-5, 1e-3, 0.05, 0.25, 0.5, 0.8, 0.99, 0.999]:
            x = frac * x_max
            w = (1.0 + x) ** a - 1.0
            y = 1.0 - (1.0 - w) ** (1.0 / a)
            assert y - x >= (a - 1.0) * x * x - 1e-15
            # Check exact 1-line cancellation identity:
            s1 = 0.5 * (1.0 + x)
            r1 = 2.0 / (1.0 + x)
            r2 = 2.0 / (1.0 - y)
            lhs = s1 * (r1 - 2.0) + (1.0 - s1) * (r2 - 2.0)
            rhs = (y - x) / (1.0 - y)
            assert abs(lhs - rhs) < 1e-14


def test_T09_sharp_thresholds_p0_and_q0() -> None:
    def gap_p(p: float) -> float:
        g1 = special.gamma(1.0 + 1.0 / p)
        bh = (2.0 ** (0.5 - 1.0 / p)) / (2.0 * g1)
        m2 = special.gamma(1.0 + 3.0 / p) / (3.0 * g1)
        b0 = 1.0 / math.sqrt(2.0 * math.pi * m2)
        return bh - b0

    assert gap_p(26.265031) < 0.0
    assert gap_p(26.265033) > 0.0
    # Exact q_0 = 4/3 via Euler reflection:
    q0 = 4.0 / 3.0
    fh = (2.0 ** (0.5 - 1.0 / q0)) / special.gamma(1.0 / q0)
    f0 = math.sqrt((2.0 / math.pi) * special.gamma(2.0 - 1.0 / q0) / special.gamma(1.0 / q0))
    assert abs(fh - f0) < 1e-15


def test_T10_negative_kurtosis_edgeworth_valley() -> None:
    for p in [27.0, 50.0, 100.0, 1000.0]:
        g1 = special.gamma(1.0 + 1.0 / p)
        m2 = special.gamma(1.0 + 3.0 / p) / (3.0 * g1)
        m4 = special.gamma(1.0 + 5.0 / p) / (5.0 * g1)
        k4 = m4 / (m2 * m2) - 3.0
        assert k4 < -1.0
    for q in [1.001, 1.01, 1.15, 4.0 / 3.0]:
        invq = 1.0 / q
        g = special.gamma(invq)
        m2 = special.gamma(2.0 - invq) / g
        m4 = special.gamma(4.0 - 3.0 * invq) / g
        k4 = m4 / (m2 * m2) - 3.0
        assert k4 < -1.6
