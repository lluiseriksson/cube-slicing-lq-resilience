# Quantitative Resilience of Ball's Cube Slicing in $\ell_p$ and Szarek's Projection Inequality for $\ell_q$ Balls

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Lluis Eriksson  
**Headline Results:**
1. **Theorem 1.1 ($B_p^n$ Cube-Slicing Resilience):** For **every real $p \ge 100$** and every dimension $n \ge 2$, the hyperplane $(1, 1, 0, \dots, 0)^\perp$ maximizes the $(n-1)$-dimensional volume of central sections of the $\ell_p$ unit ball $B_p^n$ — improving the Eskenazis–Nayar–Tkocz (*Duke Math. J.* 173 (2024), 3377–3412) threshold $p > 10^{15}$ by **13 full orders of magnitude** (within a factor $< 3.81$ of Oleszkiewicz's sharp universal barrier $p_0 = 26.2650319766\dots$).
2. **Theorem 1.2 ($B_q^n$ Projection Resilience):** For **every real $1 \le q \le \frac{101}{100} = 1.01$** and every dimension $n \ge 2$, the hyperplane $(1, 1, 0, \dots, 0)^\perp$ minimizes the $(n-1)$-dimensional volume of orthogonal projections of the $\ell_q$ unit ball $B_q^n$ — improving the Eskenazis–Nayar–Tkocz (*Duke Math. J.* 2024) threshold $1 < q < 1 + 10^{-12}$ by **10 full orders of magnitude** toward Barthe–Naor's sharp universal barrier $q_0 = \frac{4}{3}$.
3. **Theorem 1.3 (Exact Two-Coordinate Conjugate Duality & $\mathrm{Exp}(1)$ Sine Representation):** Exact duality $f_{a X_1^{(p)} + b X_2^{(p)}}(0) = \frac{1}{2\Gamma(1+1/p)\|(a,b)\|_p}$ and $\mathbb{E}|a W_1^{(q)} + b W_2^{(q)}| = \frac{\|(a,b)\|_{q'}}{\Gamma(1/q)}$, together with the $\mathrm{Exp}(1)$ sine representation $\varphi_p(u) = \frac{1}{u\Gamma(1+1/p)}\mathbb{E}[\sin(u T^{1/p})]$ eliminating the $\log p$ barrier.
4. **Theorem 1.4 (Universal Non-Asymptotic Concavity Curvature):** For all real $a \ge 2$ and $(1+x)^a + (1-y)^a = 2$ ($x > 0$), $y - x \ge (a-1)x^2$, unifying Case 2c of both theorems into a single $x^2$-factored inequality.

## Verification Architecture

- **Layer 1 (`scripts/verify_zero_float.py`):** AST-pure zero-float exact-$\mathbb{Q}$ continuous interval certification (`C01`–`C11`, zero float literals, zero `/`, zero `**`, zero floating-point imports), emitting `certificates/zero_float_certificate.json` with SHA-256 seal.
- **Layer 2 (`lean/CubeSlicingLqResilience.lean`, `lean/AuditAxioms.lean`):** Constructive `Init`-only Lean 4.36.0 formalization compiled with `-DwarningAsError=true` (`0 sorry`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
- **Layer 3 (`tests/test_adversarial.py`, `scripts/make_figures.py`):** 10 independent adversarial `pytest` checks + 3 publication-grade 300-DPI STIX figures.
- **Layer 4 (`paper/paper.tex`, `paper/paper.pdf`):** Complete self-contained LaTeX manuscript (`0` overfull boxes, `0` warnings).

## Reproducing All Checks

```bash
bash scripts/run_all.sh
```
