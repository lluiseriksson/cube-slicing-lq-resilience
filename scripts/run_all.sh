#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1

echo "=== Layer 1: AST-Pure Zero-Float Continuous Rational Verification (C01-C11) ==="
python3 scripts/verify_zero_float.py

echo "=== Layer 2: Constructive Init-Only Lean 4.36.0 Formalization & Axiom Audit ==="
(cd lean && lean -DwarningAsError=true -o CubeSlicingLqResilience.olean CubeSlicingLqResilience.lean && LEAN_PATH=. lean AuditAxioms.lean)

echo "=== Layer 3: Adversarial Pytest Suite & Figures ==="
pytest -q tests/test_adversarial.py
python3 scripts/make_figures.py

echo "=== Layer 4: LaTeX PDF Build ==="
bash scripts/build_pdf.sh

echo "ALL_LAYERS_PASS"
