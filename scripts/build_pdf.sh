#!/usr/bin/env bash
set -euo pipefail
cd paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex > /dev/null
pdflatex -interaction=nonstopmode -halt-on-error paper.tex > /dev/null
echo "OVERFULL=$(grep -c 'Overfull' paper.log || true)"
echo "WARNINGS=$(grep -cE 'LaTeX Warning|Undefined reference|multiply-defined' paper.log || true)"
sha256sum paper.pdf
