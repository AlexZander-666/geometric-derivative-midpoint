#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

tex=${PDFLATEX:-}
if [[ -z $tex ]]; then
  tex=$(command -v pdflatex || true)
fi
if [[ -z $tex ]]; then
  tex="$HOME/.cache/spark-math-research/texlive/2026/bin/aarch64-linux/pdflatex"
fi
tex="$(realpath -s -- "$tex")"
if [[ ! -x $tex ]]; then
  printf 'Set PDFLATEX to an executable pdfLaTeX installation.\n' >&2
  exit 1
fi
printf 'TeX executable %s\n' "$tex"
"$tex" --version | sed -n '1,2p'

export SOURCE_DATE_EPOCH=1795737600 FORCE_SOURCE_DATE=1
scratch=$(mktemp -d "$(pwd)/.reproduce.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

for run in first second; do
  build="$scratch/$run"
  mkdir -- "$build"
  cp -- main.tex "$build/"
  (
    cd -- "$build"
    for pass in 1 2; do
      if ! "$tex" -halt-on-error -file-line-error -interaction=nonstopmode main.tex \
          > "pass$pass.log" 2>&1; then
        cat "pass$pass.log" >&2
        exit 1
      fi
      printf '%s pass %s exited 0\n' "$run" "$pass"
    done
    if grep -En 'Overfull|Underfull|Warning|undefined reference|undefined citations' main.log; then
      exit 1
    fi
    printf '%s final log has no layout or reference diagnostics\n' "$run"
  )
done

cmp -- "$scratch/first/main.pdf" "$scratch/second/main.pdf"
printf 'The independent builds produced byte-identical PDFs.\n'
cp -- "$scratch/first/main.pdf" main.pdf
pdfinfo main.pdf | sed -n '/^Pages:/p; /^Page size:/p; /^PDF version:/p'
sha256sum main.tex main.pdf
