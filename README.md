# The derivative remainder for geometric polynomials in arXiv:2602.15718v2

Bowen Zuo · East China University of Science and Technology

At the midpoint `t = −1/2`, the normalized derivative error in Theorem 5 of Bello-Hernández, Benito, Ciaurri and Fernández, multiplied by `n`, is strictly below −2 for every positive multiple of four and tends to −2 along that subsequence. The note derives the exact odd-integer tail and a two-term derivative expansion conditional on the value estimate in Theorem 4. The fixed-interior mean-square result is proved analytically. [Manuscript (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Original preprint, v2](https://arxiv.org/abs/2602.15718v2)

The midpoint evaluation in terms of Bernoulli numbers is a known identity. Boyadzhiev gives the direct equality in equation (3.10) on page 1403. ChatGPT assisted with derivation, checking and formalization as described in the paper. [Boyadzhiev (2014)](https://doi.org/10.12988/ijma.2014.45126)

## Reproduction

Run these commands from the repository root. The Python check constructs the Stirling rows and uses rational bounds for π to verify the 32 cases from 4 through 128 in steps of four.

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
(cd formal && sha256sum -c SHA256SUMS)
```

The nine Lean modules cover the exact midpoint identity, strict inequality, subsequential limit, negation of the printed moving-window estimate, and the repair under its stated value-estimate hypothesis. [Locked build and replay instructions](formal/REPRODUCE.md) · [Kernel and axiom audit](receipts/geometric-derivative-strict-audit.log)

To rebuild the manuscript, run `bash paper/reproduce.sh` with TeX Live 2026 and Poppler installed. Set `PDFLATEX` to the desired pdfLaTeX executable if needed.

## Version

Version 1.0.0 distributes the 27 November manuscript byte for byte, including the original “Internal review copy” date line. This repository supplies a manifest for the distributed files. The reviewed PDF has SHA-256 `2a8aad4319a90bbea76beefa426050c169038757f986a9cea6c4cd64a790d861`. [Manuscript and software rights](LICENSE-SCOPE.md)

## Fixed-interior formal supplement

The original section 4 mean-square formula now has a Lean proof for each fixed point in the open interval, together with a classification of the specific pole-subtracted analytic germ over all real parameters. [Statements, endpoint conventions and source correspondence](paper/interior-verification.md)
