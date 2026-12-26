# Exact Zero Detection and Compact Arithmetic Realizations for the Riemann Xi Function

**Leonard van Hemert · Mathematical preprint · Version 1.0.0 · 11 October 2026**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23295277.svg)](https://doi.org/10.5281/zenodo.23295277)

[Read the paper](paper/paper.pdf) · [Version 1.0.0 release](https://github.com/LeonardSEO/riemann-xi-zero-detection/releases/tag/v1.0.0) · [LaTeX source](paper/paper.tex) · [Citation metadata](CITATION.cff)

This paper proves zero-detection and arithmetic-realization theorems for the Riemann xi function. It gives exact domain and multiplicity statements, quantitative costs for finite completion, and explicit lower bounds forced by an individual hypothetical off-line zero.

## November 2026 addendum and Lean verification

The October preprint proved that an off-line zero forces growth of the fixed-band Möbius energy. It left the matching upper bound open. In November, Alpöge and Claude released their proof of RH. Their argument supplies the prime-power estimate used in the addendum. [Author’s announcement](https://alpo.ge/remark.pdf) · [Rubinstein’s full exposition, v2](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf) · [Rubinstein’s 61-page outline of the shortened proof](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf) · [Banks, expository account (arXiv:2612.09198)](https://arxiv.org/abs/2612.09198)

The 24 November addendum transfers that external estimate to the October observable without assuming RH. Fix $0<a<b<1/2$. If the smoothed prime-power sum satisfies $G(x)\le x^{1/2+a}$ throughout $[Z,Z^{3/2}]$ for arbitrarily large $Z$, then the fixed-band energy satisfies $\mathcal E_h(Y)\ll_{a,b,q,H,h}Y^{2b}$ for **every** $Y\ge2$. Applying this at arbitrarily small exponents gives the subpolynomial upper bound required by the October detector. [Addendum PDF](paper/addendum.pdf) · [LaTeX source](paper/addendum.tex)

Lean 4.33.1 checks the Mellin identity for the finite Möbius sum, the vertical growth of 1/ζ from a zero-free half-plane, and the assembled transfer `energy_le_of_zeroFree`. Two analytic inputs of that transfer are still hypotheses: the theta multiplier identity behind (FB2)–(FB3) and the contour shift for the concrete source. The zero-free half-plane is the imported Alpöge–Claude input. [Lean declarations, hypotheses and build instructions](lean/README.md)

## Short account

[The short note (4 pages, PDF)](paper/short.pdf) · [LaTeX source](paper/short.tex). It condenses the fixed-band route into a short note: the setup, the Mellin identity, the detection theorem (FB6), the transfer from the addendum and the Lean status. It states which part is imported from Alpöge–Claude.

## Principal results

| Result | Precise scope |
|---|---|
| **Exact negative index** | The exhausted negative index of the complete semilocal Weil form is $2K_+$, where $K_+$ counts distinct off-line mirror pairs at positive height. The statement includes infinitely many pairs and arbitrary zero orders. |
| **Local index with moment constraints** | The genuinely logistic-smoothed form attains the same index on every nonempty bounded open interval, after any fixed finite family of real exponential moment and jet conditions. Increasing moment depth has an explicit cost. |
| **Compact arithmetic realization** | On the actual complete closed arithmetic range, a compact injective operator with dense range has the explicitly identified xi-zero spectrum. Every nonzero eigenvalue is semisimple with a two-dimensional eigenspace. Selfadjointness is not assumed or proved. |
| **Fractional complete arithmetic** | The full family retains the gamma term, both pole terms and every prime power. Its factorial Dirichlet–Hankel block is positive; its pool-null interaction retains the exact exceptional-zero index at every finite smoothing parameter. |
| **Fixed-band individual detection** | For a compact nonzero input, every nonempty fixed Fourier band retains every zero pole and its original multiplicity. A zero of displacement $\delta>0$ and order $m$ forces cumulative source energy on the limsup scale $Y^{2\delta}(\log Y)^{2m-2}$, with an explicit positive constant. |
| **Paid finite gamma transfer** | A single integer cap, independent of the input, simultaneously controls the unweighted and logarithmic Möbius fields on the full weighted space. At the stated cubic cap scale, the absolute energy error is $o(1)$ for the allowed growing input families. The exact primitive-sector remainder is also proved. |

The full statements, hypotheses and proofs are in [the manuscript](paper/paper.tex). The introduction identifies the principal theorems and the conclusions specify the remaining global obligations.

## Read and download

The [PDF](paper/paper.pdf) is a standalone 208-page manuscript. The tagged release provides:

- `riemann-xi-zero-detection-v1.0.0-paper.pdf` — compiled manuscript;
- `riemann-xi-zero-detection-v1.0.0-latex-source.tar.gz` — standalone LaTeX source;
- `riemann-xi-zero-detection-v1.0.0-certificates.tar.gz` — finite certificate programs, frozen outputs and reproduction instructions;
- `riemann-xi-zero-detection-v1.0.0-source.tar.gz` — complete publication source package;
- `SHA256SUMS` — checksums of the four release assets.

Version **1.0.0** is archived on Zenodo as a **Preprint**: [DOI 10.5281/zenodo.23295277](https://doi.org/10.5281/zenodo.23295277). The [published record](https://zenodo.org/records/23295277) contains the complete GitHub version archive, including the paper and computational evidence.

The all-versions DOI is [10.5281/zenodo.23295276](https://doi.org/10.5281/zenodo.23295276). Use the version DOI above to cite this frozen release.

## Repository contents

```text
paper/                   October manuscript and November addendum, with sources and PDFs
lean/                    Lean project for the fixed-band energy addendum
certificates/            Used finite programs and frozen evidence
scripts/                 Deterministic release packaging
CITATION.cff             Machine-readable preferred preprint citation
.zenodo.json             Zenodo preprint metadata
REPRODUCIBILITY.md        Compilation, hashes and certificate replay
PROVENANCE.md            Source versions and verification scope
SHA256SUMS               Checksums of the publication files
NOTICE                   Rights and upstream license exception
```

The general analytic theorems require no numerical certificate. The numerical material concerns finite positivity cores, approximating theta heads and finite operator models. Each item has its own scope in [the certificate index](certificates/README.md). These computations do not certify an off-line zeta zero or settle RH.

## Reproduce this version

The checksum manifest covers the October release, including its README. Run the following command in a checkout of the `v1.0.0` tag to verify those files.

```sh
shasum -a 256 -c SHA256SUMS
```

Compile the source using an existing LaTeX installation, for example Tectonic:

```sh
cd paper
tectonic paper.tex
```

Rebuild the deterministic source archives and their asset checksums with:

```sh
python3 scripts/build_release_artifacts.py
```

Certificate replay uses Python's standard library or `python-flint==0.9.0`, as specified in [REPRODUCIBILITY.md](REPRODUCIBILITY.md). The release builder verifies the archived file names and bytes. A file hash or successful compilation is not a mathematical proof check.

## Verification and research scope

The paper contains complete proofs with explicit hypotheses. The principal established proof ranges have internal reconstruction records. The latest fixed-band and joint gamma arguments were reconstructed for their used scope during manuscript integration; a separate independent audit of the entire new range is not claimed.

Proof, originality and external review are distinct. A result-specific priority assessment has not been completed. The October manuscript reports neither journal acceptance nor external endorsement. The “Proof and reproducibility scope” paragraph in the conclusions gives the mathematical control limits in one place.

## Related papers

Version-specific foundations and computational sources are cited in the manuscript:

- [Finite Positivity Certificates and a Cross-Endpoint Obstruction for a Riemann Xi-Defect Kernel — v0.2.1](https://github.com/LeonardSEO/certified-riemann-xi-positivity/releases/tag/v0.2.1)
- [Reflected-Packet Weil Kernels — v1.0.0](https://github.com/LeonardSEO/reflected-packet-growth-criteria/releases/tag/v1.0.0)
- [Reflected-Packet Interactions in the Semilocal Weil Form — v1.0.0](https://github.com/LeonardSEO/semilocal-reflected-packet-oscillation/releases/tag/v1.0.0)
- [Smoothed Positive Kernels for Finite Zeta Spectral Triples — v1.0.0](https://github.com/LeonardSEO/smoothed-zeta-spectral-kernels/releases/tag/v1.0.0)
- [Fixed-Parameter Spectral Approximation and Smoothed Relative Traces — v1.0.0](https://github.com/LeonardSEO/semilocal-zeta-operator-theory/releases/tag/v1.0.0)

## Citation and rights

Use [CITATION.cff](CITATION.cff), which selects the mathematical preprint as the preferred citation.

> van Hemert, Leonard. (2026). *Exact Zero Detection and Compact Arithmetic Realizations for the Riemann Xi Function* (Version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.23295277

```bibtex
@misc{vanHemert2026XiZeroDetection,
  author    = {van Hemert, Leonard},
  title     = {Exact Zero Detection and Compact Arithmetic Realizations
               for the Riemann Xi Function},
  year      = {2026},
  publisher = {Zenodo},
  version   = {1.0.0},
  doi       = {10.5281/zenodo.23295277},
  url       = {https://doi.org/10.5281/zenodo.23295277}
}
```

Copyright © 2026 Leonard van Hemert. Rights are described in [NOTICE](NOTICE). The upstream Xi-moment program retains its accompanying AGPL-3.0 license; public availability does not grant a new license for the manuscript.
