# Lean checks for the fixed-band energy addendum

These modules accompany the [24 November addendum](../paper/addendum.pdf). The project pins Lean 4.33.1 and the Mathlib revision used in the [Alpöge proof mirror](https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0). The declarations below use Mathlib and do not invoke RH.

The full 265-page explanatory paper is [Rubinstein, version 2, 22 November 2026](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf). Its abstract identifies the main inequality (M) as an input from the Lean development. Part II, §1, pp. 30–31 proves the one-sided interval lemma. Take θ = 1/2 + a. Its windows are [Z, Z^(3/2)] with arbitrarily large Z.

With the pinned toolchain available, run these commands in this directory.

~~~~sh
lake exe cache get Mathlib
lake build
lake env lean Axioms.lean
~~~~

| Addendum step | Lean declaration and scope |
| --- | --- |
| The pole at one | `reciprocalZeta_deriv_one` gives the derivative of the extended reciprocal at one. `reciprocalZeta_differentiableAt` treats the rest of the zero-free region. |
| Disk interpolation | `reciprocal_bound_on_disk` applies three-circle interpolation to a local logarithm of zeta whose two boundary bounds are supplied. |
| The tested contour shift | `tested_contour_shift` equates the two vertical integrals from differentiability on a strip, integrability on the two lines, and uniform decay across horizontal segments. |
| The Möbius factor in (FB2) | `mellin_mobiusWindow` takes the Mellin transform of the finite arithmetic sum for a continuous projected orbit. On Re z > 1/2 this equals the transform of its compact window kernel divided by ζ(1/2+z). |
| The numerator in (FB3) | `bandKernel_tail` bounds the explicit scalar multiplier for all band frequencies at sufficiently large Mellin height. |
| Integrating along a vertical line | `vertical_square_integrable` derives square integrability from measurable boundary data with norm decay of order −1+η for η<1/2. |
| Returning to the source | `weighted_of_inverseFourier` transfers square integrability to the weighted arithmetic variable, conditional on the almost-everywhere identification of the shifted source with the inverse Fourier transform. Its Fourier variable is in cycles per unit. |
| Every endpoint in (FB4) | `energy_le_of_weighted` and `mobiusWindow_energy_le` give the all-endpoint bound with the weighted integral as constant. The orbit parameter represents the projected translates of the convolved input. The sum uses the actual Möbius coefficients and the half-open integer window. |
| A branch of log ζ | `exists_log_on_ball` builds a holomorphic logarithm of any zero-free holomorphic function on a disk, as the primitive of f′/f normalised by the principal value at the centre. |
| ζ and 1/ζ on Re s > 1 | `norm_riemannZeta_le` and `norm_inv_riemannZeta_le` bound both by Σ n^(−σ₁) on Re s ≥ σ₁ > 1, through the Dirichlet series of 1 and of μ. |
| Strip growth of ζ | `riemannZeta_eq_fractTail` continues ζ(s) = s/(s−1) − s∫₁^∞ {t} t^(−s−1) dt to Re s > 0 by the identity theorem. `zetaStripGrowth` deduces ‖ζ(σ+it)‖ ≤ 4(1+1/σ₀)(1+t) for σ₀ ≤ σ ≤ 4 and height at least 1 in absolute value. |
| The vertical growth of 1/ζ | `reciprocal_bound_at_height` combines the branch on the disk of radius 3/2 − b/3 − 2a/3 about 2+it, Borel–Carathéodory on the inner and outer circles, and three circles. `reciprocalZeta_vertical_growth_of_zeroFree` gives ‖1/ζ(σ+it)‖ ≤ C(1+‖t‖)^η for 1/2+b ≤ σ ≤ 3/2, assuming only that ζ has no zeros in Re s > 1/2+a. |
| The transfer, assembled | `energy_le_of_zeroFree` in `EndToEnd.lean` gives one constant K with energy S Y ≤ K·Y^(2b) for every Y ≥ 1. Its hypotheses are the zero-free half-plane Re s > 1/2+a, the numerator decay ‖N(b+it)‖ ≤ D(1+\|t\|)^(−1) on the line, and the Fourier identification of the shifted source with the boundary data N/ζ(1/2+·). |
| Λ₀ as a theta integral | `completedRiemannZeta₀_eq_thetaF` in `ThetaMellin.lean` splits Mathlib's Mellin representation at t = 1, uses θ(t) = t^(−1/2)θ(1/t), and substitutes t = e^(2u). It gives Λ₀(1/2+iz) = 2(J(iz) + J(−iz)) with J(c) = ∫₀^∞ f(u)e^(cu) du and f(u) = e^(u/2)ψ(e^(2u)). |
| The theta reflection | `thetaF_neg` in `ThetaKernel.lean` proves f(−u) = f(u) + sinh(u/2). `tsum_thetaG'_zero` differentiates the series termwise at 0 and deduces f′(0) = −1/4. |
| Pólya's identity | `polya_fourier` in `PolyaKernel.lean` proves ∫_ℝ Φ(u)e^(izu) du = ξ(1/2+iz) for every complex z, for the kernel Φ(u) = Σ_{n≥1}(4π²n⁴e^(9\|u\|/2) − 6πn²e^(5\|u\|/2))e^(−πn²e^(2\|u\|)) of the manuscript. Here ξ(s) = 1/2 + s(s−1)Λ₀(s)/2, and `riemannXi_eq` identifies it with s(s−1)Λ(s)/2 for s ≠ 0, 1. Each summand is integrated by parts twice (`term_ibp`); dominated convergence with a Gaussian majorant sums the terms. |
| The contour shift | `shifted_eq_fourierInv` in `ContourSource.lean`: if e^(−v)s(v) is integrable with Fourier transform B(1+2πit), and B is holomorphic on Re z > a with ‖B(σ+it)‖ ≤ C(1+\|t\|)^(−1+η), η < 1, across b ≤ σ ≤ 1, then e^(−bv)s(v) is the inverse L² Fourier transform of B(b+2πit). The proof tests against compactly supported smooth φ, pairs the L² inverse transform with Schwartz functions through tempered distributions, moves the line with `tested_contour_shift`, and uses Fourier self-adjointness on Re z = 1. `energy_le_of_zeroFree_shift` in `EndToEndShift.lean` replaces the identification hypothesis of `energy_le_of_zeroFree` by these analytic conditions. |

**Formal status.** The reciprocal-zeta vertical growth estimate of the addendum is verified end to end from the zero-free half-plane alone. It uses Mathlib only and does not invoke RH or the proof mirror. `energy_le_of_zeroFree` assembles the transfer from the zero-free half-plane to the all-endpoint energy bound. Three inputs remain hypotheses. The zero-free half-plane comes from the prime-power bound of Alpöge and Claude through Rubinstein's interval lemma and is not proved here. The numerator decay needs the concrete theta convolution of (FB2)–(FB3). Its scalar input, the Fourier transform of Φ at complex frequency, is now `polya_fourier`, valid in particular at z = u − i/4. Still open is the operator step: the weighted convolution identity for the Fourier transform of J_E C_Φ h with multiplier Ξ(u−i/4) on E = L²(ℝ, e^(−y/2)dy), the projection Π_H, and the numerator 𝒜_q(z). With it, `bandKernel_tail` supplies the decay. The contour shift itself is now `shifted_eq_fourierInv`, and `energy_le_of_zeroFree_shift` uses it. For the concrete source that theorem still takes as hypotheses the identity (FB2) on the line Re z = 1, integrability of e^(−v) times the source, holomorphy of the numerator on Re z > a, and its decay across the strip; these come from the operator step above. The October detector (FB6) is a separate theorem in the manuscript. The axiom audit concerns the declarations listed in `Axioms.lean`; hypotheses in their types remain part of each result.
