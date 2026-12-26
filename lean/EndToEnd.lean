import ZetaStrip
import LogEnergy

/-! The addendum's transfer, assembled from the verified pieces.

The two inputs that remain hypotheses are exactly the open steps:
* `hN`, the decay of the numerator `Π_H 𝒜_q(z) h` on the line `Re z = b`, which
  follows from (FB3) and `bandKernel_tail` once the theta multiplier is formalized;
* `hid`, the identification of the shifted source with the inverse Fourier
  transform of the boundary data, which is the contour shift of the addendum.

The zero-free half-plane `hzf` is the arithmetic input. In the addendum it comes
from the prime-power bound of Alpöge and Claude through Rubinstein's interval
lemma; it is not proved here. -/

open Complex MeasureTheory Set
open scoped FourierTransform

namespace ExactZeroDetection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The boundary datum `B(b + 2πit) = N(b + 2πit) / ζ(1/2 + b + 2πit)`, with the
frequency in cycles per unit as in `weighted_of_inverseFourier`. -/
noncomputable def boundaryDatum (N : ℂ → E) (b : ℝ) (t : ℝ) : E :=
  reciprocalZeta (1/2 + (b + (2 * Real.pi * t : ℝ) * I)) • N (b + (2 * Real.pi * t : ℝ) * I)

theorem norm_boundaryDatum_le {N : ℂ → E} {b η C D : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hgrowth : ∀ s : ℂ, 1/2 + b ≤ s.re → s.re ≤ 3/2 →
      ‖reciprocalZeta s‖ ≤ C * (1 + |s.im|) ^ η)
    (hb : b < 1) (hN : ∀ t : ℝ, ‖N (b + t * I)‖ ≤ D * (1 + |t|) ^ (-1 : ℝ)) (t : ℝ) :
    ‖boundaryDatum N b t‖ ≤ (C * D) * (1 + ‖t‖) ^ (-1 + η) := by
  set τ : ℝ := 2 * Real.pi * t
  have hre : (1/2 + ((b : ℂ) + (τ : ℂ) * I)).re = 1/2 + b := by simp
  have him : (1/2 + ((b : ℂ) + (τ : ℂ) * I)).im = τ := by simp
  have hr := hgrowth _ (by rw [hre]) (by rw [hre]; linarith)
  rw [him] at hr
  have hτ : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have hC : 0 ≤ C * (1 + |τ|) ^ η := (norm_nonneg _).trans hr
  have hD : 0 ≤ D * (1 + |τ|) ^ (-1 : ℝ) := (norm_nonneg _).trans (hN τ)
  have hCnn : 0 ≤ C := by
    by_contra h
    exact absurd hC (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp h)
      (Real.rpow_pos_of_pos (by linarith) _)))
  have hDnn : 0 ≤ D := by
    by_contra h
    exact absurd hD (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp h)
      (Real.rpow_pos_of_pos (by linarith) _)))
  have hbase : 1 + ‖t‖ ≤ 1 + |τ| := by
    have : |τ| = 2 * Real.pi * |t| := by
      simp only [τ, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    rw [Real.norm_eq_abs, this]
    nlinarith [abs_nonneg t, Real.two_le_pi]
  unfold boundaryDatum
  rw [norm_smul]
  calc
    _ ≤ (C * (1 + |τ|) ^ η) * (D * (1 + |τ|) ^ (-1 : ℝ)) :=
      mul_le_mul hr (hN τ) (norm_nonneg _) hC
    _ = (C * D) * (1 + |τ|) ^ (-1 + η) := by
      rw [Real.rpow_add (by linarith)]; ring
    _ ≤ (C * D) * (1 + ‖t‖) ^ (-1 + η) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCnn hDnn)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)

/-- **End-to-end transfer.** A zero-free half-plane `Re s > 1/2 + a`, the
numerator decay on `Re z = b`, and the Fourier identification of the source give
`energy S Y ≤ K · Y^{2b}` for every endpoint `Y ≥ 1`, with one constant `K`. -/
theorem energy_le_of_zeroFree (S : ℝ → E) (N : ℂ → E) {a b D : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0)
    (hS : AEStronglyMeasurable S volume)
    (hNm : AEStronglyMeasurable (boundaryDatum N b) volume)
    (hN : ∀ t : ℝ, ‖N (b + t * I)‖ ≤ D * (1 + |t|) ^ (-1 : ℝ))
    (hid : ∀ g : Lp (α := ℝ) E 2, (g : ℝ → E) =ᵐ[volume] boundaryDatum N b →
      (fun v : ℝ => Real.exp (-b * v) • S (Real.exp v))
        =ᵐ[volume.restrict (Ici 0)] (fun v : ℝ => (𝓕⁻ g : Lp (α := ℝ) E 2) v)) :
    ∃ K : ℝ, ∀ Y : ℝ, 1 ≤ Y → energy S Y ≤ K * Y ^ (2 * b) := by
  obtain ⟨C, hC⟩ := reciprocalZeta_vertical_growth_of_zeroFree (η := 1/4) ha hab hb
    (by norm_num) hzf
  have hdecay := norm_boundaryDatum_le (by norm_num) (by norm_num) hC (by linarith) hN
  have hsq := vertical_square_integrable _ (by norm_num : (1/4 : ℝ) < 1/2) hNm hdecay
  have hmem : MemLp (boundaryDatum N b) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hNm).2 hsq
  have hw := weighted_of_inverseFourier S b hmem.toLp (hid _ hmem.coeFn_toLp)
  refine ⟨∫ x in Ici 1, x ^ (-(2*b)) * (‖S x‖ ^ 2 / x), fun Y hY => ?_⟩
  rw [mul_comm]
  exact energy_le_of_weighted S (by linarith) hY hS hw

end ExactZeroDetection
