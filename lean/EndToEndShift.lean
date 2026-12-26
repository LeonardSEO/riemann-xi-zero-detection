import EndToEnd
import ContourSource

/-! The end-to-end transfer with the contour shift discharged.

Compared with `energy_le_of_zeroFree`, the Fourier identification `hid` is
replaced by its analytic sources: the Mellin identity (FB2) on the line
`Re z = 1` (`hB1`), integrability there (`hm`), holomorphy of the numerator on
`Re z > a` (`hNd`), and its decay across the strip `b ≤ Re z ≤ 1` (`hN`).
The zero-free half-plane `hzf` remains the imported Alpöge–Claude input. -/

open Complex MeasureTheory Set
open scoped FourierTransform

namespace ExactZeroDetection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem energy_le_of_zeroFree_shift (S : ℝ → E) (N : ℂ → E) {a b D : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0)
    (hS : AEStronglyMeasurable S volume)
    (hNm : AEStronglyMeasurable (boundaryDatum N b) volume)
    (hNd : DifferentiableOn ℂ N {z | a < z.re})
    (hN : ∀ t : ℝ, ∀ σ ∈ Icc b 1, ‖N (σ + t * I)‖ ≤ D * (1 + |t|) ^ (-1 : ℝ))
    (hm : Integrable (fun v : ℝ => Real.exp (-v) • S (Real.exp v)))
    (hB1 : ∀ t : ℝ, reciprocalZeta (1/2 + (1 + ((2 * Real.pi * t : ℝ) : ℂ) * I)) •
        N (1 + ((2 * Real.pi * t : ℝ) : ℂ) * I) =
      𝓕 (fun v : ℝ => Real.exp (-v) • S (Real.exp v)) t) :
    ∃ K : ℝ, ∀ Y : ℝ, 1 ≤ Y → energy S Y ≤ K * Y ^ (2 * b) := by
  obtain ⟨C, hC⟩ := reciprocalZeta_vertical_growth_of_zeroFree (η := 1/4) ha hab hb
    (by norm_num) hzf
  set B : ℂ → E := fun z => reciprocalZeta (1/2 + z) • N z
  have hd : DifferentiableOn ℂ B {z | a < z.re} := by
    intro z hz
    have hz' : a < z.re := hz
    have hζ : riemannZeta (1/2 + z) ≠ 0 := hzf _ (by simp; linarith)
    exact (((reciprocalZeta_differentiableAt hζ).comp z
      ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt).smul
      (hNd z hz)
  have hdecay : ∀ t : ℝ, ∀ σ ∈ Icc b 1,
      ‖B (σ + t * I)‖ ≤ (C * D) * (1 + |t|) ^ (-1 + (1/4 : ℝ)) := by
    intro t σ hσ
    have hre : (1/2 + ((σ : ℂ) + t * I)).re = 1/2 + σ := by simp
    have him : (1/2 + ((σ : ℂ) + t * I)).im = t := by simp
    have hr := hC _ (by rw [hre]; linarith [hσ.1]) (by rw [hre]; linarith [hσ.2])
    rw [him] at hr
    have hpos : 0 < 1 + |t| := by positivity
    have hC0 : 0 ≤ C * (1 + |t|) ^ (1/4 : ℝ) := (norm_nonneg _).trans hr
    calc ‖B (σ + t * I)‖ ≤ (C * (1 + |t|) ^ (1/4 : ℝ)) * (D * (1 + |t|) ^ (-1 : ℝ)) := by
          simp only [B]; rw [norm_smul]; exact mul_le_mul hr (hN t σ hσ) (norm_nonneg _) hC0
      _ = (C * D) * (1 + |t|) ^ (-1 + (1/4 : ℝ)) := by
          rw [Real.rpow_add hpos]; ring
  apply energy_le_of_zeroFree S N ha hab hb hzf hS hNm (fun t => by
    simpa using hN t b ⟨le_rfl, by linarith⟩)
  intro g hg
  apply ae_restrict_of_ae
  exact shifted_eq_fourierInv (fun v => S (Real.exp v)) B hab (by linarith) (by norm_num)
    hm hB1 hd hdecay g hg

end ExactZeroDetection
