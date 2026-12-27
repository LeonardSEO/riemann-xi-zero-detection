import PolyaKernel
import BandKernel
import Mathlib.Analysis.Fourier.Convolution

/-! The weighted convolution identity behind (FB2)–(FB3).

With `J_E h = e^{-y/4} h` and `C_Φ h = Φ ⋆ h`, the weight passes through the
convolution: `J_E (Φ ⋆ h) = (e^{-x/4} Φ) ⋆ J_E h`. Pólya's identity evaluates the
Fourier transform of the weighted kernel as `Ξ(2πξ - i/4)`, so for every `h` with
`J_E h` integrable,

  `𝓕 (J_E C_Φ h) ξ = Ξ(2πξ - i/4) · 𝓕 (J_E h) ξ`,
  `𝓕 (J_E 𝒜_q(z) h) ξ = Ξ(2πξ - i/4) · 𝓕 (J_E h) ξ · G_Q(z + 1/4 + 2πiξ)`.

Mathlib's Fourier transform uses `e^{-2πixξ}`, so the paper's frequency `u` is `2πξ`. -/

open Complex MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform Real Convolution

namespace ExactZeroDetection

/-- `Ξ(z) = ξ(1/2 + iz)`. -/
noncomputable def Xi (z : ℂ) : ℂ := riemannXi (1/2 + I * z)

theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  simp only [riemannXi, completedRiemannZeta₀_one_sub]; ring

/-- The weight of `E = L²(e^{-y/2} dy)`: `J_E h = e^{-y/4} h`. -/
noncomputable def weightE (h : ℝ → ℂ) (y : ℝ) : ℂ := cexp (-(1/4 : ℂ) * y) * h y

/-- `C_Φ h = Φ ⋆ h`. -/
noncomputable def thetaConv (h : ℝ → ℂ) : ℝ → ℂ :=
  (fun u => (polyaPhi u : ℂ)) ⋆[lsmul ℂ ℂ] h

/-- The weighted kernel `e^{-x/4} Φ(x)`. -/
noncomputable def phiW (x : ℝ) : ℂ := cexp (-(1/4 : ℂ) * x) * (polyaPhi x : ℂ)

theorem integrable_phiW : Integrable phiW := integrable_polya _

theorem weightE_thetaConv (h : ℝ → ℂ) :
    weightE (thetaConv h) = phiW ⋆[lsmul ℂ ℂ] weightE h := by
  funext y
  simp only [weightE, thetaConv, convolution_def, lsmul_apply, smul_eq_mul, phiW]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have : cexp (-(1/4 : ℂ) * y) = cexp (-(1/4 : ℂ) * t) * cexp (-(1/4 : ℂ) * ((y - t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp only
  rw [this]; ring

/-- The Fourier transform of the weighted kernel is `Ξ(2πξ - i/4)`. -/
theorem fourier_phiW (ξ : ℝ) : 𝓕 phiW ξ = Xi (2 * π * ξ - I / 4) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h := polya_fourier (-(2 * π * ξ) + I / 4)
  have e : (1/2 + I * (-(2 * π * ξ : ℂ) + I / 4)) = 1 - (1/2 + I * (2 * π * ξ - I / 4)) := by
    ring
  rw [e, riemannXi_one_sub] at h
  rw [Xi, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [phiW, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  refine congrArg _ (congrArg cexp ?_)
  push_cast
  linear_combination (-(v : ℂ) / 4) * I_sq

/-- **Weighted convolution identity.** `𝓕 (J_E C_Φ h) ξ = Ξ(2πξ - i/4) 𝓕 (J_E h) ξ`. -/
theorem fourier_weightE_thetaConv {h : ℝ → ℂ} (hh : Integrable (weightE h)) (ξ : ℝ) :
    𝓕 (weightE (thetaConv h)) ξ = Xi (2 * π * ξ - I / 4) * 𝓕 (weightE h) ξ := by
  rw [weightE_thetaConv, Real.fourier_smul_convolution_eq integrable_phiW hh, fourier_phiW,
    smul_eq_mul]

theorem integrable_weightE_thetaConv {h : ℝ → ℂ} (hh : Integrable (weightE h)) :
    Integrable (weightE (thetaConv h)) := by
  rw [weightE_thetaConv]; exact integrable_phiW.integrable_convolution _ hh

/-- The numerator `𝒜_q(z) h (y) = ∫₀^Q t e^{-zt} (C_Φ h)(y - t) dt` of (FB1), `Q = log q`. -/
noncomputable def numer (Q : ℝ) (z : ℂ) (h : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..Q, (t : ℂ) * cexp (-z * t) * thetaConv h (y - t)

/-- The compactly supported moment kernel `1_{(0,Q]}(t) t e^{-(z+1/4)t}`. -/
noncomputable def momentKernel (Q : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (Ioc 0 Q).indicator (fun t : ℝ => (t : ℂ) * cexp (-(z + 1/4) * t)) t

theorem integrable_momentKernel (Q : ℝ) (z : ℂ) : Integrable (momentKernel Q z) := by
  unfold momentKernel
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * cexp (-(z + 1/4) * t)).integrableOn_Icc
    (a := 0) (b := Q)).mono_set Ioc_subset_Icc_self

theorem weightE_numer {Q : ℝ} (hQ : 0 ≤ Q) (z : ℂ) (h : ℝ → ℂ) :
    weightE (numer Q z h) = momentKernel Q z ⋆[lsmul ℂ ℂ] weightE (thetaConv h) := by
  funext y
  simp only [weightE, numer, convolution_def, lsmul_apply, smul_eq_mul, momentKernel]
  rw [intervalIntegral.integral_of_le hQ, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioc 0 Q
  swap
  · simp [indicator_of_notMem ht]
  simp only [indicator_of_mem ht]
  have : cexp (-(1/4 : ℂ) * y) * cexp (-z * t) =
      cexp (-(z + 1/4) * t) * cexp (-(1/4 : ℂ) * ((y - t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
  calc
    _ = (cexp (-(1/4 : ℂ) * y) * cexp (-z * t)) * (t : ℂ) * thetaConv h (y - t) := by ring
    _ = _ := by rw [this]; ring

theorem fourier_momentKernel (Q : ℝ) (hQ : 0 ≤ Q) (z : ℂ) (ξ : ℝ) :
    𝓕 (momentKernel Q z) ξ = bandKernel Q (z + 1/4 + 2 * π * ξ * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, bandKernel_eq_integral,
    intervalIntegral.integral_of_le hQ]
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [momentKernel, smul_eq_mul]
  by_cases ht : t ∈ Ioc 0 Q
  swap
  · simp [indicator_of_notMem ht]
  simp only [indicator_of_mem ht]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **(FB3) in Fourier form.** -/
theorem fourier_weightE_numer {Q : ℝ} (hQ : 0 ≤ Q) (z : ℂ) {h : ℝ → ℂ}
    (hh : Integrable (weightE h)) (ξ : ℝ) :
    𝓕 (weightE (numer Q z h)) ξ =
      Xi (2 * π * ξ - I / 4) * 𝓕 (weightE h) ξ * bandKernel Q (z + 1/4 + 2 * π * ξ * I) := by
  rw [weightE_numer hQ, Real.fourier_smul_convolution_eq (integrable_momentKernel Q z)
    (integrable_weightE_thetaConv hh), fourier_momentKernel Q hQ, fourier_weightE_thetaConv hh,
    smul_eq_mul]
  ring

end ExactZeroDetection
