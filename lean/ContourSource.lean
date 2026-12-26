import ContourShift
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The contour shift that identifies the shifted source with an inverse
`L²` Fourier transform.

Let `m(v) = e^{-v} s(v)` be integrable, and let its Fourier transform be the
boundary value `B(1 + 2πit)` of a function `B` holomorphic on `Re z > a` that
decays like `(1+|t|)^{-1+η}`, `η < 1`, uniformly on the strip `b ≤ Re z ≤ 1`.
Then `e^{-bv} s(v)` is the inverse `L²` Fourier transform of `B(b + 2πit)`.
The proof tests against compactly supported smooth `φ`. The tested integral
on the line `Re z = b` is a vertical integral of `B(z) L_φ(z)`, where
`L_φ(z) = ∫ e^{(z-b)w} φ(w) dw`, and `tested_contour_shift` moves it to
`Re z = 1`, where Fourier inversion applies. -/

open Complex MeasureTheory Set Filter
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace ExactZeroDetection

/-- The Laplace transform of a test function, centred at `b`. -/
noncomputable def laplaceTest (φ : ℝ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  ∫ w : ℝ, Complex.exp ((z - b) * w) * φ w

section Laplace

variable {φ : ℝ → ℂ} {b : ℝ}

theorem norm_exp_mul_le {z : ℂ} {b R w : ℝ} (hz0 : b ≤ z.re) (hz1 : z.re ≤ 1)
    (hw : |w| ≤ R) :
    ‖Complex.exp ((z - b) * w)‖ ≤ Real.exp ((1 - b) * R) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : ((z - b) * (w : ℂ)).re = (z.re - b) * w := by simp
  rw [this]
  have h1 : (z.re - b) * w ≤ (z.re - b) * |w| :=
    mul_le_mul_of_nonneg_left (le_abs_self w) (by linarith)
  have h2 : (z.re - b) * |w| ≤ (1 - b) * R :=
    mul_le_mul (by linarith) hw (abs_nonneg w) (by linarith)
  linarith

theorem integrable_exp_mul (hφ : Continuous φ) (hφc : HasCompactSupport φ) (z : ℂ) :
    Integrable (fun w : ℝ => Complex.exp ((z - b) * w) * φ w) :=
  (Continuous.mul (by fun_prop) hφ).integrable_of_hasCompactSupport hφc.mul_left

/-- A uniform bound on the strip. -/
theorem norm_laplaceTest_le (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {R : ℝ} (hR : ∀ w, R < |w| → φ w = 0) {z : ℂ} (hz0 : b ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖laplaceTest φ b z‖ ≤ Real.exp ((1 - b) * R) * ∫ w, ‖φ w‖ := by
  unfold laplaceTest
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hφ.norm.integrable_of_hasCompactSupport hφc.norm).const_mul _)
  filter_upwards with w
  rw [norm_mul]
  by_cases hw : |w| ≤ R
  · exact mul_le_mul_of_nonneg_right (norm_exp_mul_le hz0 hz1 hw) (norm_nonneg _)
  · rw [hR w (not_le.mp hw)]; simp

/-- One integration by parts: `(z - b) L_φ(z) = -L_{φ'}(z)`. -/
theorem laplaceTest_deriv (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (z : ℂ) :
    (z - b) * laplaceTest φ b z = - laplaceTest (deriv φ) b z := by
  have hd : ∀ w, HasDerivAt φ (deriv φ w) w := fun w =>
    ((hφ.differentiable one_ne_zero) w).hasDerivAt
  have hu : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Complex.exp ((z - b) * w))
      ((z - b) * Complex.exp ((z - b) * (w : ℂ))) w := by
    intro w
    have := (((hasDerivAt_id (w : ℂ)).const_mul (z - b)).cexp).comp_ofReal
    simpa [mul_comm] using this
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ'c : HasCompactSupport (deriv φ) := hφc.deriv
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun w : ℝ => Complex.exp ((z - b) * w)) (v := φ)
    (u' := fun w => (z - b) * Complex.exp ((z - b) * w)) (v' := deriv φ)
    (fun w _ => hu w) (fun w _ => hd w)
    (integrable_exp_mul (b := b) hφ' hφ'c z)
    (by convert (integrable_exp_mul (b := b) hφ.continuous hφc z).const_mul (z - b) using 1
        ext w; simp [mul_assoc])
    (integrable_exp_mul (b := b) hφ.continuous hφc z)
  unfold laplaceTest
  rw [key, ← integral_const_mul]
  simp [mul_assoc]

/-- Decay of `L_φ` across the strip. -/
theorem laplaceTest_decay (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∃ K : ℝ, ∀ z : ℂ, b ≤ z.re → z.re ≤ 1 → ‖laplaceTest φ b z‖ ≤ K / (1 + |z.im|) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ w, R < |w| → φ w = 0 ∧ deriv φ w = 0 := by
    obtain ⟨R₁, h₁⟩ := hφc.isCompact.isBounded.subset_closedBall 0
    refine ⟨R₁, fun w hw => ⟨?_, ?_⟩⟩
    · exact image_eq_zero_of_notMem_tsupport fun h => by
        have := h₁ h; simp at this; linarith
    · exact image_eq_zero_of_notMem_tsupport fun h => by
        have := h₁ (tsupport_deriv_subset h); simp at this; linarith
  set A := Real.exp ((1 - b) * R) * ∫ w, ‖φ w‖
  set A' := Real.exp ((1 - b) * R) * ∫ w, ‖deriv φ w‖
  refine ⟨A + A', fun z hz0 hz1 => ?_⟩
  have h0 := norm_laplaceTest_le hφ.continuous hφc (fun w hw => (hR w hw).1) hz0 hz1
  have h1 := norm_laplaceTest_le (hφ.continuous_deriv le_rfl) hφc.deriv
    (fun w hw => (hR w hw).2) hz0 hz1
  have hid := laplaceTest_deriv (b := b) hφ hφc z
  have him : |z.im| ≤ ‖z - b‖ := by
    simpa using Complex.abs_im_le_norm (z - b)
  have hprod : |z.im| * ‖laplaceTest φ b z‖ ≤ A' := by
    calc
      _ ≤ ‖z - b‖ * ‖laplaceTest φ b z‖ := mul_le_mul_of_nonneg_right him (norm_nonneg _)
      _ = ‖laplaceTest (deriv φ) b z‖ := by rw [← norm_mul, hid, norm_neg]
      _ ≤ A' := h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (laplaceTest φ b z)]

end Laplace

section Lines

variable {φ : ℝ → ℂ} {b : ℝ}

/-- `L_φ` is entire. -/
theorem differentiable_laplaceTest (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Differentiable ℂ (laplaceTest φ b) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w, R < |w| → φ w = 0 := by
    obtain ⟨R₁, h₁⟩ := hφc.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R₁ 0, le_max_right _ _, fun w hw => image_eq_zero_of_notMem_tsupport fun h => by
      have := h₁ h; simp at this; linarith [le_max_left R₁ 0]⟩
  intro z₀
  set c := ‖z₀ - b‖ + 1
  let bound : ℝ → ℝ := fun w => R * Real.exp (c * R) * ‖φ w‖
  have hbound : Integrable bound :=
    (hφ.norm.integrable_of_hasCompactSupport hφc.norm).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (w : ℝ) => Complex.exp ((z - b) * w) * φ w)
    (F' := fun z (w : ℝ) => (w : ℂ) * Complex.exp ((z - b) * w) * φ w)
    (x₀ := z₀) (bound := bound) (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (integrable_exp_mul hφ hφc z).aestronglyMeasurable)
    (integrable_exp_mul hφ hφc z₀)
    ((Continuous.mul (by fun_prop) hφ).aestronglyMeasurable)
    (Eventually.of_forall fun w z hz => by
      by_cases hw : |w| ≤ R
      · have hz' : ‖z - b‖ ≤ c := by
          have := norm_sub_le_norm_sub_add_norm_sub z z₀ b
          rw [Metric.mem_ball, dist_eq_norm] at hz
          simp only [c]; linarith [norm_sub_rev z₀ b]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have he : ‖Complex.exp ((z - b) * w)‖ ≤ Real.exp (c * R) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          calc ((z - b) * (w : ℂ)).re ≤ ‖(z - b) * (w : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z - b‖ * |w| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ c * R := mul_le_mul hz' hw (abs_nonneg w) (by positivity)
        simp only [bound]
        have := mul_le_mul hw he (norm_nonneg _) hR0
        nlinarith [norm_nonneg (φ w)]
      · simp [hR w (not_le.mp hw), bound])
    hbound
    (Eventually.of_forall fun w z _ => by
      have := (((hasDerivAt_id z).sub_const (b : ℂ)).mul_const (w : ℂ)).cexp.mul_const (φ w)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this)
  exact key.2.differentiableAt

theorem inner_real_eq (v t : ℝ) : (inner ℝ v t : ℝ) = v * t := by
  simp [mul_comm]

/-- On the line `Re z = b`, `L_φ` is the inverse Fourier transform of `φ`. -/
theorem laplaceTest_line_b (t : ℝ) :
    laplaceTest φ b (b + ((2 * Real.pi * t : ℝ) : ℂ) * I) = 𝓕⁻ φ t := by
  rw [Real.fourierInv_eq', laplaceTest]
  congr 1; ext v
  rw [smul_eq_mul, inner_real_eq]
  congr 2; push_cast; ring

/-- On the line `Re z = 1`, `L_φ` is the inverse Fourier transform of `e^{(1-b)w}φ(w)`. -/
theorem laplaceTest_line_one (t : ℝ) :
    laplaceTest φ b (1 + ((2 * Real.pi * t : ℝ) : ℂ) * I) =
      𝓕⁻ (fun w : ℝ => (Real.exp ((1 - b) * w) : ℂ) * φ w) t := by
  rw [Real.fourierInv_eq', laplaceTest]
  congr 1; ext v
  rw [smul_eq_mul, inner_real_eq, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end Lines

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Duality between the `L²` inverse Fourier transform and test functions. -/
theorem integral_smul_fourierInv_Lp (g : Lp E 2 (volume : Measure ℝ)) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ v, ψ v • (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) v = ∫ t, (𝓕⁻ (ψ : ℝ → ℂ)) t • g t := by
  have h1 := Lp.toTemperedDistribution_apply (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) ψ
  have h2 := Lp.toTemperedDistribution_apply g (𝓕⁻ ψ)
  rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply] at h1
  rw [← h1, h2, SchwartzMap.fourierInv_coe]

theorem flip_innerₗ_real : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext v w; simp

/-- **The contour shift for the source.** -/
theorem shifted_eq_fourierInv (s : ℝ → E) (B : ℂ → E) {a b η C : ℝ}
    (hab : a < b) (hb1 : b ≤ 1) (hη : η < 1)
    (hm : Integrable (fun v : ℝ => Real.exp (-v) • s v))
    (hB1 : ∀ t : ℝ, B (1 + ((2 * Real.pi * t : ℝ) : ℂ) * I) =
      𝓕 (fun v : ℝ => Real.exp (-v) • s v) t)
    (hd : DifferentiableOn ℂ B {z | a < z.re})
    (hdecay : ∀ t : ℝ, ∀ σ ∈ Icc b 1, ‖B (σ + t * I)‖ ≤ C * (1 + |t|) ^ (-1 + η))
    (g : Lp E 2 (volume : Measure ℝ))
    (hg : (g : ℝ → E) =ᵐ[volume] fun t => B (b + ((2 * Real.pi * t : ℝ) : ℂ) * I)) :
    (fun v : ℝ => Real.exp (-b * v) • s v) =ᵐ[volume] (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) := by
  have hloc : LocallyIntegrable (fun v : ℝ => Real.exp (-b * v) • s v) := by
    have := hm.locallyIntegrable.continuous_smul
      (g := fun v : ℝ => Real.exp ((1 - b) * v)) (by fun_prop)
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [smul_smul, ← Real.exp_add]
    congr 2; ring
  have hloc' : LocallyIntegrable (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hloc hloc'
  intro φ hφd hφc
  -- the complex test function and its Schwartz version
  set φc : ℝ → ℂ := fun v => (φ v : ℂ)
  have hφcd : ContDiff ℝ ∞ φc := Complex.ofRealCLM.contDiff.comp hφd
  have hφcc : HasCompactSupport φc := hφc.comp_left Complex.ofReal_zero
  set ψ : 𝓢(ℝ, ℂ) := hφcc.toSchwartzMap hφcd
  have hψ : (ψ : ℝ → ℂ) = φc := rfl
  -- the integrand of the contour shift
  set F : ℂ → E := fun z => laplaceTest φc b z • B z
  obtain ⟨K, hK⟩ := laplaceTest_decay (b := b) (hφcd.of_le (by norm_cast)) hφcc
  have hLd := differentiable_laplaceTest (b := b) hφcd.continuous hφcc
  have hFd : DifferentiableOn ℂ F {z | z.re ∈ Icc b 1} :=
    (hLd.differentiableOn).smul (hd.mono fun z hz => by
      simp only [mem_setOf_eq] at hz ⊢; linarith [hz.1])
  have hFb : ∀ t : ℝ, ∀ x ∈ Icc b 1, ‖F (x + t * I)‖ ≤ (K * C) * (1 + |t|) ^ (-2 + η) := by
    intro t x hx
    have hre : (x + t * I : ℂ).re = x := by simp
    have him : (x + t * I : ℂ).im = t := by simp
    have h1 := hK (x + t * I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
    rw [him] at h1
    have h2 := hdecay t x hx
    have hpos : 0 < 1 + |t| := by positivity
    have hK0 : 0 ≤ K / (1 + |t|) := (norm_nonneg _).trans h1
    calc ‖F (x + t * I)‖ ≤ (K / (1 + |t|)) * (C * (1 + |t|) ^ (-1 + η)) := by
          rw [norm_smul]; exact mul_le_mul h1 h2 (norm_nonneg _) hK0
      _ = (K * C) * (1 + |t|) ^ (-2 + η) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, show (-2 + η) = (-1 : ℝ) + (-1 + η) by ring,
            Real.rpow_add hpos (-1) (-1 + η)]
          ring
  have hcont : ∀ x ∈ Icc b 1, Continuous fun t : ℝ => F (x + t * I) := by
    intro x hx
    apply hFd.continuousOn.comp_continuous (by fun_prop)
    intro t; simpa using hx
  have hint : ∀ x ∈ Icc b 1, Integrable fun t : ℝ => F (x + t * I) := by
    intro x hx
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 - η))) :=
      integrable_one_add_norm (by simpa using (show (1 : ℝ) < 2 - η by linarith))
    refine (hI.const_mul (K * C)).mono' (hcont x hx).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have := hFb t x hx
    rw [Real.norm_eq_abs] at *
    convert this using 3; ring
  have hlim : Tendsto (fun r : ℝ => (K * C) * (1 + r) ^ (-2 + η)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 - η by linarith)).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa [show -(2 - η) = -2 + η by ring] using h.const_mul (K * C)
  have hshift := tested_contour_shift F hb1 hFd (hint b ⟨le_rfl, hb1⟩) (hint 1 ⟨hb1, le_rfl⟩)
    _ hlim (fun t x hx => hFb t x hx)
  -- rescale the vertical variable by 2π
  have hscale : ∀ x : ℝ, ∫ t : ℝ, F (x + ((2 * Real.pi * t : ℝ) : ℂ) * I) =
      |(2 * Real.pi)⁻¹| • ∫ t : ℝ, F (x + t * I) := by
    intro x
    have := Measure.integral_comp_mul_left (fun τ : ℝ => F (x + τ * I)) (2 * Real.pi)
    simpa [mul_assoc] using this
  -- the right side is the tested integral on the line b
  have hR : ∫ v, φ v • (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) v =
      ∫ t : ℝ, F (b + ((2 * Real.pi * t : ℝ) : ℂ) * I) := by
    have hs : ∀ v, φ v • (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) v = ψ v • (𝓕⁻ g : Lp E 2 (volume : Measure ℝ)) v := by
      intro v; rw [hψ]; exact (Complex.coe_smul _ _).symm
    simp_rw [hs]
    rw [integral_smul_fourierInv_Lp, hψ]
    apply integral_congr_ae
    filter_upwards [hg] with t ht
    simp only [F, ht, laplaceTest_line_b]
  -- the left side is the tested integral on the line 1
  set k : ℝ → ℂ := fun w => (Real.exp ((1 - b) * w) : ℂ) * φc w
  have hkd : ContDiff ℝ ∞ k := (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul hφcd
  have hkc : HasCompactSupport k := hφcc.mul_left
  set kS : 𝓢(ℝ, ℂ) := hkc.toSchwartzMap hkd
  have hkS : (kS : ℝ → ℂ) = k := rfl
  have hL : ∫ v, φ v • (Real.exp (-b * v) • s v) =
      ∫ t : ℝ, F (1 + ((2 * Real.pi * t : ℝ) : ℂ) * I) := by
    simp only [F, laplaceTest_line_one, hB1]
    have hfi : Integrable (𝓕⁻ k) := by
      rw [← hkS, ← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ kS).integrable
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ ℝ)
      (f := 𝓕⁻ k) (g := fun v : ℝ => Real.exp (-v) • s v)
      Real.continuous_fourierChar continuous_inner hfi hm
    rw [flip_innerₗ_real] at hflip
    have hflip' : ∫ t, (𝓕⁻ k) t • 𝓕 (fun v : ℝ => Real.exp (-v) • s v) t =
        ∫ x, 𝓕 (𝓕⁻ k) x • (Real.exp (-x) • s x) := hflip.symm
    rw [hflip']
    have hk : 𝓕 (𝓕⁻ k) = k := by
      rw [← hkS, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_fourierInv_eq]
    rw [hk]
    congr 1; ext v
    simp only [k, φc, smul_smul, ← Complex.coe_smul]
    congr 1
    norm_cast
    rw [mul_comm (Real.exp _) (φ v), mul_assoc, ← Real.exp_add]
    ring_nf
  have hshift' : ∫ t : ℝ, F (b + t * I) = ∫ t : ℝ, F (1 + t * I) := by
    simpa using hshift
  have h1 := hscale 1
  simp only [Complex.ofReal_one] at h1
  rw [hL, hR, hscale, h1, hshift']

end Shift

end ExactZeroDetection
