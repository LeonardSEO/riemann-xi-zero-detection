import VerticalGrowth
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! Polynomial vertical growth of `ζ` on `Re s ≥ σ₀ > 0`.

For `Re s > 1` Mathlib's partial-summation formula gives
`ζ(s) = s ∫₁^∞ ⌊t⌋ t^{-s-1} dt = s/(s-1) - s I(s)`, with
`I(s) = ∫₁^∞ {t} t^{-s-1} dt`. The right side is holomorphic on `Re s > 0`,
so the identity continues there, and `|I(s)| ≤ 1/Re s`. -/

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace ExactZeroDetection

/-- The fractional part, supported on `(1, ∞)`. -/
noncomputable def fractKernel (t : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) t

/-- `I(s) = ∫₁^∞ {t} t^{-s-1} dt`, the Mellin transform of the kernel at `-s`. -/
noncomputable def fractTail (s : ℂ) : ℂ := mellin fractKernel (-s)

theorem norm_fractKernel_le (t : ℝ) : ‖fractKernel t‖ ≤ 1 := by
  unfold fractKernel
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · simp [indicator_of_notMem ht]

theorem measurable_fractKernel : Measurable fractKernel :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

theorem fractTail_eq (s : ℂ) :
    fractTail s = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  unfold fractTail mellin
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • fractKernel t =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    unfold fractKernel
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2
      ring
    · simp [indicator_of_notMem ht]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- The integrand of `I(s)` is dominated by `t^{-Re s - 1}` on `(1, ∞)`. -/
theorem norm_fractIntegrand_le (s : ℂ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-s.re - 1) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
    norm_cpow_eq_rpow_re_of_pos ht0]
  have : (-(s + 1)).re = -s.re - 1 := by simp; ring
  rw [this]
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le

theorem integrableOn_fractIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).mono'
  · apply Measurable.aestronglyMeasurable
    exact (Complex.measurable_ofReal.comp measurable_fract).mul
      (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_fractIntegrand_le s ht

theorem norm_fractTail_le {s : ℂ} (hs : 0 < s.re) : ‖fractTail s‖ ≤ 1 / s.re := by
  rw [fractTail_eq]
  have hint := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hint
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_fractIntegrand_le s ht
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg]

theorem differentiableAt_fractTail {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractTail s := by
  have hloc : LocallyIntegrableOn fractKernel (Ioi 0) :=
    ((locallyIntegrable_const (1 : ℂ)).mono measurable_fractKernel.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using norm_fractKernel_le t)).locallyIntegrableOn _
  have htop : fractKernel =O[atTop] (· ^ (-(0 : ℝ))) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa using norm_fractKernel_le t
  have hbot : fractKernel =O[𝓝[>] 0] (· ^ (-((-s).re - 1))) := by
    apply (isBigO_zero _ _).congr' _ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simp [fractKernel, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from fun h => ht.2.not_gt h)]
  have hm := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by simp; linarith) hbot (by linarith)
  exact hm.comp s differentiableAt_id.neg

/-- The representation on `Re s > 1`. -/
theorem riemannZeta_eq_fractTail_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fractTail s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    simp
  have hrep := LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO
  rw [LSeries_one_eq_riemannZeta hs] at hrep
  have hs0 : 0 < s.re := by linarith
  have hfl : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hfloor : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
      rw [← Int.self_sub_floor, sub_sub_cancel]
      exact natCast_floor_eq_intCast_floor ht0.le
    have hcpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [show -s = 1 + (-(s + 1)) by ring, cpow_add _ _ (by exact_mod_cast ht0.ne'), cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one]
    rw [hcpow, show ((⌊t⌋₊ : ℕ) : ℂ) = ((t - Int.fract t : ℝ) : ℂ) by exact_mod_cast hfloor]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfl] at hrep
  have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) zero_lt_one
  rw [integral_sub hi1 (integrableOn_fractIntegrand hs0),
    integral_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) zero_lt_one,
    ← fractTail_eq] at hrep
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  rw [hrep]
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

/-- The representation continues to `Re s > 0`, `s ≠ 1`. -/
theorem riemannZeta_eq_fractTail {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * fractTail s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_re_gt 0
  let G : ℂ → ℂ := fun z => z - z * (z - 1) * fractTail z
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_id.mul (differentiableAt_id.sub_const 1)
      |>.mul (differentiableAt_fractTail hz)))).differentiableWithinAt
  have hF : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_re_gt 1).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz : 1 < z.re := hz
    have hz1 : z - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1 := riemannZeta_eq_inv_sub_mul (s := z) (sub_ne_zero.mp hz1)
    rw [riemannZeta_eq_fractTail_of_one_lt hz] at h1
    have : riemannZeta₁ z = (z - 1) * (z / (z - 1) - z * fractTail z) := by
      rw [h1]; field_simp
    rw [this]
    simp only [G]
    field_simp
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) hev hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, heq]
  simp only [G]
  field_simp

/-- Polynomial vertical growth of `ζ`, with exponent one, on every strip
`σ₀ ≤ Re s ≤ 4` with `σ₀ > 0`. -/
theorem zetaStripGrowth {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : ZetaStripGrowth σ₀ := by
  refine ⟨4 * (1 + 1 / σ₀), 1, by positivity, zero_le_one, fun s h1 h2 h3 => ?_⟩
  have hre : 0 < s.re := hσ₀.trans_le h1
  have hs1 : s ≠ 1 := by
    rintro rfl; norm_num at h3
  have hden : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at this
    linarith
  have hns : ‖s‖ ≤ 4 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hre] at this
    linarith [abs_nonneg s.im]
  have hI := norm_fractTail_le hre
  have hinv : 1 / s.re ≤ 1 / σ₀ := one_div_le_one_div_of_le hσ₀ h1
  rw [riemannZeta_eq_fractTail hre hs1, Real.rpow_one]
  calc
    _ ≤ ‖s / (s - 1)‖ + ‖s * fractTail s‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + ‖s‖ * (1 / σ₀) := by
      rw [norm_div, norm_mul]
      gcongr
      · exact div_le_self (norm_nonneg _) hden
      · exact hI.trans hinv
    _ = ‖s‖ * (1 + 1 / σ₀) := by ring
    _ ≤ 4 * (1 + |s.im|) * (1 + 1 / σ₀) := by gcongr
    _ = _ := by ring

/-- The addendum's vertical growth estimate for `1/ζ`, assuming only a zero-free
half-plane at one fixed exponent. -/
theorem reciprocalZeta_vertical_growth_of_zeroFree {a b η : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1/2) (hη : 0 < η)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ s : ℂ, 1/2 + b ≤ s.re → s.re ≤ 3/2 →
      ‖reciprocalZeta s‖ ≤ C * (1 + |s.im|) ^ η :=
  reciprocalZeta_vertical_growth ha hab hb hη hzf (zetaStripGrowth (by linarith))

end ExactZeroDetection
