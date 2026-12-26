import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The entire part of the completed zeta function as a theta integral.

Mathlib defines `completedRiemannZeta₀ s` as half the Mellin transform at `s/2` of
a modification of `θ(t) = ∑_{n ∈ ℤ} e^{-π n² t}`. Splitting at `t = 1` and using
`θ(t) = t^{-1/2} θ(1/t)` gives
`completedRiemannZeta₀ s = (M(s/2) + M((1-s)/2)) / 2`, where `M` is the Mellin
transform of `θ - 1` on `(1, ∞)`. -/

open Complex MeasureTheory Set Filter Asymptotics HurwitzZeta
open scoped Topology Real

namespace ExactZeroDetection

/-- `θ(t) - 1` on `(1, ∞)`, and zero elsewhere. -/
noncomputable def thetaTail (t : ℝ) : ℂ :=
  (Ioi 1).indicator (fun t : ℝ => ((evenKernel 0 t : ℝ) : ℂ) - 1) t

theorem evenKernel_zero_feq {t : ℝ} (ht : 0 < t) :
    evenKernel 0 t = t ^ (-(1/2 : ℝ)) * evenKernel 0 t⁻¹ := by
  rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero, Real.rpow_neg ht.le]
  simp [one_div]

theorem f_modif_zero_eq {t : ℝ} (ht : 0 < t) :
    (hurwitzEvenFEPair 0).f_modif t =
      thetaTail t + (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹ := by
  have hf : ∀ x, (hurwitzEvenFEPair 0).f x = ((evenKernel 0 x : ℝ) : ℂ) := fun _ => rfl
  have h0 : (hurwitzEvenFEPair 0).f₀ = 1 := by simp [hurwitzEvenFEPair]
  simp only [WeakFEPair.f_modif, Pi.add_apply, hf, h0]
  change _ + (Ioo 0 1).indicator (fun x : ℝ => ((evenKernel 0 x : ℝ) : ℂ) -
      ((1 : ℂ) * ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • (1 : ℂ)) t = _
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr h
    rw [indicator_of_notMem (notMem_Ioi.mpr h.le), indicator_of_mem (mem_Ioo.mpr ⟨ht, h⟩),
      thetaTail, thetaTail, indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioi.mpr hi), evenKernel_zero_feq ht]
    simp only [smul_eq_mul, one_mul, mul_one, zero_add, ofReal_mul]
    ring
  · simp [thetaTail]
  · have hi : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_notMem (notMem_Ioo_of_ge h.le),
      thetaTail, thetaTail, indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioi.mpr hi.le)]
    simp

theorem thetaTail_eventuallyEq :
    thetaTail =ᶠ[atTop] fun t => ((evenKernel 0 t - 1 : ℝ) : ℂ) := by
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [thetaTail, indicator_of_mem (mem_Ioi.mpr ht)]

theorem locallyIntegrableOn_thetaTail : LocallyIntegrableOn thetaTail (Ioi 0) := by
  have h := (hurwitzEvenFEPair 0).hf_int.sub (locallyIntegrableOn_const (1 : ℂ))
  intro x hx
  obtain ⟨s, hs, hs'⟩ := h x hx
  exact ⟨s, hs, hs'.indicator measurableSet_Ioi⟩

theorem thetaTail_isBigO_exp : ∃ p : ℝ, 0 < p ∧
    thetaTail =O[atTop] fun t => Real.exp (-p * t) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_evenKernel_sub 0
  refine ⟨p, hp, (EventuallyEq.isBigO thetaTail_eventuallyEq).trans ?_⟩
  simp only [if_true] at h
  exact (isBigO_ofReal_left).mpr h

theorem thetaTail_isBigO_zero (b : ℝ) : thetaTail =O[𝓝[>] 0] (· ^ b) := by
  apply (isBigO_zero _ _).congr' _ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  simp [thetaTail, indicator_of_notMem (notMem_Ioi.mpr ht.2.le)]

theorem mellinConvergent_thetaTail (w : ℂ) : MellinConvergent thetaTail w := by
  obtain ⟨p, hp, h⟩ := thetaTail_isBigO_exp
  exact mellinConvergent_of_isBigO_rpow_exp hp locallyIntegrableOn_thetaTail h
    (thetaTail_isBigO_zero (-(w.re - 1))) (by simp)

/-- The reflected half has the same Mellin transform, at the reflected point. -/
theorem mellin_reflected (w : ℂ) :
    MellinConvergent (fun t : ℝ => (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹) w ∧
    mellin (fun t : ℝ => (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹) w =
      mellin thetaTail (1/2 - w) := by
  have he : ∀ t ∈ Ioi (0 : ℝ), (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹ =
      (t : ℂ) ^ (-(1/2 : ℂ)) • thetaTail t⁻¹ := by
    intro t ht
    simp only [ofReal_cpow (le_of_lt ht), ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
  have hinv : (fun t : ℝ => thetaTail t⁻¹) = fun t => thetaTail (t ^ (-1 : ℝ)) := by
    funext t; rw [Real.rpow_neg_one]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, integrableOn_congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi]
    change MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-(1/2 : ℂ)) • thetaTail t⁻¹) w
    rw [MellinConvergent.cpow_smul, hinv, MellinConvergent.comp_rpow (by norm_num)]
    exact mellinConvergent_thetaTail _
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [he t ht]),
      ← mellin,
      mellin_cpow_smul, mellin_comp_inv]
    congr 1
    ring

/-- `Λ₀(s) = (M(s/2) + M((1-s)/2)) / 2`. -/
theorem completedRiemannZeta₀_eq_mellin_thetaTail (s : ℂ) :
    completedRiemannZeta₀ s =
      (mellin thetaTail (s / 2) + mellin thetaTail ((1 - s) / 2)) / 2 := by
  rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, WeakFEPair.Λ₀]
  have he : EqOn (hurwitzEvenFEPair 0).f_modif
      (fun t => thetaTail t + (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹) (Ioi 0) :=
    fun t ht => f_modif_zero_eq ht
  have hm : mellin (hurwitzEvenFEPair 0).f_modif (s / 2) =
      mellin (fun t => thetaTail t + (((t ^ (-(1/2 : ℝ)) : ℝ) : ℂ)) • thetaTail t⁻¹) (s / 2) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [he ht])
  obtain ⟨hc, hv⟩ := mellin_reflected (s / 2)
  rw [hm, (hasMellin_add (mellinConvergent_thetaTail _) hc).2, hv]
  congr 2
  ring

theorem ofReal_exp_cpow (x : ℝ) (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ s = cexp (x * s) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← ofReal_log (Real.exp_pos x).le, Real.log_exp]

/-- `ψ(t) = ∑_{n ≥ 1} e^{-π n² t}`. -/
noncomputable def thetaPsi (t : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t)

theorem evenKernel_zero_sub_one {t : ℝ} (ht : 0 < t) :
    evenKernel 0 t - 1 = 2 * thetaPsi t := by
  have h := hasSum_nat_cosKernel₀ 0 ht
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, QuotientAddGroup.mk_zero] at h
  rw [evenKernel_eq_cosKernel_of_zero, ← h.tsum_eq, thetaPsi, tsum_mul_left]

theorem summable_thetaPsi {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) := by
  have h := hasSum_nat_cosKernel₀ 0 ht
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  exact (h.summable.mul_left (1/2)).congr fun n => by ring

/-- `f(u) = e^{u/2} ψ(e^{2u})`. -/
noncomputable def thetaF (u : ℝ) : ℝ := Real.exp (u / 2) * thetaPsi (Real.exp (2 * u))

/-- The Mellin transform of the theta tail in the logarithmic variable `t = e^{2u}`. -/
theorem mellin_thetaTail_eq (w : ℂ) :
    mellin thetaTail w = 4 * ∫ u in Ioi (0 : ℝ), cexp ((2 * w - 1/2) * u) * (thetaF u : ℂ) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (w - 1) * (((evenKernel 0 t - 1 : ℝ)) : ℂ)
  have h1 : mellin thetaTail w = ∫ t in Ioi (1 : ℝ), g t := by
    rw [mellin, ← Real.exp_zero]
    have : ∀ t : ℝ, (t : ℂ) ^ (w - 1) • thetaTail t = (Ioi (Real.exp 0)).indicator g t := by
      intro t
      rw [Real.exp_zero]
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · simp [thetaTail, indicator_of_mem ht, g]
      · simp [thetaTail, indicator_of_notMem ht]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, Real.exp_zero,
      max_eq_right zero_le_one]
  let h : ℝ → ℂ := fun x => cexp (w * x) * (((evenKernel 0 (Real.exp x) - 1 : ℝ)) : ℂ)
  have h2 : ∫ t in Ioi (Real.exp 0), g t = ∫ x in Ioi (0 : ℝ), h x := by
    rw [← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [g, h, Complex.real_smul]
    rw [ofReal_exp_cpow, ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have h3 : ∫ x in Ioi (0 : ℝ), h x = 2 * ∫ u in Ioi (0 : ℝ), h (2 * u) := by
    rw [integral_comp_mul_left_Ioi h 0 two_pos, mul_zero, Complex.real_smul, ← mul_assoc]
    norm_num
  rw [h1, ← Real.exp_zero, h2, h3, ← integral_const_mul (4 : ℂ), ← integral_const_mul (2 : ℂ)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [h, thetaF, evenKernel_zero_sub_one (Real.exp_pos _), ofReal_mul, ofReal_ofNat,
    ofReal_exp]
  push_cast
  have : cexp (w * (2 * (u : ℂ))) = cexp ((2 * w - 1/2) * u) * cexp ((u : ℂ) / 2) := by
    rw [← Complex.exp_add]; ring_nf
  rw [this]
  ring

/-- `Λ₀(1/2 + iz) = 2 (J(iz) + J(-iz))`, with `J(c) = ∫₀^∞ f(u) e^{cu} du`. -/
theorem completedRiemannZeta₀_eq_thetaF (z : ℂ) :
    completedRiemannZeta₀ (1/2 + I * z) =
      2 * ((∫ u in Ioi (0 : ℝ), cexp ((I * z) * u) * (thetaF u : ℂ)) +
        ∫ u in Ioi (0 : ℝ), cexp ((-(I * z)) * u) * (thetaF u : ℂ)) := by
  rw [completedRiemannZeta₀_eq_mellin_thetaTail, mellin_thetaTail_eq, mellin_thetaTail_eq]
  have e1 : 2 * ((1/2 + I * z) / 2) - 1/2 = I * z := by ring
  have e2 : 2 * ((1 - (1/2 + I * z)) / 2) - 1/2 = -(I * z) := by ring
  rw [e1, e2]
  ring

end ExactZeroDetection
