import ThetaKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv

/-! Pólya's identity `Ξ(z) = ∫_ℝ Φ(u) e^{izu} du` for the kernel of the paper,
`Φ(u) = ∑_{n ≥ 1} (4π²n⁴ e^{9|u|/2} - 6πn² e^{5|u|/2}) e^{-πn² e^{2|u|}}`.

On `u ≥ 0`, each summand is `g_n'' - g_n/4` with `g_n(u) = e^{u/2} e^{-π n² e^{2u}}`.
Two integrations by parts per term, `f'(0) = -1/4` and the theta integral for
`Λ₀` give the identity for every complex `z`. -/

open Complex MeasureTheory Set Filter Asymptotics HurwitzZeta
open scoped Topology Real

namespace ExactZeroDetection

/-! ### The kernel -/

/-- The summand of `Φ` on `u ≥ 0`, indexed from `n + 1`. -/
noncomputable def phiN (n : ℕ) (u : ℝ) : ℝ :=
  (4 * π ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u / 2) -
    6 * π * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-π * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))

/-- Pólya's kernel `Φ`. -/
noncomputable def polyaPhi (u : ℝ) : ℝ := ∑' n, phiN n |u|

/-- `ξ(s) = 1/2 + s(s-1)/2 · Λ₀(s)`, entire. -/
noncomputable def riemannXi (s : ℂ) : ℂ := 1/2 + s * (s - 1) / 2 * completedRiemannZeta₀ s

theorem riemannXi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [riemannXi, completedRiemannZeta_eq]
  field_simp
  ring

/-- `g_n''`. -/
noncomputable def thetaG'' (n : ℕ) (u : ℝ) : ℝ :=
  ((1/2 - 2 * thetaA n * Real.exp (2 * u)) ^ 2 - 4 * thetaA n * Real.exp (2 * u)) * thetaG n u

theorem hasDerivAt_thetaG' (n : ℕ) (u : ℝ) : HasDerivAt (thetaG' n) (thetaG'' n u) u := by
  have he : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * u) * 2) u :=
    ((hasDerivAt_id u).const_mul 2).exp.congr_deriv (by simp)
  have h1 : HasDerivAt (fun u : ℝ => 1/2 - 2 * thetaA n * Real.exp (2 * u))
      (0 - 2 * thetaA n * (Real.exp (2 * u) * 2)) u :=
    (hasDerivAt_const u (1/2 : ℝ)).sub (he.const_mul (2 * thetaA n))
  exact (h1.mul (hasDerivAt_thetaG n u)).congr_deriv (by unfold thetaG'' thetaG'; ring)

theorem phiN_eq (n : ℕ) (u : ℝ) : phiN n u = thetaG'' n u - thetaG n u / 4 := by
  have e9 : Real.exp (9 * u / 2) = Real.exp (2 * u) ^ 2 * Real.exp (u / 2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e5 : Real.exp (5 * u / 2) = Real.exp (2 * u) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; ring_nf
  have eg : thetaG n u = Real.exp (u / 2) * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) := by
    rw [thetaG, sub_eq_add_neg, Real.exp_add, thetaA]; ring_nf
  rw [phiN, thetaG'', eg, e9, e5, thetaA]
  ring

theorem continuous_thetaG (n : ℕ) : Continuous (thetaG n) := by unfold thetaG; fun_prop
theorem continuous_thetaG' (n : ℕ) : Continuous (thetaG' n) := by
  unfold thetaG'; exact (by fun_prop : Continuous fun u : ℝ => 1/2 - 2 * thetaA n * Real.exp (2 * u)).mul (continuous_thetaG n)
theorem continuous_thetaG'' (n : ℕ) : Continuous (thetaG'' n) := by
  unfold thetaG''
  exact (by fun_prop : Continuous fun u : ℝ =>
    (1/2 - 2 * thetaA n * Real.exp (2 * u)) ^ 2 - 4 * thetaA n * Real.exp (2 * u)).mul
    (continuous_thetaG n)
theorem continuous_phiN (n : ℕ) : Continuous (phiN n) := by unfold phiN; fun_prop

/-! ### Gaussian domination -/

/-- The common majorant `e^{-a_n} e^{M²/(4π)} e^{-π u²}`. -/
noncomputable def domB (n : ℕ) (M u : ℝ) : ℝ :=
  Real.exp (-thetaA n) * Real.exp (M ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2)

theorem exp_decay_bound {a m u : ℝ} (ha : π ≤ a) (hu : 0 ≤ u) :
    Real.exp (m * u - a * Real.exp (2 * u)) ≤
      Real.exp (-a) * Real.exp (m ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have q := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u)
  have hm : m * u - π * u ^ 2 ≤ m ^ 2 / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * π * u - m), Real.pi_pos]
  have ha0 : 0 ≤ a := le_trans Real.pi_pos.le ha
  have h1 := mul_le_mul_of_nonneg_left q ha0
  have h2 : 0 ≤ (a - π) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
  have h3 : 0 ≤ a * u := mul_nonneg ha0 hu
  nlinarith

theorem pi_le_thetaA (n : ℕ) : π ≤ thetaA n := by
  unfold thetaA
  have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    nlinarith
  nlinarith [Real.pi_pos]

/-- The core estimate: `e^{ru} e^{2ku} g_n(u)` is dominated for `r ≤ R`, `k ≤ 2`, `u ≥ 0`. -/
theorem core_bound (n : ℕ) {r R u : ℝ} (hr : r ≤ R) (hu : 0 ≤ u) (k : ℕ) (hk : k ≤ 2) :
    Real.exp (r * u) * Real.exp (2 * u) ^ k * thetaG n u ≤ domB n (R + 9/2) u := by
  rw [← Real.exp_nat_mul, thetaG, ← Real.exp_add, ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_decay_bound (m := R + 9/2) (pi_le_thetaA n) hu)
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hr hu, mul_le_mul_of_nonneg_right hk' hu]

theorem thetaG_pos (n : ℕ) (u : ℝ) : 0 < thetaG n u := Real.exp_pos _

theorem norm_cexp_mul (c : ℂ) (u : ℝ) : ‖cexp (c * u)‖ = Real.exp (c.re * u) := by
  rw [Complex.norm_exp]; simp

/-- Domination of the four integrands, with `R = ‖c‖`. -/
theorem norm_le_g (n : ℕ) (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖cexp (c * u) * (thetaG n u : ℂ)‖ ≤ domB n (‖c‖ + 9/2) u := by
  rw [norm_mul, norm_cexp_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (thetaG_pos n u)]
  simpa using core_bound n (re_le_norm c) hu 0 (by norm_num)

theorem norm_le_g' (n : ℕ) (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖cexp (c * u) * (thetaG' n u : ℂ)‖ ≤ (1/2 + 2 * thetaA n) * domB n (‖c‖ + 9/2) u := by
  have ha := thetaA_pos n
  have b0 := core_bound n (re_le_norm c) hu 0 (by norm_num)
  have b1 := core_bound n (re_le_norm c) hu 1 (by norm_num)
  rw [norm_mul, norm_cexp_mul, Complex.norm_real, Real.norm_eq_abs, thetaG', abs_mul,
    abs_of_pos (thetaG_pos n u)]
  have hc : |1/2 - 2 * thetaA n * Real.exp (2 * u)| ≤ 1/2 + 2 * thetaA n * Real.exp (2 * u) := by
    rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (2 * u)]
  simp only [pow_zero, mul_one, pow_one] at b0 b1
  have hE := Real.exp_pos (c.re * u)
  have hg := thetaG_pos n u
  calc
    _ ≤ Real.exp (c.re * u) * ((1/2 + 2 * thetaA n * Real.exp (2 * u)) * thetaG n u) := by
      gcongr
    _ = 1/2 * (Real.exp (c.re * u) * thetaG n u) +
        2 * thetaA n * (Real.exp (c.re * u) * Real.exp (2 * u) * thetaG n u) := by ring
    _ ≤ 1/2 * domB n (‖c‖ + 9/2) u + 2 * thetaA n * domB n (‖c‖ + 9/2) u := by gcongr
    _ = _ := by ring

theorem norm_le_g'' (n : ℕ) (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖cexp (c * u) * (thetaG'' n u : ℂ)‖ ≤
      (1/4 + 6 * thetaA n + 4 * thetaA n ^ 2) * domB n (‖c‖ + 9/2) u := by
  have ha := thetaA_pos n
  have b0 := core_bound n (re_le_norm c) hu 0 (by norm_num)
  have b1 := core_bound n (re_le_norm c) hu 1 (by norm_num)
  have b2 := core_bound n (re_le_norm c) hu 2 (by norm_num)
  simp only [pow_zero, mul_one, pow_one] at b0 b1
  rw [norm_mul, norm_cexp_mul, Complex.norm_real, Real.norm_eq_abs, thetaG'', abs_mul,
    abs_of_pos (thetaG_pos n u)]
  set X := Real.exp (2 * u) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hc : |(1/2 - 2 * thetaA n * X) ^ 2 - 4 * thetaA n * X| ≤
      1/4 + 6 * thetaA n * X + 4 * thetaA n ^ 2 * X ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [mul_pos ha hX0]
  have hE := Real.exp_pos (c.re * u)
  have hg := thetaG_pos n u
  calc
    _ ≤ Real.exp (c.re * u) * ((1/4 + 6 * thetaA n * X + 4 * thetaA n ^ 2 * X ^ 2) *
          thetaG n u) := by gcongr
    _ = 1/4 * (Real.exp (c.re * u) * thetaG n u) +
        6 * thetaA n * (Real.exp (c.re * u) * X * thetaG n u) +
        4 * thetaA n ^ 2 * (Real.exp (c.re * u) * X ^ 2 * thetaG n u) := by ring
    _ ≤ 1/4 * domB n (‖c‖ + 9/2) u + 6 * thetaA n * domB n (‖c‖ + 9/2) u +
        4 * thetaA n ^ 2 * domB n (‖c‖ + 9/2) u := by gcongr
    _ = _ := by ring

theorem norm_le_phi (n : ℕ) (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖cexp (c * u) * (phiN n u : ℂ)‖ ≤ (6 * thetaA n + 4 * thetaA n ^ 2) * domB n (‖c‖ + 9/2) u := by
  have ha := thetaA_pos n
  have b1 := core_bound n (re_le_norm c) hu 1 (by norm_num)
  have b2 := core_bound n (re_le_norm c) hu 2 (by norm_num)
  simp only [pow_one] at b1
  have hphi : phiN n u = (4 * thetaA n ^ 2 * Real.exp (2 * u) ^ 2 -
      6 * thetaA n * Real.exp (2 * u)) * thetaG n u := by
    rw [phiN_eq, thetaG'']; ring
  rw [norm_mul, norm_cexp_mul, Complex.norm_real, Real.norm_eq_abs, hphi, abs_mul,
    abs_of_pos (thetaG_pos n u)]
  set X := Real.exp (2 * u) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hc : |4 * thetaA n ^ 2 * X ^ 2 - 6 * thetaA n * X| ≤
      6 * thetaA n * X + 4 * thetaA n ^ 2 * X ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [mul_pos ha hX0]
  have hE := Real.exp_pos (c.re * u)
  have hg := thetaG_pos n u
  calc
    _ ≤ Real.exp (c.re * u) * ((6 * thetaA n * X + 4 * thetaA n ^ 2 * X ^ 2) * thetaG n u) := by
      gcongr
    _ = 6 * thetaA n * (Real.exp (c.re * u) * X * thetaG n u) +
        4 * thetaA n ^ 2 * (Real.exp (c.re * u) * X ^ 2 * thetaG n u) := by ring
    _ ≤ 6 * thetaA n * domB n (‖c‖ + 9/2) u + 4 * thetaA n ^ 2 * domB n (‖c‖ + 9/2) u := by
      gcongr
    _ = _ := by ring

theorem integrable_gauss : Integrable (fun u : ℝ => Real.exp (-π * u ^ 2)) :=
  integrable_exp_neg_mul_sq Real.pi_pos

theorem tendsto_gauss : Tendsto (fun u : ℝ => Real.exp (-π * u ^ 2)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have h : Tendsto (fun u : ℝ => π * u ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop Real.pi_pos
  exact (tendsto_neg_atTop_atBot.comp h).congr fun u => by simp [neg_mul]

theorem integrableOn_of_domB {F : ℝ → ℂ} (hF : Continuous F) (K : ℝ) (n : ℕ) (M : ℝ)
    (hb : ∀ u, 0 ≤ u → ‖F u‖ ≤ K * domB n M u) : IntegrableOn F (Ioi 0) := by
  refine ((integrable_gauss.const_mul
    (K * Real.exp (-thetaA n) * Real.exp (M ^ 2 / (4 * π)))).integrableOn).mono'
    hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have := hb u (le_of_lt hu)
  simp only [domB] at this
  exact this.trans (le_of_eq (by ring))

theorem tendsto_of_domB {F : ℝ → ℂ} (K : ℝ) (n : ℕ) (M : ℝ)
    (hb : ∀ u, 0 ≤ u → ‖F u‖ ≤ K * domB n M u) : Tendsto F atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (by simpa using (tendsto_gauss.const_mul
    (K * Real.exp (-thetaA n) * Real.exp (M ^ 2 / (4 * π)))))
  filter_upwards [eventually_ge_atTop 0] with u hu
  have := hb u hu
  simp only [domB] at this
  refine this.trans (le_of_eq ?_)
  simp only [neg_mul]
  ring

/-! ### Two integrations by parts per term -/

theorem hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (c * x)) (c * cexp (c * x)) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul c).cexp
  exact h.congr_deriv (by simp; ring)

theorem continuous_cexp_mul (c : ℂ) : Continuous fun x : ℝ => cexp (c * x) := by fun_prop

theorem term_ibp (n : ℕ) (c : ℂ) :
    ∫ u in Ioi (0 : ℝ), cexp (c * u) * (phiN n u : ℂ) =
      -(thetaG' n 0 : ℂ) + c * thetaG n 0 +
        (c ^ 2 - 1/4) * ∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaG n u : ℂ) := by
  have cE := continuous_cexp_mul c
  have i0 : IntegrableOn (fun u : ℝ => cexp (c * u) * (thetaG n u : ℂ)) (Ioi 0) :=
    integrableOn_of_domB (cE.mul (continuous_ofReal.comp (continuous_thetaG n))) 1 n _
      fun u hu => by simpa using norm_le_g n c hu
  have i1 : IntegrableOn (fun u : ℝ => cexp (c * u) * (thetaG' n u : ℂ)) (Ioi 0) :=
    integrableOn_of_domB (cE.mul (continuous_ofReal.comp (continuous_thetaG' n))) _ n _
      fun u hu => norm_le_g' n c hu
  have i2 : IntegrableOn (fun u : ℝ => cexp (c * u) * (thetaG'' n u : ℂ)) (Ioi 0) :=
    integrableOn_of_domB (cE.mul (continuous_ofReal.comp (continuous_thetaG'' n))) _ n _
      fun u hu => norm_le_g'' n c hu
  have ibp1 := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun x : ℝ => cexp (c * x)) (u' := fun x => c * cexp (c * x))
    (v := fun x : ℝ => (thetaG' n x : ℂ)) (v' := fun x => (thetaG'' n x : ℂ))
    (a' := (thetaG' n 0 : ℂ)) (b' := 0)
    (fun x _ => hasDerivAt_cexp_mul c x) (fun x _ => (hasDerivAt_thetaG' n x).ofReal_comp)
    i2 (by rw [Pi.mul_def]; simp only [mul_assoc]; exact i1.const_mul c)
    (by
      have := ((cE.mul (continuous_ofReal.comp (continuous_thetaG' n))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Pi.mul_def, Function.comp_def] using this)
    (tendsto_of_domB _ n _ fun u hu => norm_le_g' n c hu)
  have ibp2 := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun x : ℝ => cexp (c * x)) (u' := fun x => c * cexp (c * x))
    (v := fun x : ℝ => (thetaG n x : ℂ)) (v' := fun x => (thetaG' n x : ℂ))
    (a' := (thetaG n 0 : ℂ)) (b' := 0)
    (fun x _ => hasDerivAt_cexp_mul c x) (fun x _ => (hasDerivAt_thetaG n x).ofReal_comp)
    i1 (by rw [Pi.mul_def]; simp only [mul_assoc]; exact i0.const_mul c)
    (by
      have := ((cE.mul (continuous_ofReal.comp (continuous_thetaG n))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Pi.mul_def, Function.comp_def] using this)
    (tendsto_of_domB 1 n _ fun u hu => by simpa using norm_le_g n c hu)
  have hc1 : ∫ x in Ioi (0 : ℝ), c * cexp (c * x) * (thetaG' n x : ℂ) =
      c * ∫ x in Ioi (0 : ℝ), cexp (c * x) * (thetaG' n x : ℂ) := by
    rw [← integral_const_mul]; simp only [mul_assoc]
  have hc2 : ∫ x in Ioi (0 : ℝ), c * cexp (c * x) * (thetaG n x : ℂ) =
      c * ∫ x in Ioi (0 : ℝ), cexp (c * x) * (thetaG n x : ℂ) := by
    rw [← integral_const_mul]; simp only [mul_assoc]
  rw [hc1] at ibp1
  rw [hc2] at ibp2
  have hsplit : ∫ u in Ioi (0 : ℝ), cexp (c * u) * (phiN n u : ℂ) =
      (∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaG'' n u : ℂ)) -
        1/4 * ∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaG n u : ℂ) := by
    rw [← integral_const_mul, ← integral_sub i2 (i0.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [phiN_eq, ofReal_sub, ofReal_div, ofReal_ofNat]
    ring
  rw [hsplit, ibp1, ibp2]
  ring

/-! ### Summing over `n` -/

theorem summable_expA : Summable fun n => Real.exp (-thetaA n) :=
  (HurwitzKernelBounds.summable_f_nat 0 1 one_pos).congr fun n => by
    simp only [HurwitzKernelBounds.f_nat, pow_zero, one_mul, mul_one, thetaA, neg_mul]

theorem summable_coef :
    Summable fun n => (6 * thetaA n + 4 * thetaA n ^ 2) * Real.exp (-thetaA n) :=
  (((HurwitzKernelBounds.summable_f_nat 2 1 one_pos).mul_left (6 * π)).add
    ((HurwitzKernelBounds.summable_f_nat 4 1 one_pos).mul_left (4 * π ^ 2))).congr fun n => by
    simp only [HurwitzKernelBounds.f_nat, mul_one, thetaA, neg_mul]
    ring

theorem summable_aexpA : Summable fun n => thetaA n * Real.exp (-thetaA n) :=
  ((HurwitzKernelBounds.summable_f_nat 2 1 one_pos).mul_left π).congr fun n => by
    simp only [HurwitzKernelBounds.f_nat, mul_one, thetaA, neg_mul]
    ring

theorem thetaG_zero (n : ℕ) : thetaG n 0 = Real.exp (-thetaA n) := by simp [thetaG]

theorem thetaG'_zero (n : ℕ) :
    thetaG' n 0 = 1/2 * Real.exp (-thetaA n) - 2 * (thetaA n * Real.exp (-thetaA n)) := by
  simp only [thetaG', thetaG_zero, mul_zero, Real.exp_zero, mul_one]; ring

theorem hasSum_thetaG'_zero : HasSum (fun n => thetaG' n 0) (-1/4) := by
  have hs : Summable fun n => thetaG' n 0 :=
    ((summable_expA.mul_left (1/2)).sub (summable_aexpA.mul_left 2)).congr fun n =>
      (thetaG'_zero n).symm
  simpa [tsum_thetaG'_zero] using hs.hasSum

theorem hasSum_thetaG_zero : HasSum (fun n => thetaG n 0) (thetaF 0) := by
  rw [thetaF_eq_tsum]; exact (summable_thetaG 0).hasSum

/-- The constant `∑ (6a_n + 4a_n²) e^{-a_n}`. -/
noncomputable def coefS : ℝ := ∑' n, (6 * thetaA n + 4 * thetaA n ^ 2) * Real.exp (-thetaA n)

theorem domB_eq (n : ℕ) (M u : ℝ) : domB n M u =
    Real.exp (-thetaA n) * (Real.exp (M ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2)) := by
  rw [domB]; ring

theorem summable_phiN {u : ℝ} (hu : 0 ≤ u) : Summable fun n => phiN n u := by
  refine Summable.of_norm_bounded (summable_coef.mul_right
    (Real.exp ((‖(0 : ℂ)‖ + 9/2) ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2))) fun n => ?_
  have := norm_le_phi n 0 hu
  simp only [zero_mul, Complex.exp_zero, one_mul, Complex.norm_real] at this
  refine this.trans (le_of_eq ?_)
  rw [domB_eq]; ring

theorem hasSum_phi_point (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n => cexp (c * u) * (phiN n u : ℂ)) (cexp (c * u) * (polyaPhi u : ℂ)) := by
  have h := (hasSum_ofReal.mpr (summable_phiN hu).hasSum).mul_left (cexp (c * u))
  simpa [polyaPhi, abs_of_nonneg hu] using h

theorem norm_polya_le (c : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖cexp (c * u) * (polyaPhi u : ℂ)‖ ≤
      coefS * (Real.exp ((‖c‖ + 9/2) ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2)) :=
  (hasSum_phi_point c hu).norm_le_of_bounded
    (summable_coef.hasSum.mul_right _) fun n =>
      (norm_le_phi n c hu).trans (le_of_eq (by rw [domB_eq]; ring))

theorem hasSum_J (c : ℂ) :
    HasSum (fun n => ∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaG n u : ℂ))
      (∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaF u : ℂ)) := by
  set M := ‖c‖ + 9/2
  refine hasSum_integral_of_dominated_convergence (fun n u => domB n M u)
    (fun n => ((continuous_cexp_mul c).mul
      (continuous_ofReal.comp (continuous_thetaG n))).aestronglyMeasurable)
    (fun n => ?_) (ae_of_all _ fun u => ?_) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_le_g n c (le_of_lt hu)
  · exact (summable_expA.mul_right _).congr fun n => (domB_eq n M u).symm
  · have : (fun u => ∑' n, domB n M u) =
        fun u => (∑' n, Real.exp (-thetaA n)) * (Real.exp (M ^ 2 / (4 * π)) *
          Real.exp (-π * u ^ 2)) := by
      funext u; simp_rw [domB_eq]; exact tsum_mul_right
    rw [this]
    exact ((integrable_gauss.const_mul _).const_mul _).restrict
  · refine ae_of_all _ fun u => ?_
    have h := (hasSum_ofReal.mpr (summable_thetaG u).hasSum).mul_left (cexp (c * u))
    simpa [← thetaF_eq_tsum] using h

theorem hasSum_K (c : ℂ) :
    HasSum (fun n => ∫ u in Ioi (0 : ℝ), cexp (c * u) * (phiN n u : ℂ))
      (∫ u in Ioi (0 : ℝ), cexp (c * u) * (polyaPhi u : ℂ)) := by
  set M := ‖c‖ + 9/2
  refine hasSum_integral_of_dominated_convergence
    (fun n u => (6 * thetaA n + 4 * thetaA n ^ 2) * domB n M u)
    (fun n => ((continuous_cexp_mul c).mul
      (continuous_ofReal.comp (continuous_phiN n))).aestronglyMeasurable)
    (fun n => ?_) (ae_of_all _ fun u => ?_) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_le_phi n c (le_of_lt hu)
  · exact (summable_coef.mul_right (Real.exp (M ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2))).congr
      fun n => by rw [domB_eq]; ring
  · have : (fun u => ∑' n, (6 * thetaA n + 4 * thetaA n ^ 2) * domB n M u) =
        fun u => coefS * (Real.exp (M ^ 2 / (4 * π)) * Real.exp (-π * u ^ 2)) := by
      funext u
      rw [coefS, ← tsum_mul_right]
      exact tsum_congr fun n => by rw [domB_eq]; ring
    rw [this]
    exact ((integrable_gauss.const_mul _).const_mul _).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hasSum_phi_point c (le_of_lt hu)

/-- The half-line transform `∫₀^∞ Φ(u) e^{cu} du = 1/4 + c f(0) + (c² - 1/4) J(c)`. -/
theorem integral_polyaPhi_exp (c : ℂ) :
    ∫ u in Ioi (0 : ℝ), cexp (c * u) * (polyaPhi u : ℂ) =
      1/4 + c * thetaF 0 + (c ^ 2 - 1/4) * ∫ u in Ioi (0 : ℝ), cexp (c * u) * (thetaF u : ℂ) := by
  have h := (((hasSum_ofReal.mpr hasSum_thetaG'_zero).neg).add
    ((hasSum_ofReal.mpr hasSum_thetaG_zero).mul_left c)).add ((hasSum_J c).mul_left (c ^ 2 - 1/4))
  have hK := hasSum_K c
  rw [funext fun n => term_ibp n c] at hK
  rw [hK.unique h]
  push_cast
  ring

/-! ### The whole line -/

theorem polyaPhi_neg (u : ℝ) : polyaPhi (-u) = polyaPhi u := by simp [polyaPhi]

theorem continuous_polyaPhi : Continuous polyaPhi := by
  refine continuous_tsum (fun n => (continuous_phiN n).comp continuous_abs)
    (summable_coef.mul_right (Real.exp ((‖(0 : ℂ)‖ + 9/2) ^ 2 / (4 * π)))) fun n u => ?_
  have := norm_le_phi n 0 (abs_nonneg u)
  simp only [zero_mul, Complex.exp_zero, one_mul, Complex.norm_real] at this
  refine this.trans ?_
  rw [domB_eq, ← mul_assoc, mul_assoc _ (Real.exp (-thetaA n))]
  have hg : Real.exp (-π * |u| ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg |u|])
  have hc : 0 ≤ (6 * thetaA n + 4 * thetaA n ^ 2) * Real.exp (-thetaA n) := by
    have := thetaA_pos n; positivity
  calc
    _ = (6 * thetaA n + 4 * thetaA n ^ 2) * Real.exp (-thetaA n) *
          (Real.exp ((‖(0 : ℂ)‖ + 9/2) ^ 2 / (4 * π)) * Real.exp (-π * |u| ^ 2)) := by ring
    _ ≤ (6 * thetaA n + 4 * thetaA n ^ 2) * Real.exp (-thetaA n) *
          (Real.exp ((‖(0 : ℂ)‖ + 9/2) ^ 2 / (4 * π)) * 1) := by gcongr
    _ = _ := by ring

theorem integrable_polya (c : ℂ) : Integrable fun u : ℝ => cexp (c * u) * (polyaPhi u : ℂ) := by
  refine (integrable_gauss.const_mul
    (coefS * Real.exp ((‖c‖ + 9/2) ^ 2 / (4 * π)))).mono'
    ((continuous_cexp_mul c).mul (continuous_ofReal.comp continuous_polyaPhi)).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rcases le_or_gt 0 u with hu | hu
  · exact (norm_polya_le c hu).trans (le_of_eq (by ring))
  · have h := norm_polya_le (-c) (le_of_lt (neg_pos.mpr hu))
    rw [norm_neg, polyaPhi_neg, neg_sq] at h
    have e : cexp (-c * ((-u : ℝ) : ℂ)) = cexp (c * u) := by push_cast; ring_nf
    rw [e] at h
    exact h.trans (le_of_eq (by ring))

/-- **Pólya's identity.** For every complex `z`,
`∫_ℝ Φ(u) e^{izu} du = Ξ(z) = ξ(1/2 + iz)`. -/
theorem polya_fourier (z : ℂ) :
    ∫ u : ℝ, (polyaPhi u : ℂ) * cexp (I * z * u) = riemannXi (1/2 + I * z) := by
  have hF := integrable_polya (I * z)
  have hcomm : (fun u : ℝ => (polyaPhi u : ℂ) * cexp (I * z * u)) =
      fun u : ℝ => cexp (I * z * u) * (polyaPhi u : ℂ) := funext fun u => mul_comm _ _
  have hl : ∫ x in Iic (0 : ℝ), cexp (I * z * x) * (polyaPhi x : ℂ) =
      ∫ x in Ioi (0 : ℝ), cexp (I * z * ((-x : ℝ) : ℂ)) * (polyaPhi (-x) : ℂ) := by
    have := integral_comp_neg_Ioi 0 (fun x : ℝ => cexp (I * z * x) * (polyaPhi x : ℂ))
    rw [neg_zero] at this
    exact this.symm
  rw [hcomm, ← intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn, hl]
  have hneg : ∫ x in Ioi (0 : ℝ), cexp (I * z * ((-x : ℝ) : ℂ)) * (polyaPhi (-x) : ℂ) =
      ∫ x in Ioi (0 : ℝ), cexp ((-(I * z)) * x) * (polyaPhi x : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [polyaPhi_neg]; push_cast; ring_nf
  rw [hneg, integral_polyaPhi_exp, integral_polyaPhi_exp, riemannXi,
    completedRiemannZeta₀_eq_thetaF]
  ring

end ExactZeroDetection
