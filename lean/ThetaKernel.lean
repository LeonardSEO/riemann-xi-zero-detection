import ThetaMellin
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Pólya's kernel and the Fourier representation of `Ξ`.

With `ψ(t) = ∑_{n ≥ 1} e^{-π n² t}` and `f(u) = e^{u/2} ψ(e^{2u})`, the theta
functional equation gives `f(-u) = f(u) + sinh(u/2)`, hence `f'(0) = -1/4`. -/

open Complex MeasureTheory Set Filter Asymptotics HurwitzZeta
open scoped Topology Real

namespace ExactZeroDetection

/-- `a_n = π (n+1)²`. -/
noncomputable def thetaA (n : ℕ) : ℝ := π * ((n : ℝ) + 1) ^ 2

theorem thetaA_pos (n : ℕ) : 0 < thetaA n := by unfold thetaA; positivity

/-- The summand `g_n(u) = e^{u/2} e^{-a_n e^{2u}}` of `f`. -/
noncomputable def thetaG (n : ℕ) (u : ℝ) : ℝ := Real.exp (u / 2 - thetaA n * Real.exp (2 * u))

/-- Its derivative `(1/2 - 2 a_n e^{2u}) g_n(u)`. -/
noncomputable def thetaG' (n : ℕ) (u : ℝ) : ℝ :=
  (1/2 - 2 * thetaA n * Real.exp (2 * u)) * thetaG n u

theorem hasDerivAt_thetaG (n : ℕ) (u : ℝ) : HasDerivAt (thetaG n) (thetaG' n u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u / 2 - thetaA n * Real.exp (2 * u))
      (1/2 - thetaA n * (Real.exp (2 * u) * 2)) u :=
    ((hasDerivAt_id u).div_const 2).sub
      ((((hasDerivAt_id u).const_mul 2).exp).const_mul (thetaA n) |>.congr_deriv (by simp))
  exact h1.exp.congr_deriv (by unfold thetaG' thetaG; ring)

theorem thetaF_eq_tsum (u : ℝ) : thetaF u = ∑' n, thetaG n u := by
  rw [thetaF, thetaPsi, ← tsum_mul_left]
  congr 1
  funext n
  rw [thetaG, sub_eq_add_neg, Real.exp_add, thetaA]
  ring_nf

theorem summable_thetaG (u : ℝ) : Summable fun n => thetaG n u := by
  refine ((summable_thetaPsi (Real.exp_pos (2 * u))).mul_left (Real.exp (u / 2))).congr
    fun n => ?_
  rw [thetaG, sub_eq_add_neg, Real.exp_add, thetaA]
  ring_nf

theorem thetaF_neg (u : ℝ) : thetaF (-u) = thetaF u + Real.sinh (u / 2) := by
  have hfe : evenKernel 0 (Real.exp (2 * -u)) = Real.exp u * evenKernel 0 (Real.exp (2 * u)) := by
    rw [evenKernel_zero_feq (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_mul]
    congr 2 <;> ring_nf
  have hm := evenKernel_zero_sub_one (Real.exp_pos (2 * (-u)))
  have hp := evenKernel_zero_sub_one (Real.exp_pos (2 * u))
  rw [show evenKernel 0 (Real.exp (2 * u)) = 1 + 2 * thetaPsi (Real.exp (2 * u)) by linarith]
    at hfe
  have hu : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hn : Real.exp (-u / 2) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  unfold thetaF
  rw [Real.sinh_eq, show -(u / 2) = -u / 2 by ring]
  have hψ : thetaPsi (Real.exp (2 * -u)) =
      (Real.exp u * (1 + 2 * thetaPsi (Real.exp (2 * u))) - 1) / 2 := by
    linarith [hfe, hm, hp]
  rw [hψ, hu]
  have : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [this]
  have hpos : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- Termwise differentiation of `f` at `0`, on the interval `(-1, 1)`. -/
theorem hasDerivAt_thetaF_zero : HasDerivAt thetaF (∑' n, thetaG' n 0) 0 := by
  let c : ℝ := Real.exp (-2)
  let bound : ℕ → ℝ := fun n =>
    Real.exp (1/2) * (1/2 * HurwitzKernelBounds.f_nat 0 1 c n +
      2 * π * Real.exp 2 * HurwitzKernelBounds.f_nat 2 1 c n)
  have hsum : Summable bound :=
    (((HurwitzKernelBounds.summable_f_nat 0 1 (Real.exp_pos _)).mul_left (1/2)).add
      ((HurwitzKernelBounds.summable_f_nat 2 1 (Real.exp_pos _)).mul_left
        (2 * π * Real.exp 2))).mul_left _
  have hfun : thetaF = fun u => ∑' n, thetaG n u := funext thetaF_eq_tsum
  rw [hfun]
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-1 : ℝ) 1) hsum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_thetaG n y) (fun n y hy => ?_) (y₀ := 0)
    (by norm_num) (summable_thetaG 0) (by norm_num)
  obtain ⟨hy1, hy2⟩ := hy
  have ha := thetaA_pos n
  have he2 : Real.exp (2 * y) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have he2' : c ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  have hy' : Real.exp (y / 2) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by linarith)
  have hg : thetaG n y ≤ Real.exp (1/2) * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * c) := by
    rw [thetaG, sub_eq_add_neg, Real.exp_add]
    apply mul_le_mul hy' _ (Real.exp_pos _).le (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    unfold thetaA
    have : 0 ≤ π * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have hcoef : |1/2 - 2 * thetaA n * Real.exp (2 * y)| ≤
      1/2 + 2 * π * Real.exp 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [abs_le]
    unfold thetaA
    have : 0 ≤ π * ((n : ℝ) + 1) ^ 2 := by positivity
    constructor <;> nlinarith [Real.exp_pos (2 * y)]
  have hgp : 0 < thetaG n y := Real.exp_pos _
  rw [thetaG', Real.norm_eq_abs, abs_mul, abs_of_pos hgp]
  calc
    _ ≤ (1/2 + 2 * π * Real.exp 2 * ((n : ℝ) + 1) ^ 2) *
          (Real.exp (1/2) * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * c)) :=
      mul_le_mul hcoef hg (Real.exp_pos _).le (by positivity)
    _ = bound n := by
      simp only [bound, HurwitzKernelBounds.f_nat, pow_zero, one_mul]
      ring

theorem tsum_thetaG'_zero : ∑' n, thetaG' n 0 = -1/4 := by
  set D := ∑' n, thetaG' n 0
  have hl : HasDerivAt (fun u => thetaF (-u)) (-D) 0 := by
    have h0 : HasDerivAt thetaF D (-0) := by simpa using hasDerivAt_thetaF_zero
    have := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hr : HasDerivAt (fun u => thetaF u + Real.sinh (u / 2)) (D + 1/2) 0 := by
    have hs := (Real.hasDerivAt_sinh ((0 : ℝ) / 2)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
    simp only [id, zero_div, Real.cosh_zero, one_mul] at hs
    exact hasDerivAt_thetaF_zero.add hs
  have heq : (fun u => thetaF (-u)) = fun u => thetaF u + Real.sinh (u / 2) :=
    funext thetaF_neg
  rw [heq] at hl
  have := hl.unique hr
  linarith

end ExactZeroDetection
