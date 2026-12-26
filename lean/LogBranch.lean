import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Metric Set Complex

namespace ExactZeroDetection

/-- A holomorphic branch of `log f` on a disk where `f` has no zeros,
normalised by the principal value at the centre. It is the primitive of
`f'/f`, shifted so that `exp` recovers `f`. -/
theorem exists_log_on_ball {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (h0 : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c r) ∧
      (∀ z ∈ ball c r, exp (L z) = f z) ∧ L c = log (f c) := by
  have hdf : DifferentiableOn ℂ (deriv f) (ball c r) := hf.deriv isOpen_ball
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) := hdf.div hf h0
  obtain ⟨g, hg⟩ := hq.isExactOn_ball
  have hgd : DifferentiableOn ℂ g (ball c r) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  let F := fun z => f z * exp (-(g z))
  have hFd : DifferentiableOn ℂ F (ball c r) := hf.mul hgd.neg.cexp
  have hF' : EqOn (deriv F) 0 (ball c r) := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd : HasDerivAt F (deriv f z * exp (-(g z)) +
        f z * (exp (-(g z)) * -(deriv f z / f z))) z :=
      hfz.mul (hg z hz).neg.cexp
    rw [hd.deriv, Pi.zero_apply]
    field_simp [h0 z hz]
    ring
  have hc : c ∈ ball c r := mem_ball_self hr
  obtain ⟨K, hK⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball c r).isPreconnected hFd hF'
  refine ⟨fun z => g z - g c + log (f c), (hgd.sub_const _).add_const _, ?_, by simp⟩
  intro z hz
  have e : f z * exp (-(g z)) = f c * exp (-(g c)) := (hK z hz).trans (hK c hc).symm
  rw [exp_add, exp_sub, exp_log (h0 c hc)]
  have hz' : f z = f c * exp (-(g c)) * exp (g z) := by
    rw [← e, mul_assoc, ← exp_add]; simp
  rw [hz', exp_neg]
  field_simp

end ExactZeroDetection
