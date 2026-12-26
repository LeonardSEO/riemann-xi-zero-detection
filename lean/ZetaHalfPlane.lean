import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries

/-! Uniform bounds for `ζ` and `1/ζ` on a closed half-plane `Re s ≥ σ₁ > 1`. -/

open Complex

namespace ExactZeroDetection

/-- The real majorant `∑ n^{-σ}`. Its `n = 0` term is `0`. -/
noncomputable def zetaMajorant (σ : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-σ)

theorem summable_majorant {σ : ℝ} (hσ : 1 < σ) : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
  Real.summable_nat_rpow.mpr (by linarith)

/-- A coefficient of modulus at most one gives an L-series term bounded by
the majorant term at every smaller real exponent. -/
theorem norm_term_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} {σ : ℝ}
    (hs : σ ≤ s.re) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ (n : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.rpow_nonneg le_rfl (-σ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn.ne', norm_div,
    norm_natCast_cpow_of_pos hn, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  calc
    _ ≤ 1 * (n : ℝ) ^ (-s.re) := by gcongr; exact hf n
    _ ≤ _ := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

theorem norm_LSeries_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} {σ : ℝ}
    (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖∑' n, LSeries.term f s n‖ ≤ zetaMajorant σ := by
  have hsum := summable_majorant hσ
  have hb := norm_term_le hf hs
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb)).trans
    (Summable.tsum_le_tsum hb (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb) hsum)

theorem norm_riemannZeta_le {s : ℂ} {σ : ℝ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖riemannZeta s‖ ≤ zetaMajorant σ := by
  have h1 : 1 < s.re := hσ.trans_le hs
  rw [← LSeries_one_eq_riemannZeta h1]
  exact norm_LSeries_le (f := 1) (fun n => by simp) hσ hs

theorem norm_inv_riemannZeta_le {s : ℂ} {σ : ℝ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ zetaMajorant σ := by
  have h1 : 1 < s.re := hσ.trans_le hs
  have hi := LSeries_one_mul_Lseries_moebius h1
  rw [LSeries_one_eq_riemannZeta h1] at hi
  rw [← eq_inv_of_mul_eq_one_right hi]
  exact norm_LSeries_le (fun n => by
    rcases ArithmeticFunction.abs_moebius_le_one (n := n) with h
    simpa [← Int.cast_abs] using (show ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 by exact_mod_cast h)) hσ hs

end ExactZeroDetection
