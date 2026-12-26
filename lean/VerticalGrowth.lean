import DiskInterpolation
import Subpower
import LogBranch
import ZetaHalfPlane
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! The reciprocal-zeta vertical growth estimate of the addendum.

If `ζ` has no zeros in `Re s > 1/2 + a`, then for every `b > a` and `η > 0`,
`|1/ζ(σ+it)| ≪ (1+|t|)^η` uniformly for `1/2 + b ≤ σ ≤ 3/2`.
The argument is the addendum's: a branch of `log ζ` on a disk centred at `2+it`,
Borel–Carathéodory on two radii, and Hadamard's three circles. -/

open Metric Set Complex Filter

namespace ExactZeroDetection

/-- Polynomial vertical growth of `ζ` on the strip `σ₀ ≤ Re s ≤ 4`, away from
the real axis. -/
def ZetaStripGrowth (σ₀ : ℝ) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ K

/-- `Re (log ζ) = log |ζ|` for any branch. -/
theorem re_eq_log_norm {L : ℂ} {z : ℂ} (h : exp L = z) : L.re = Real.log ‖z‖ := by
  rw [← h, Complex.norm_exp, Real.log_exp]

/-- The branch at the centre `2 + it` is bounded independently of `t`. -/
theorem norm_log_zeta_centre (t : ℝ) :
    ‖Complex.log (riemannZeta ⟨2, t⟩)‖ ≤ Real.log (zetaMajorant 2) + Real.pi := by
  set z := riemannZeta ⟨2, t⟩
  have hre : (1 : ℝ) < (⟨2, t⟩ : ℂ).re := by norm_num
  have hz : z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hup : ‖z‖ ≤ zetaMajorant 2 := norm_riemannZeta_le (by norm_num) le_rfl
  have hinv : ‖z‖⁻¹ ≤ zetaMajorant 2 := by
    simpa [norm_inv] using norm_inv_riemannZeta_le (s := ⟨2, t⟩) (by norm_num) le_rfl
  have hlog : |Real.log ‖z‖| ≤ Real.log (zetaMajorant 2) := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (inv_pos.mpr hpos) hinv
      rw [Real.log_inv] at this
      linarith
    · exact Real.log_le_log hpos hup
  calc
    _ ≤ |(Complex.log z).re| + |(Complex.log z).im| := norm_le_abs_re_add_abs_im _
    _ ≤ _ := by
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add hlog (abs_arg_le_pi z)

/-- Radii of the disks centred at `2 + it`: the three-circle outer circle
`midR`, and the Borel–Carathéodory disk `outerR`, with
`3/2 - b < midR < outerR < 3/2 - a`. -/
noncomputable def outerR (a b : ℝ) : ℝ := 3/2 - b/3 - 2*a/3
noncomputable def midR (a b : ℝ) : ℝ := 3/2 - 2*b/3 - a/3

/-- The centre value of the branch. -/
noncomputable def centreConst : ℝ := Real.log (zetaMajorant 2) + Real.pi

/-- The inner-circle bound `|log ζ| ≤ innerConst` on `|s - (2+it)| = 1/2`. -/
noncomputable def innerConst : ℝ :=
  4 * (|Real.log (zetaMajorant (5/4))| + 1) + 5 * centreConst

/-- The outer-circle bound at height `t`, of order `log |t|`. -/
noncomputable def outerConst (a b C K t : ℝ) : ℝ :=
  2 * (|Real.log C| + K * Real.log (3 + |t|) + 1) * midR a b / (outerR a b - midR a b) +
    centreConst * (outerR a b + midR a b) / (outerR a b - midR a b)

/-- The three-circle exponent of a point at distance `‖w‖` from the centre. -/
noncomputable def circleExp (a b : ℝ) (w : ℂ) : ℝ :=
  (Real.log ‖w‖ - Real.log (1/2)) / (Real.log (midR a b) - Real.log (1/2))

theorem centreConst_nonneg : 0 ≤ centreConst :=
  (norm_nonneg _).trans (norm_log_zeta_centre 0)

/-- One height. The branch of `log ζ` on the disk of radius `outerR` is bounded
on the inner circle by Borel–Carathéodory and the half-plane bounds, on the outer
circle by Borel–Carathéodory and the strip growth, and in between by three circles. -/
theorem reciprocal_bound_at_height {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0)
    {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hg : ∀ s : ℂ, 1/2 + a ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ K)
    {t : ℝ} (ht : 3 ≤ |t|) {w : ℂ} (hw : 1/2 ≤ ‖w‖) (hw' : ‖w‖ ≤ midR a b) :
    ‖reciprocalZeta (⟨2, t⟩ + w)‖ ≤ Real.exp (innerConst ^ (1 - circleExp a b w) *
      outerConst a b C K t ^ circleExp a b w) := by
  set c : ℂ := ⟨2, t⟩ with hc
  set Rb := outerR a b with hRb
  set Ro := midR a b with hRo
  have hRb1 : 1 < Rb := by simp only [hRb, outerR]; linarith
  have hRb2 : Rb < 3/2 := by simp only [hRb, outerR]; linarith
  have hRab : 1/2 + a < 2 - Rb := by simp only [hRb, outerR]; linarith
  have hRo1 : 1/2 < Ro := by simp only [hRo, midR]; linarith
  have hRoRb : Ro < Rb := by simp only [hRo, hRb, midR, outerR]; linarith
  -- points of the big disk
  have hpt : ∀ u : ℂ, ‖u‖ < Rb → 2 - Rb < (c + u).re ∧ (c + u).re ≤ 4 ∧
      1 ≤ |(c + u).im| ∧ |(c + u).im| ≤ |t| + 2 := by
    intro u hu
    have h1 := Complex.abs_re_le_norm u
    have h2 := Complex.abs_im_le_norm u
    have e1 : (c + u).re = 2 + u.re := by simp [hc]
    have e2 : (c + u).im = t + u.im := by simp [hc]
    rw [e1, e2]
    refine ⟨by linarith [neg_abs_le u.re], by linarith [le_abs_self u.re], ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub t (-u.im)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    · have := abs_add_le t u.im
      linarith
  have hmem : ∀ u : ℂ, u ∈ ball (0 : ℂ) Rb → c + u ∈ ball c Rb := by
    intro u hu
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hdz : DifferentiableOn ℂ riemannZeta (ball c Rb) := by
    intro z hz
    have hu : ‖z - c‖ < Rb := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h := (hpt (z - c) hu).2.2.1
    rw [add_sub_cancel] at h
    have hz1 : z ≠ 1 := by
      rintro rfl
      norm_num at h
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hnz : ∀ z ∈ ball c Rb, riemannZeta z ≠ 0 := by
    intro z hz
    have hu : ‖z - c‖ < Rb := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h := (hpt (z - c) hu).1
    rw [add_sub_cancel] at h
    exact hzf z (by linarith)
  obtain ⟨L, hLd, hLexp, hLc⟩ := exists_log_on_ball (by linarith) hdz hnz
  set f : ℂ → ℂ := fun u => L (c + u) with hf
  have hfd : DifferentiableOn ℂ f (ball 0 Rb) :=
    hLd.comp (by fun_prop) (fun u hu => hmem u hu)
  have hfexp : ∀ u ∈ ball (0 : ℂ) Rb, exp (f u) = riemannZeta (c + u) :=
    fun u hu => hLexp _ (hmem u hu)
  have hfre : ∀ u ∈ ball (0 : ℂ) Rb, (f u).re = Real.log ‖riemannZeta (c + u)‖ :=
    fun u hu => re_eq_log_norm (hfexp u hu)
  have hf0 : ‖f 0‖ ≤ centreConst := by
    show ‖L (c + 0)‖ ≤ _
    rw [add_zero, hLc]
    exact norm_log_zeta_centre t
  -- inner circle
  have hin : ∀ z : ℂ, ‖z‖ = Real.exp (Real.log (1/2)) → ‖f z‖ ≤ innerConst := by
    intro z hz
    rw [Real.exp_log (by norm_num)] at hz
    set M₀ := |Real.log (zetaMajorant (5/4))| + 1
    have hmaps : MapsTo f (ball 0 (3/4)) {z | z.re ≤ M₀} := by
      intro u hu
      have hu' : ‖u‖ < 3/4 := by simpa using hu
      have hub : u ∈ ball (0 : ℂ) Rb := by simp; linarith
      have hre : 5/4 ≤ (c + u).re := by
        have := neg_abs_le u.re
        have := Complex.abs_re_le_norm u
        simp [hc]; linarith
      change (f u).re ≤ M₀
      rw [hfre u hub]
      have hpos : 0 < ‖riemannZeta (c + u)‖ := norm_pos_iff.mpr (hnz _ (hmem u hub))
      calc
        _ ≤ Real.log (zetaMajorant (5/4)) :=
          Real.log_le_log hpos (norm_riemannZeta_le (by norm_num) hre)
        _ ≤ M₀ := by have := le_abs_self (Real.log (zetaMajorant (5/4))); linarith
    have hbc := Complex.borelCaratheodory (by positivity) (hfd.mono (ball_subset_ball (by linarith)))
      hmaps (by norm_num : (0 : ℝ) < 3/4) (show z ∈ ball (0 : ℂ) (3/4) by simp [hz]; norm_num)
    rw [hz] at hbc
    have : ‖f 0‖ * (3/4 + 1/2) / (3/4 - 1/2) ≤ centreConst * 5 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [norm_nonneg (f 0)]
    unfold innerConst
    calc
      _ ≤ _ := hbc
      _ ≤ 4 * M₀ + 5 * centreConst := by
        have e : 2 * M₀ * (1/2 : ℝ) / (3/4 - 1/2) = 4 * M₀ := by ring
        rw [e]; linarith
  -- outer circle
  have hout : ∀ z : ℂ, ‖z‖ = Real.exp (Real.log Ro) → ‖f z‖ ≤ outerConst a b C K t := by
    intro z hz
    rw [Real.exp_log (by linarith)] at hz
    set M := |Real.log C| + K * Real.log (3 + |t|) + 1 with hM
    have hlog3 : 0 ≤ Real.log (3 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hMpos : 0 < M := by
      have := abs_nonneg (Real.log C)
      have := mul_nonneg hK hlog3
      linarith
    have hmaps : MapsTo f (ball 0 Rb) {z | z.re ≤ M} := by
      intro u hu
      have hu' : ‖u‖ < Rb := by simpa using hu
      obtain ⟨h1, h2, h3, h4⟩ := hpt u hu'
      change (f u).re ≤ M
      rw [hfre u hu]
      have hpos : 0 < ‖riemannZeta (c + u)‖ := norm_pos_iff.mpr (hnz _ (hmem u hu))
      have hgu := hg (c + u) (by linarith) h2 h3
      have hbase : 0 < 1 + |(c + u).im| := by linarith [abs_nonneg (c + u).im]
      calc
        _ ≤ Real.log (C * (1 + |(c + u).im|) ^ K) := Real.log_le_log hpos hgu
        _ = Real.log C + K * Real.log (1 + |(c + u).im|) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hbase K).ne', Real.log_rpow hbase]
        _ ≤ |Real.log C| + K * Real.log (3 + |t|) :=
          add_le_add (le_abs_self _)
            (mul_le_mul_of_nonneg_left (Real.log_le_log hbase (by linarith)) hK)
        _ ≤ M := by linarith
    have hbc := Complex.borelCaratheodory hMpos hfd hmaps (by linarith)
      (show z ∈ ball (0 : ℂ) Rb by simp [hz]; linarith)
    rw [hz] at hbc
    refine hbc.trans ?_
    unfold outerConst
    rw [← hRb, ← hRo]
    gcongr
  -- three circles
  have hwRb : w ∈ ball (0 : ℂ) Rb := by simp; linarith
  have h3 := reciprocal_bound_on_disk (L := f) (c := c) (l := Real.log (1/2)) (r := Real.log Ro)
    (A := innerConst) (B := outerConst a b C K t)
    (Real.log_lt_log (by norm_num) hRo1)
    (hfd.mono (by rw [Real.exp_log (by linarith)]; exact closedBall_subset_ball hRoRb))
    hin hout (by rw [Real.exp_log (by norm_num)]; exact hw)
    (by rw [Real.exp_log (by linarith)]; exact hw') (hfexp w hwRb)
  simpa [circleExp, hRo] using h3

/-- Large heights: the three-circle estimate at one height `t`. -/
theorem reciprocal_bound_large {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hη : 0 < η)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0)
    (hgr : ZetaStripGrowth (1/2 + a)) :
    ∃ T C : ℝ, ∀ s : ℂ, 1/2 + b ≤ s.re → s.re ≤ 3/2 → T ≤ |s.im| →
      ‖reciprocalZeta s‖ ≤ C * (1 + |s.im|) ^ η := by
  obtain ⟨C, K, hC, hK, hg⟩ := hgr
  set Rb := outerR a b with hRb
  set Ro := midR a b with hRo
  have hRo1 : 1/2 < Ro := by simp only [hRo, midR]; linarith
  have hRoRb : Ro < Rb := by simp only [hRo, hRb, midR, outerR]; linarith
  have hRo2 : 3/2 - b < Ro := by simp only [hRo, midR]; linarith
  have hden : 0 < Real.log Ro - Real.log (1/2) :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) hRo1)
  set kmax := (Real.log (3/2 - b) - Real.log (1/2)) / (Real.log Ro - Real.log (1/2))
  have hkmax : kmax < 1 := by
    rw [div_lt_one hden]
    have := Real.log_lt_log (by linarith) hRo2
    linarith
  set α := 2 * Ro / (Rb - Ro)
  set β := centreConst * (Rb + Ro) / (Rb - Ro)
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg centreConst_nonneg (by linarith)) (by linarith)
  set Cb := α * (|Real.log C| + K + 1) + β
  have hB : ∀ t : ℝ, 1 ≤ Real.log (3 + |t|) →
      0 ≤ outerConst a b C K t ∧ outerConst a b C K t ≤ Cb * Real.log (3 + |t|) := by
    intro t hL
    have e : outerConst a b C K t = α * (|Real.log C| + K * Real.log (3 + |t|) + 1) + β := by
      simp only [outerConst, ← hRb, ← hRo, α, β]; ring
    rw [e]
    have h1 := abs_nonneg (Real.log C)
    have h2 : 0 ≤ K * Real.log (3 + |t|) := mul_nonneg hK (by linarith)
    refine ⟨by positivity, ?_⟩
    have h3 : |Real.log C| + K * Real.log (3 + |t|) + 1 ≤
        (|Real.log C| + K + 1) * Real.log (3 + |t|) := by nlinarith
    calc
      _ ≤ α * ((|Real.log C| + K + 1) * Real.log (3 + |t|)) + β * Real.log (3 + |t|) := by
        gcongr
        nlinarith
      _ = Cb * Real.log (3 + |t|) := by ring
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (log_interpolation_loss (A := max innerConst 1)
    (C := max Cb 1) (le_max_right _ _) (le_max_right _ _) hkmax hη)
  refine ⟨max 3 (Real.exp (max L₀ 1)), 3 ^ η, fun s hs1 hs2 hT => ?_⟩
  set t := s.im with ht
  have ht3 : 3 ≤ |t| := (le_max_left _ _).trans hT
  have htexp : Real.exp (max L₀ 1) ≤ |t| := (le_max_right _ _).trans hT
  set Lt := Real.log (3 + |t|) with hLtdef
  have hLt : max L₀ 1 ≤ Lt :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  set w : ℂ := ((s.re - 2 : ℝ) : ℂ) with hwdef
  have hsw : (⟨2, t⟩ : ℂ) + w = s := Complex.ext (by simp [w]) (by simp [w, t])
  have hnw : ‖w‖ = 2 - s.re := by
    rw [hwdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hw1 : 1/2 ≤ ‖w‖ := by rw [hnw]; linarith
  have hw3 : ‖w‖ ≤ 3/2 - b := by rw [hnw]; linarith
  have hw2 : ‖w‖ ≤ Ro := hw3.trans hRo2.le
  have key := reciprocal_bound_at_height ha hab hb hzf hC hK hg ht3 hw1 hw2
  rw [hsw] at key
  set k := circleExp a b w with hk
  have hk0 : 0 ≤ k :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log (by norm_num) hw1)) hden.le
  have hk1 : k ≤ kmax :=
    div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log (by linarith) hw3) _) hden.le
  have hinner0 : 0 ≤ innerConst := by
    have := centreConst_nonneg
    have := abs_nonneg (Real.log (zetaMajorant (5/4)))
    unfold innerConst
    linarith
  obtain ⟨hB0, hBle⟩ := hB t ((le_max_right _ _).trans hLt)
  have hLt0 : 0 ≤ Lt := by linarith [le_max_right L₀ 1]
  have hloss := hL₀ Lt ((le_max_left _ _).trans hLt) k ⟨hk0, hk1⟩
  have hprod : innerConst ^ (1 - k) * outerConst a b C K t ^ k ≤ η * Lt := by
    refine le_trans ?_ hloss
    apply mul_le_mul
    · exact Real.rpow_le_rpow hinner0 (le_max_left _ _) (by linarith)
    · exact Real.rpow_le_rpow hB0
        (hBle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLt0)) hk0
    · exact Real.rpow_nonneg hB0 _
    · exact Real.rpow_nonneg (by positivity) _
  have hpos : (0 : ℝ) < 3 + |t| := by positivity
  calc
    ‖reciprocalZeta s‖ ≤ Real.exp (η * Lt) := key.trans (Real.exp_le_exp.mpr hprod)
    _ = (3 + |t|) ^ η := by rw [Real.rpow_def_of_pos hpos, mul_comm]
    _ ≤ (3 * (1 + |t|)) ^ η := by
      gcongr
      linarith [abs_nonneg t]
    _ = 3 ^ η * (1 + |t|) ^ η := Real.mul_rpow (by norm_num) (by positivity)

/-- Bounded heights: continuity on a compact rectangle. -/
theorem reciprocal_bound_small {a b T : ℝ} (hab : a < b)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ s : ℂ, 1/2 + b ≤ s.re → s.re ≤ 3/2 → |s.im| ≤ T →
      ‖reciprocalZeta s‖ ≤ C := by
  let S : Set ℂ := Icc (1/2 + b) (3/2) ×ℂ Icc (-T) T
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn reciprocalZeta S := by
    intro s hs
    have hre : 1/2 + a < s.re := by
      have := (mem_reProdIm.mp hs).1.1
      linarith
    exact (reciprocalZeta_differentiableAt (hzf s hre)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  exact ⟨C, fun s h1 h2 h3 => hC s (mem_reProdIm.mpr ⟨⟨h1, h2⟩, abs_le.mp h3⟩)⟩

/-- The addendum's vertical growth estimate for `1/ζ`. Only a zero-free
half-plane at the one fixed exponent `a` and polynomial strip growth of `ζ`
are assumed; the Riemann hypothesis is not. -/
theorem reciprocalZeta_vertical_growth {a b η : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1/2) (hη : 0 < η)
    (hzf : ∀ s : ℂ, 1/2 + a < s.re → riemannZeta s ≠ 0)
    (hgr : ZetaStripGrowth (1/2 + a)) :
    ∃ C : ℝ, ∀ s : ℂ, 1/2 + b ≤ s.re → s.re ≤ 3/2 →
      ‖reciprocalZeta s‖ ≤ C * (1 + |s.im|) ^ η := by
  obtain ⟨T, C₁, h₁⟩ := reciprocal_bound_large ha hab hb hη hzf hgr
  obtain ⟨C₂, h₂⟩ := reciprocal_bound_small (T := T) hab hzf
  refine ⟨max C₁ C₂, fun s hs hs' => ?_⟩
  have hp : 1 ≤ (1 + |s.im|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη.le
  rcases le_or_gt T |s.im| with hT | hT
  · exact (h₁ s hs hs' hT).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · calc
      _ ≤ C₂ := h₂ s hs hs' hT.le
      _ ≤ max C₁ C₂ := le_max_right _ _
      _ ≤ max C₁ C₂ * (1 + |s.im|) ^ η := by
        have h0 : 0 ≤ max C₁ C₂ := (norm_nonneg _).trans ((h₂ s hs hs' hT.le).trans (le_max_right _ _))
        exact le_mul_of_one_le_right h0 hp

end ExactZeroDetection
