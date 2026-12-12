import Target
import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

open MeasureTheory Set NullConeGravity
open scoped InnerProductSpace ComplexConjugate ENNReal
open D5.S3.Analytic.Fourier.CauchyCornerTrace (denom)
open D5.S3.Analytic.Fourier.CauchyCornerThin.Rows
open D5.S3.Analytic.Fourier.CauchyCornerThinCorrection.Moments

noncomputable section

namespace CornerMoments

private abbrev vol : Measure ℝ := volume

theorem formula {J : Set ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hJ : (∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) :
    let d := ∫ y in J, ‖cauchyThinP y‖ ^ 2
    let z := ∫ y in J, star (cauchyThinQ y) * cauchyThinP y
    (z.re / θ + Real.sqrt (d / θ - ‖z‖ ^ 2 / θ ^ 2) / Real.sqrt 3) / 2 =
      (-Real.sin θ ^ 2 + Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ) := by
  have hm : MeasurableSet J := by
    rcases hJ with ⟨s, _, rfl, _⟩ | ⟨rfl, _⟩
    · exact measurableSet_Ioo
    · exact measurableSet_Ioi
  have hB : (∫ y in J, (1 + y ^ 2)⁻¹) = θ := by
    rcases hJ with ⟨s, hs, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
        integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    · rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  obtain ⟨hq, _⟩ := inputFactor_norm hm hB
  let b : ℝ → ℂ := fun y => (denom 1 0 y)⁻¹
  let k : ℝ → ℂ := fun y => inputFactor J y * b y
  have hb : MemLp b ∞ vol := by
    have hmeas : Measurable b := by
      unfold b denom
      fun_prop
    refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun y => ?_)
    change ‖(denom 1 0 y)⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (denom_zero_row_norm y)
  have hp : MemLp k 2 vol := hq.mul hb
  let q := hq.star.toLp _
  let p := (-Complex.I) • hp.star.toLp _
  obtain ⟨_, hD, hZre, hZim⟩ := cauchy_input_moments hJ hq hp
  change ‖p‖ ^ 2 = _ at hD
  change (⟪q, p⟫_ℂ).re = _ at hZre
  change (⟪q, p⟫_ℂ).im = -‖p‖ ^ 2 at hZim
  have hbq (y : ℝ) : b y = cauchyThinQ y := by simp [b, denom, cauchyThinQ]
  have hin (y : ℝ) (hy : y ∈ J) : inputFactor J y = b y := by
    simp only [inputFactor, indicator_of_mem hy, b]
  have hd : (∫ y in J, ‖cauchyThinP y‖ ^ 2) = ‖p‖ ^ 2 := by
    change _ = ‖(-Complex.I) • hp.star.toLp _‖ ^ 2
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, KernelSections.section_norm vol hp,
      ← integral_indicator hm]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      change ‖cauchyThinP y‖ ^ 2 = ‖inputFactor J y * b y‖ ^ 2
      rw [hin y hy, cauchyThinP, ← hbq y, norm_mul, Complex.norm_I, one_mul,
        pow_two (b y)]
    · simp [hy, k, inputFactor]
  have hz : (∫ y in J, star (cauchyThinQ y) * cauchyThinP y) = conj ⟪q, p⟫_ℂ := by
    change _ = conj ⟪hq.star.toLp _, (-Complex.I) • hp.star.toLp _⟫_ℂ
    rw [inner_smul_right, KernelSections.section_inner vol hq]
    change _ = conj ((-Complex.I) * (∫ y, inputFactor J y * (hp.star.toLp _) y))
    rw [← integral_const_mul, ← integral_conj, ← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [hp.star.coeFn_toLp] with y hy
    change _ = conj ((-Complex.I) * (inputFactor J y * (hp.star.toLp _) y))
    rw [hy]
    by_cases hmem : y ∈ J
    · rw [indicator_of_mem hmem, cauchyThinP, ← hbq y]
      change star (b y) * (Complex.I * b y ^ 2) =
        conj ((-Complex.I) * (inputFactor J y * star (inputFactor J y * b y)))
      rw [hin y hmem]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    · simp [hmem, inputFactor]
  let Z := ⟪q, p⟫_ℂ
  let D := (θ + Real.sin θ * Real.cos θ) / 2
  have hdisc : θ * D - ‖Z‖ ^ 2 = (θ ^ 2 - Real.sin θ ^ 2) / 4 := by
    change Z.re = _ at hZre
    change Z.im = _ at hZim
    rw [Complex.sq_norm, Complex.normSq_apply, hZre, hZim, hD]
    dsimp [D]
    linear_combination -(Real.sin θ ^ 2 / 4) * Real.sin_sq_add_cos_sq θ
  dsimp only
  rw [hd, hz, Complex.conj_re, hZre, RCLike.norm_conj, hD]
  change ((-Real.sin θ ^ 2 / 2) / θ +
    Real.sqrt (D / θ - ‖Z‖ ^ 2 / θ ^ 2) / Real.sqrt 3) / 2 = _
  have hnormalized : D / θ - ‖Z‖ ^ 2 / θ ^ 2 =
      ((θ ^ 2 - Real.sin θ ^ 2) / 4) / θ ^ 2 := by
    rw [← hdisc]
    field_simp [hθ.ne']
  have hroot : Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 4 / θ ^ 2) / Real.sqrt 3 =
      Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3) / (2 * θ) := by
    have harg : (θ ^ 2 - Real.sin θ ^ 2) / 4 / θ ^ 2 =
        ((θ ^ 2 - Real.sin θ ^ 2) / 3) * 3 / (2 * θ) ^ 2 := by
      field_simp [hθ.ne']
      ring
    rw [harg, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hθ.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
  rw [hnormalized, hroot]
  ring

end CornerMoments
