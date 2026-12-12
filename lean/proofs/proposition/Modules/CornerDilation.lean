import CornerKernel

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace CornerDilation

private abbrev vol : Measure ℝ := volume
private abbrev H := CauchyCornerHilbert
private def factor (a : ℝ) : ℂ := Real.sqrt a

private theorem quasi {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (a * ·) vol vol := by
  refine ⟨measurable_const_mul a, ?_⟩
  rw [Real.map_volume_mul_left ha.ne']
  exact smul_absolutelyContinuous

private theorem mem {a : ℝ} (ha : 0 < a) (f : H) :
    MemLp (fun x => factor a * f (a * x)) 2 vol := by
  have hf : MemLp (⇑f) 2 (Measure.map (a * ·) vol) := by
    rw [Real.map_volume_mul_left ha.ne']
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact (hf.comp_of_map (measurable_const_mul a).aemeasurable).const_smul (factor a)

private def dilate {a : ℝ} (ha : 0 < a) (f : H) : H :=
  (mem ha f).toLp _

private theorem dilate_ae {a : ℝ} (ha : 0 < a) (f : H) :
    ⇑(dilate ha f) =ᵐ[vol] fun x => factor a * f (a * x) :=
  (mem ha f).coeFn_toLp

private theorem inner_dilate {a : ℝ} (ha : 0 < a) (f g : H) :
    ⟪dilate ha f, dilate ha g⟫_ℂ = ⟪f, g⟫_ℂ := by
  simp only [L2.inner_def, RCLike.inner_apply', starRingEnd_apply]
  calc
    _ = ∫ x : ℝ, (a : ℂ) * (star (f (a * x)) * g (a * x)) := by
      apply integral_congr_ae
      filter_upwards [dilate_ae ha f, dilate_ae ha g] with x hf hg
      rw [hf, hg, star_mul]
      have h : star (factor a) * factor a = (a : ℂ) := by
        simp only [factor, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt ha.le]
      linear_combination (star (f (a * x)) * g (a * x)) * h
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left (fun x => star (f x) * g x),
        abs_of_pos (inv_pos.mpr ha), Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

private def linear {a : ℝ} (ha : 0 < a) : H →ₗ[ℂ] H where
  toFun := dilate ha
  map_add' f g := by
    apply Lp.ext
    filter_upwards [dilate_ae ha (f + g), Lp.coeFn_add (dilate ha f) (dilate ha g),
      dilate_ae ha f, dilate_ae ha g, (quasi ha).ae_eq_comp (Lp.coeFn_add f g)]
      with x hfg hsum hf hg hcomp
    change dilate ha (f + g) x = (dilate ha f + dilate ha g) x
    rw [hfg, hsum]
    change factor a * (f + g) (a * x) = dilate ha f x + dilate ha g x
    rw [show (f + g) (a * x) = f (a * x) + g (a * x) from hcomp, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [dilate_ae ha (c • f), Lp.coeFn_smul c (dilate ha f),
      dilate_ae ha f, (quasi ha).ae_eq_comp (Lp.coeFn_smul c f)]
      with x hcf hsmul hf hcomp
    change dilate ha (c • f) x = (c • dilate ha f) x
    rw [hcf, hsmul]
    change factor a * (c • f) (a * x) = c * dilate ha f x
    rw [show (c • f) (a * x) = c * f (a * x) from hcomp, hf]
    ring

private def isometry {a : ℝ} (ha : 0 < a) : H →ₗᵢ[ℂ] H where
  toLinearMap := linear ha
  norm_map' := (LinearMap.norm_map_iff_inner_map_map (linear ha)).2 (inner_dilate ha)

private theorem dilate_inv {a : ℝ} (ha : 0 < a) (f : H) :
    dilate ha (dilate (inv_pos.mpr ha) f) = f := by
  apply Lp.ext
  filter_upwards [dilate_ae ha (dilate (inv_pos.mpr ha) f),
    (quasi ha).ae_eq_comp (dilate_ae (inv_pos.mpr ha) f)] with x h h'
  rw [h, show dilate (inv_pos.mpr ha) f (a * x) = factor a⁻¹ * f (a⁻¹ * (a * x)) from h']
  rw [← mul_assoc, inv_mul_cancel_left₀ ha.ne']
  have hf : factor a * factor a⁻¹ = 1 := by
    simp only [factor, ← Complex.ofReal_mul, ← Real.sqrt_mul ha.le,
      mul_inv_cancel₀ ha.ne', Real.sqrt_one, Complex.ofReal_one]
  rw [hf, one_mul]

def unitary {a : ℝ} (ha : 0 < a) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (isometry ha) fun f => ⟨dilate (inv_pos.mpr ha) f, dilate_inv ha f⟩

theorem unitary_ae {a : ℝ} (ha : 0 < a) (f : H) :
    ⇑(unitary ha f) =ᵐ[vol] fun x => (Real.sqrt a : ℂ) * f (a * x) :=
  dilate_ae ha f

theorem pairing {a : ℝ} (ha : 0 < a) {K K' : ℝ → ℝ → ℂ}
    (hK : ∀ x y, K' x y = (a : ℂ) * K (a * x) (a * y)) (f g : H) :
    cauchyKernelPairing K' (unitary ha f) (unitary ha g) = cauchyKernelPairing K f g := by
  have hcancel : (a : ℂ) * (a⁻¹ : ℝ) = (1 : ℂ) := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one]
  have hfactor : star (factor a) * factor a = (a : ℂ) := by
    simp only [factor, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt ha.le]
  have hrow (x : ℝ) : (∫ y : ℝ, K' x y * unitary ha f y) =
      factor a * ∫ y : ℝ, K (a * x) y * f y := calc
    _ = ∫ y : ℝ, ((a : ℂ) * factor a) * (K (a * x) (a * y) * f (a * y)) := by
      apply integral_congr_ae
      filter_upwards [unitary_ae ha f] with y hy
      rw [hy, hK]
      unfold factor
      ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left (fun y => K (a * x) y * f y),
        abs_of_pos (inv_pos.mpr ha), Complex.real_smul, ← mul_assoc,
        mul_right_comm (a : ℂ) (factor a), hcancel, one_mul]
  unfold cauchyKernelPairing
  calc
    _ = ∫ x : ℝ, (a : ℂ) * (star (g (a * x)) * (∫ y : ℝ, K (a * x) y * f y)) := by
      apply integral_congr_ae
      filter_upwards [unitary_ae ha g] with x hx
      rw [hx, hrow, star_mul]
      change (star (g (a * x)) * star (factor a)) *
          (factor a * (∫ y : ℝ, K (a * x) y * f y)) = _
      rw [mul_comm (star (g (a * x))) (star (factor a)), mul_mul_mul_comm, hfactor]
    _ = _ := by
      rw [integral_const_mul,
        integral_comp_mul_left (fun x => star (g x) * (∫ y : ℝ, K x y * f y)),
        abs_of_pos (inv_pos.mpr ha), Complex.real_smul, ← mul_assoc, hcancel, one_mul]

def transport {a : ℝ} (ha : 0 < a) (T : CauchyCornerOperator) : CauchyCornerOperator :=
  (unitary ha).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (unitary ha).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem transported_inner {a : ℝ} (ha : 0 < a) (T : CauchyCornerOperator) (f g : H) :
    ⟪g, transport ha T f⟫_ℂ = ⟪unitary ha g, T (unitary ha f)⟫_ℂ := by
  change ⟪g, (unitary ha).symm (T (unitary ha f))⟫_ℂ = _
  rw [← (unitary ha).inner_map_map g, LinearIsometryEquiv.apply_symm_apply]

theorem transport_represents {a : ℝ} (ha : 0 < a) {K K' : ℝ → ℝ → ℂ}
    (hK : ∀ x y, K' x y = (a : ℂ) * K (a * x) (a * y)) {T : CauchyCornerOperator}
    (hT : cauchyRepresents K' T) :
    cauchyRepresents K (transport ha T) := by
  intro f g
  rw [transported_inner, hT, pairing ha hK]

theorem trace_sums_transport {a : ℝ} (ha : 0 < a) (T : CauchyCornerOperator) :
    cauchyTraceSums (fun f g => ⟪g, transport ha T f⟫_ℂ) =
      cauchyTraceSums (fun f g => ⟪g, T f⟫_ℂ) := by
  ext q
  constructor
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, (unitary ha) ∘ u, (unitary ha) ∘ v,
      (unitary ha).toLinearIsometry.orthonormal_comp_iff.mpr hu,
      (unitary ha).toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simpa only [Function.comp_apply, transported_inner] using hsum
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, (unitary ha).symm ∘ u, (unitary ha).symm ∘ v,
      (unitary ha).symm.toLinearIsometry.orthonormal_comp_iff.mpr hu,
      (unitary ha).symm.toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simpa only [Function.comp_apply, transported_inner, LinearIsometryEquiv.apply_symm_apply]
      using hsum

end CornerDilation
