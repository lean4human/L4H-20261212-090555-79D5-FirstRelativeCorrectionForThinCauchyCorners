-- trureturing-ref: f63f423f51b01163b5babcd3bb69cccefa128636
import Target
import CornerTrace
import CornerKernel
import CornerDilation
import CornerMoments
import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

open MeasureTheory Set NullConeGravity
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
open scoped InnerProductSpace

private theorem CornerKernel.direct (r : ℝ) (long : Option ℝ) :
    cauchyCornerKernel 1 r long true =
      fun x y => tailKernel 1 r (cauchyLongInterval long) (x, y) := by
  funext x y
  by_cases hx : x ∈ Ioo (0 : ℝ) r <;> by_cases hy : y ∈ cauchyLongInterval long <;>
    simp [cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle, tailKernel, denom, hx, hy]

private theorem CornerKernel.reverse (r : ℝ) (long : Option ℝ) :
    cauchyCornerKernel 1 r long false =
      fun x y => (tailKernel 1 r (cauchyLongInterval long) ∘ Prod.swap) (x, y) := by
  funext x y
  by_cases hx : x ∈ cauchyLongInterval long <;> by_cases hy : y ∈ Ioo (0 : ℝ) r <;>
    simp [cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle, tailKernel, denom,
      hx, hy, add_comm]

private theorem CornerDilation.short_mem {a : ℝ} (ha : 0 < a) (r x : ℝ) :
    a * x ∈ Ioo 0 (a * r) ↔ x ∈ Ioo 0 r := by
  simp [mem_Ioo, mul_pos_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]

private theorem CornerDilation.long_mem {a : ℝ} (ha : 0 < a) (long : Option ℝ) (x : ℝ) :
    a * x ∈ cauchyLongInterval (long.map (fun s => a * s)) ↔ x ∈ cauchyLongInterval long := by
  cases long with
  | some b => exact CornerDilation.short_mem ha b x
  | none => simp [cauchyLongInterval, mem_Ioi, mul_pos_iff_of_pos_left ha]

private theorem CornerDilation.rectangle {a : ℝ} (ha : 0 < a) {L R L' R' : Set ℝ}
    (hl : ∀ x, a * x ∈ L' ↔ x ∈ L) (hr : ∀ y, a * y ∈ R' ↔ y ∈ R) (x y : ℝ) :
    cauchyRectangleKernel 1 L R x y =
      (a : ℂ) * cauchyRectangleKernel a L' R' (a * x) (a * y) := by
  have hfactor : (a : ℂ) - Complex.I * ((a : ℂ) * (x : ℂ) + (a : ℂ) * (y : ℂ)) =
      (a : ℂ) * (1 - Complex.I * ((x : ℂ) + (y : ℂ))) := by
    ring
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ R <;>
    simp [cauchyRectangleKernel, cauchyOnRectangle, hl, hr, hx, hy]
  rw [hfactor, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

private theorem CornerDilation.corner {a : ℝ} (ha : 0 < a) (r : ℝ) (long : Option ℝ)
    (shortOutput : Bool) (x y : ℝ) :
    cauchyCornerKernel 1 r long shortOutput x y =
      (a : ℂ) * cauchyCornerKernel a (a * r) (long.map (fun s => a * s)) shortOutput
        (a * x) (a * y) := by
  cases shortOutput with
  | false =>
    exact CornerDilation.rectangle ha (CornerDilation.long_mem ha long)
      (CornerDilation.short_mem ha r) x y
  | true =>
    exact CornerDilation.rectangle ha (CornerDilation.short_mem ha r)
      (CornerDilation.long_mem ha long) x y

private theorem CornerKernel.normalized (r : ℝ) (long : Option ℝ) (shortOutput : Bool)
    (hr : 0 < r) (hr₁ : r ≤ 1 / 2) (hlong : cauchyLengthAtLeast r long) :
    ∃ T : CauchyCornerOperator, cauchyRepresents (cauchyCornerKernel 1 r long shortOutput) T ∧
      cauchyIsTraceClass T ∧
      |cauchyFullTraceNorm T / Real.sqrt (r * cauchyLongAngle long) - 1 -
        r * cauchyThinCorrection long| ≤ 4 * r ^ 2 := by
  have hJ : (∃ s : ℝ, r ≤ s ∧ cauchyLongInterval long = Ioo 0 s ∧
      cauchyLongAngle long = Real.arctan s) ∨
      (cauchyLongInterval long = Ioi 0 ∧ cauchyLongAngle long = Real.pi / 2) := by
    cases long with
    | none => exact Or.inr ⟨rfl, rfl⟩
    | some b => exact Or.inl ⟨b, hlong, rfl, rfl⟩
  have hdata : 0 < cauchyLongAngle long ∧
      ((∃ s : ℝ, 0 ≤ s ∧ cauchyLongInterval long = Ioo 0 s ∧
        cauchyLongAngle long = Real.arctan s) ∨
      (cauchyLongInterval long = Ioi 0 ∧ cauchyLongAngle long = Real.pi / 2)) := by
    cases long with
    | none => exact ⟨by change 0 < Real.pi / 2; positivity, Or.inr ⟨rfl, rfl⟩⟩
    | some b =>
      change r ≤ b at hlong
      exact ⟨Real.arctan_pos.mpr (hr.trans_le hlong), Or.inl ⟨b, hr.le.trans hlong, rfl, rfl⟩⟩
  have hcoef : cauchyThinCorrection long =
      (-Real.sin (cauchyLongAngle long) ^ 2 +
        Real.sqrt ((cauchyLongAngle long ^ 2 - Real.sin (cauchyLongAngle long) ^ 2) / 3)) /
          (4 * cauchyLongAngle long) :=
    CornerMoments.formula hdata.1 hdata.2
  obtain ⟨hK, hT, hbound⟩ := cauchy_corner_thin_correction r _ _ hr hr₁ hJ
  let K := tailKernel 1 r (cauchyLongInterval long)
  let T := integralKernelOp (volume : Measure ℝ) K hK
  obtain ⟨hTC, hnorm⟩ := CornerTrace.norm_formula T hT
  have hrelative : |cauchyFullTraceNorm T / Real.sqrt (r * cauchyLongAngle long) - 1 -
      r * cauchyThinCorrection long| ≤ 4 * r ^ 2 := by
    rwa [hnorm, hcoef]
  cases shortOutput with
  | true =>
    refine ⟨T, ?_, hTC, hrelative⟩
    rw [CornerKernel.direct]
    exact CornerKernel.represents K hK
  | false =>
    obtain ⟨hK', hsums⟩ := CornerKernel.trace_sums_swap hK
    refine ⟨integralKernelOp (volume : Measure ℝ) (K ∘ Prod.swap) hK', ?_, ?_, ?_⟩
    · rw [CornerKernel.reverse]
      exact CornerKernel.represents _ hK'
    · unfold cauchyIsTraceClass at hTC ⊢
      rwa [hsums]
    · unfold cauchyFullTraceNorm at hrelative ⊢
      rwa [hsums]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨4, by norm_num, ?_⟩
  intro a r long shortOutput ha hr hr₁ hlong
  obtain ⟨T, hT, hTC, hrelative⟩ :=
    CornerKernel.normalized r long shortOutput hr hr₁ hlong
  refine ⟨CornerDilation.transport ha T,
    CornerDilation.transport_represents ha (CornerDilation.corner ha r long shortOutput) hT,
    ?_, ?_⟩
  · unfold cauchyIsTraceClass at hTC ⊢
    rwa [CornerDilation.trace_sums_transport]
  · unfold cauchyFullTraceNorm at hrelative ⊢
    rwa [CornerDilation.trace_sums_transport]
