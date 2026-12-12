import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

noncomputable abbrev CauchyCornerHilbert := Lp ℂ 2 (volume : Measure ℝ)

abbrev CauchyCornerOperator := CauchyCornerHilbert →L[ℂ] CauchyCornerHilbert

noncomputable def cauchyKernelPairing (K : ℝ → ℝ → ℂ)
    (f g : CauchyCornerHilbert) : ℂ :=
  ∫ x : ℝ, star (g x) * (∫ y : ℝ, K x y * f y)

def cauchyRepresents (K : ℝ → ℝ → ℂ) (T : CauchyCornerOperator) : Prop :=
  ∀ f g : CauchyCornerHilbert, inner ℂ g (T f) = cauchyKernelPairing K f g

def cauchyTraceSums (pairing : CauchyCornerHilbert → CauchyCornerHilbert → ℂ) : Set ℝ :=
  {r | ∃ (n : ℕ) (input output : Fin n → CauchyCornerHilbert),
    Orthonormal ℂ input ∧ Orthonormal ℂ output ∧
      (∑ j, ‖pairing (input j) (output j)‖) = r}

def cauchyIsTraceClass (T : CauchyCornerOperator) : Prop :=
  BddAbove (cauchyTraceSums (fun f g => inner ℂ g (T f)))

noncomputable def cauchyFullTraceNorm (T : CauchyCornerOperator) : ℝ :=
  sSup (cauchyTraceSums (fun f g => inner ℂ g (T f)))

noncomputable def cauchyOnRectangle (left right : Set ℝ) (K : ℝ → ℝ → ℂ)
    (x y : ℝ) : ℂ :=
  left.indicator (fun u => right.indicator (K u) y) x

noncomputable def cauchyRectangleKernel (a : ℝ) (left right : Set ℝ) : ℝ → ℝ → ℂ :=
  cauchyOnRectangle left right
    (fun u v => ((a : ℂ) - Complex.I * ((u : ℂ) + (v : ℂ)))⁻¹)

def cauchyLongInterval : Option ℝ → Set ℝ
  | some b => Ioo 0 b
  | none => Ioi 0

def cauchyLengthAtLeast (m : ℝ) : Option ℝ → Prop
  | some b => m ≤ b
  | none => True

noncomputable def cauchyCornerKernel (a m : ℝ) (long : Option ℝ)
    (shortOutput : Bool) : ℝ → ℝ → ℂ :=
  if shortOutput then cauchyRectangleKernel a (Ioo 0 m) (cauchyLongInterval long)
  else cauchyRectangleKernel a (cauchyLongInterval long) (Ioo 0 m)

noncomputable def cauchyLongAngle : Option ℝ → ℝ
  | some b => Real.arctan b
  | none => Real.pi / 2

noncomputable def cauchyThinQ (v : ℝ) : ℂ :=
  (1 - Complex.I * (v : ℂ))⁻¹

noncomputable def cauchyThinP (v : ℝ) : ℂ :=
  Complex.I * (cauchyThinQ v) ^ 2

noncomputable def cauchyThinCorrection (long : Option ℝ) : ℝ :=
  let b := cauchyLongAngle long
  let d := ∫ v in cauchyLongInterval long, ‖cauchyThinP v‖ ^ 2
  let z := ∫ v in cauchyLongInterval long, star (cauchyThinQ v) * cauchyThinP v
  (z.re / b + Real.sqrt (d / b - ‖z‖ ^ 2 / b ^ 2) / Real.sqrt 3) / 2

def wishpool_target_prop : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a r : ℝ) (long : Option ℝ) (shortOutput : Bool),
      0 < a → 0 < r → r ≤ 1 / 2 → cauchyLengthAtLeast r long →
      ∃ T : CauchyCornerOperator,
        cauchyRepresents (cauchyCornerKernel a (a * r) (long.map (fun s => a * s)) shortOutput) T ∧
          cauchyIsTraceClass T ∧
          |cauchyFullTraceNorm T / Real.sqrt (r * cauchyLongAngle long) -
            1 - r * cauchyThinCorrection long| ≤ K * r ^ 2
