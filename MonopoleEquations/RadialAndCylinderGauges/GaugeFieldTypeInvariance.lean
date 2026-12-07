import MonopoleEquations.RadialAndCylinderGauges.CylinderGaugePullbackGaugeInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations CylinderGaugePullback

theorem typeGaugeInvariance_holds [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact AwayFromOriginCalculus] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    [Fact CylinderCoverProperties] : TypeGaugeInvariance := by
  intro τ hτ y y' c c' g hc hc' hg hE hrel
  have hW : WeightedVariationCharacterization := Fact.out
  have hGF : GaugeActionCoordFormulas := Fact.out
  have hFC : AwayFromOriginCalculus := Fact.out
  have hA : FrameChangeActionProperties := Fact.out
  have hT : TypeClassificationProperties := Fact.out
  have hCZ : CylinderCoverProperties := Fact.out
  obtain ⟨hcs, -, -, -, -, -, -, -, -, -, -, -, -, -, C, -, hC⟩ := (hW τ hτ).2.2 y c hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, C', -, hC'⟩ := (hW τ hτ).2.2 y' c' hc'
  have hR := deriv_expPullback_eq_of_gaugeAction hGF hCZ hτ hcs hg hrel
  have hGu : ∀ w, expPullback g w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w => (isSmoothUnitaryGauge_expPullback hg).mem_unitary w trivial
  set K := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * (C 0 + C' 0) * Real.pi
  have hsp : ∀ s ≤ (-2 : ℝ),
      |Real.sin (Real.pi * y 0) - Real.sin (Real.pi * y' 0)| ≤ K * Real.exp ((1 / 10) * s) ∧
      |Real.sin (Real.pi * y 1) - Real.sin (Real.pi * y' 1)| ≤ K * Real.exp ((1 / 10) * s) := by
    intro s hs
    let a : ℂ → GaugeAmbientAlgebra 2 2 := fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y)
    let a' : ℂ → GaugeAmbientAlgebra 2 2 := fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (cylinderMetric τ) (toCylinderFrame c') w + torusVector y')
    have hrel' : ∀ w, derivAlongImag (expPullback g) w = expPullback g w * (a w - InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) -
        (a' w - InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y')) * expPullback g w := by
      intro w; rw [(hR w).2]; simp [a, a', map_add]
    have hB : ∀ θ : ℝ, ‖a ((s : ℂ) + θ * Complex.I)‖ + ‖a' ((s : ℂ) + θ * Complex.I)‖ ≤
        ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * (C 0 + C' 0) * Real.exp ((1 / 10) * s) := by
      intro θ
      have hw : ((s : ℂ) + θ * Complex.I).re = s := by simp
      have k1 := hC 0 ((s : ℂ) + θ * Complex.I) (by rw [hw]; exact hs)
      have k2 := hC' 0 ((s : ℂ) + θ * Complex.I) (by rw [hw]; exact hs)
      simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, hw] at k1 k2
      have l1 := InfinitesimalGaugeAlgebra.toGaugeAlgebra.le_opNorm (potentialIm (cylinderMetric τ) (toCylinderFrame c) ((s : ℂ) + θ * Complex.I) + torusVector y)
      have l2 := InfinitesimalGaugeAlgebra.toGaugeAlgebra.le_opNorm (potentialIm (cylinderMetric τ) (toCylinderFrame c') ((s : ℂ) + θ * Complex.I) + torusVector y')
      have hn := norm_nonneg (InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)
      simp only [a, a']
      nlinarith [mul_le_mul_of_nonneg_left k1 hn, mul_le_mul_of_nonneg_left k2 hn]
    have hH := norm_torusExp_mul_sub_le hA hT (contDiff_expPullback hg) hGu y y' a a' hrel' s _ hB
    rw [expPullback_add_piMulI hA hE] at hH
    have := of_norm_torusExp_conj_imaginaryUnitGauge_sub_le hA hT (hGu s) y y' _ hH
    constructor
    · exact this.1.trans_eq (by simp only [K]; ring)
    · exact this.2.trans_eq (by simp only [K]; ring)
  have e0 : Real.sin (Real.pi * y 0) = Real.sin (Real.pi * y' 0) := by
    have := le_zero_of_forall_le_mul_exp fun s hs => (hsp s hs).1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have e1 : Real.sin (Real.pi * y 1) = Real.sin (Real.pi * y' 1) := by
    have := le_zero_of_forall_le_mul_exp fun s hs => (hsp s hs).2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have u0 := torusVector_inr_eq_of_gaugeAction hW hGF hFC hA hCZ hτ hc hc' hg hE hrel 0
  have u1 := torusVector_inr_eq_of_gaugeAction hW hGF hFC hA hCZ hτ hc hc' hg hE hrel 1
  rw [(torusVector_inr y).1, (torusVector_inr y').1] at u0
  rw [(torusVector_inr y).2, (torusVector_inr y').2] at u1
  exact ⟨e0, e1, u0, u1⟩

instance instFactGaugeFieldTypeProperties
    [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact AwayFromOriginCalculus] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] [Fact CylinderCoverProperties] :
    Fact TypeGaugeInvariance := ⟨typeGaugeInvariance_holds⟩

end MonopoleEquations
