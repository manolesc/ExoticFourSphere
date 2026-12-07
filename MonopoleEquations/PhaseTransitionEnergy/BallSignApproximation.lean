import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace SignApproximation

lemma abs_sub_sign_le {a b s : ℝ} (hs : s = 1 ∨ s = -1) (hb : |b| ≤ 1) (hsb : 0 ≤ s * b) :
    |a - s| ≤ |a - b| + (1 - b ^ 2) := by
  have h1 : |a - s| ≤ |a - b| + |b - s| := abs_sub_le a b s
  have h2 : |b - s| ≤ 1 - b ^ 2 := by
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    rcases hs with rfl | rfl
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith
  linarith

lemma isClosed_inter_sign_mul_nonneg {u : RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsClosed K) (hu : ContinuousOn u K) (s : ℝ) :
    IsClosed (K ∩ {z | 0 ≤ s * u z}) :=
  hu.preimage_isClosed_of_isClosed hK (isClosed_le continuous_const (continuous_const.mul continuous_id))

lemma integral_abs_sub_sign_le_of_half_volume {x : RealFourSpace} {ρ CP : ℝ} (hρ : 0 < ρ) (hCP : 0 < CP) {W' : Set RealFourSpace} {u : RealFourSpace → ℝ}
    (hW' : IsOpen W') (hBW : closedBall x ρ ⊆ W') (hu : ContDiffOn ℝ 1 u W')
    (hb : ∀ y ∈ closedBall x ρ, |u y| ≤ 1)
    (hP : ∫ y in closedBall x ρ, ∫ z in closedBall x ρ, |u y - u z| ≤
      CP * ∫ y in closedBall x ρ, ‖fderiv ℝ u y‖)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hA : volume.real (closedBall x ρ) / 2 ≤ volume.real (closedBall x ρ ∩ {z | 0 ≤ s * u z})) :
    ∫ y in closedBall x ρ, |u y - s| ≤ (2 * (CP / volume.real (closedBall x ρ)) + 2) *
      ∫ y in closedBall x ρ, (‖fderiv ℝ u y‖ + (1 - u y ^ 2)) := by
  set B := closedBall x ρ with hBdef
  have hBc : IsCompact B := isCompact_closedBall x ρ
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hvpos : 0 < volume.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume x hρ).ne' measure_closedBall_lt_top.ne
  set vB := volume.real B with hvB
  set A := B ∩ {z | 0 ≤ s * u z} with hAdef
  set vA := volume.real A with hvA
  have hcu : ContinuousOn u B := hu.continuousOn.mono hBW
  have hAcl : IsClosed A := isClosed_inter_sign_mul_nonneg isClosed_closedBall hcu s
  have hAc : IsCompact A := hBc.of_isClosed_subset hAcl inter_subset_left
  have hAm : MeasurableSet A := hAcl.measurableSet
  have hcD : ContinuousOn (fun y => ‖fderiv ℝ u y‖) B :=
    ((hu.continuousOn_fderiv_of_isOpen hW' le_rfl).mono hBW).norm
  have hcG : ContinuousOn (fun y => 1 - u y ^ 2) B := continuousOn_const.sub (hcu.pow 2)
  have hG0 : ∀ y ∈ B, 0 ≤ 1 - u y ^ 2 := fun y hy => by
    have := hb y hy; rw [abs_le] at this; nlinarith
  set D := ∫ y in B, ‖fderiv ℝ u y‖ with hD
  set G := ∫ y in B, (1 - u y ^ 2) with hGd
  set X := ∫ y in B, |u y - s| with hX
  have hD0 : 0 ≤ D := setIntegral_nonneg hBm fun y _ => norm_nonneg _
  have hGG0 : 0 ≤ G := setIntegral_nonneg hBm hG0
  have hX0 : 0 ≤ X := setIntegral_nonneg hBm fun y _ => abs_nonneg _
  have hDI : IntegrableOn (fun y => ‖fderiv ℝ u y‖) B := hcD.integrableOn_compact hBc
  have hGI : IntegrableOn (fun y => 1 - u y ^ 2) B := hcG.integrableOn_compact hBc
  have hsum : ∫ y in B, (‖fderiv ℝ u y‖ + (1 - u y ^ 2)) = D + G := integral_add hDI hGI
  have step1 : ∀ y ∈ B, vA * |u y - s| ≤ (∫ z in B, |u y - u z|) + G := by
    intro y _
    have hc1 : ContinuousOn (fun z => |u y - u z|) B := (continuousOn_const.sub hcu).abs
    have hint : IntegrableOn (fun z => |u y - u z| + (1 - u z ^ 2)) B :=
      (hc1.add hcG).integrableOn_compact hBc
    calc vA * |u y - s| = ∫ z in A, |u y - s| := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in A, (|u y - u z| + (1 - u z ^ 2)) :=
          setIntegral_mono_on (continuousOn_const.integrableOn_compact hAc)
            (hint.mono_set inter_subset_left) hAm
            (fun z hz => abs_sub_sign_le hs (hb z hz.1) hz.2)
      _ ≤ ∫ z in B, (|u y - u z| + (1 - u z ^ 2)) :=
          setIntegral_mono_set hint
            (ae_restrict_of_forall_mem hBm fun z hz => add_nonneg (abs_nonneg _) (hG0 z hz))
            inter_subset_left.eventuallyLE
      _ = (∫ z in B, |u y - u z|) + G := integral_add (hc1.integrableOn_compact hBc) hGI
  have hF : IntegrableOn (fun y => ∫ z in B, |u y - u z|) B := by
    have h2 : Integrable (fun p : RealFourSpace × RealFourSpace => |u p.1 - u p.2|)
        ((volume.restrict B).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact ContinuousOn.integrableOn_compact (hBc.prod hBc)
        (((hcu.comp continuousOn_fst fun p hp => hp.1).sub
          (hcu.comp continuousOn_snd fun p hp => hp.2)).abs)
    exact h2.integral_prod_left
  have step2 : vA * X ≤ CP * D + vB * G := by
    have hI1 : IntegrableOn (fun y => vA * |u y - s|) B :=
      (continuousOn_const.mul (hcu.sub continuousOn_const).abs).integrableOn_compact hBc
    calc vA * X = ∫ y in B, vA * |u y - s| := (integral_const_mul _ _).symm
      _ ≤ ∫ y in B, ((∫ z in B, |u y - u z|) + G) :=
          setIntegral_mono_on hI1 (hF.add (continuousOn_const.integrableOn_compact hBc)) hBm step1
      _ = (∫ y in B, ∫ z in B, |u y - u z|) + vB * G := by
          rw [integral_add hF (continuousOn_const.integrableOn_compact hBc), setIntegral_const,
            smul_eq_mul]
      _ ≤ CP * D + vB * G := by linarith [hP]
  rw [hsum]
  set c := CP / vB with hc
  have hc0 : 0 ≤ c := by positivity
  have hcv : c * vB = CP := div_mul_cancel₀ _ hvpos.ne'
  have h3 : vB * X ≤ vB * (2 * c * D + 2 * G) := by
    nlinarith [mul_le_mul_of_nonneg_right hA hX0]
  have h4 := le_of_mul_le_mul_left h3 hvpos
  nlinarith

end SignApproximation

theorem ballSignApproximation_holds [Fact BallL1OscillationBound] : BallSignApproximation := by
  intro x ρ hρ
  obtain ⟨CP, hCP, hP⟩ := (Fact.out : BallL1OscillationBound) x ρ hρ
  refine ⟨2 * (CP / volume.real (closedBall x ρ)) + 2, by positivity, ?_⟩
  intro W' u hW' hBW hu hb
  have hfin : volume (closedBall x ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hcov : closedBall x ρ ⊆ (closedBall x ρ ∩ {z | 0 ≤ (1 : ℝ) * u z}) ∪
      (closedBall x ρ ∩ {z | 0 ≤ (-1 : ℝ) * u z}) := by
    intro z hz
    rcases le_total 0 (u z) with h | h
    · exact Or.inl ⟨hz, by simpa using h⟩
    · exact Or.inr ⟨hz, by simpa using h⟩
  have hsplit : volume.real (closedBall x ρ) ≤ volume.real (closedBall x ρ ∩ {z | 0 ≤ (1 : ℝ) * u z}) +
      volume.real (closedBall x ρ ∩ {z | 0 ≤ (-1 : ℝ) * u z}) :=
    (measureReal_mono hcov (measure_union_lt_top
      (lt_of_le_of_lt (measure_mono inter_subset_left) hfin.lt_top)
      (lt_of_le_of_lt (measure_mono inter_subset_left) hfin.lt_top)).ne).trans
      (measureReal_union_le _ _)
  by_cases h1 : volume.real (closedBall x ρ) / 2 ≤ volume.real (closedBall x ρ ∩ {z | 0 ≤ (1 : ℝ) * u z})
  · exact ⟨1, Or.inl rfl, SignApproximation.integral_abs_sub_sign_le_of_half_volume hρ hCP hW' hBW hu hb (hP W' u hW' hBW hu) (Or.inl rfl) h1⟩
  · exact ⟨-1, Or.inr rfl, SignApproximation.integral_abs_sub_sign_le_of_half_volume hρ hCP hW' hBW hu hb (hP W' u hW' hBW hu) (Or.inr rfl)
      (by linarith)⟩

end MonopoleEquations
