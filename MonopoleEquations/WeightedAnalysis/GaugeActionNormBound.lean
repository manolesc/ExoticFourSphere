import MonopoleEquations.WeightedAnalysis.StandardScaleIntegralBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

set_option maxHeartbeats 1600000 in
theorem exists_norm_gauge_le_fieldNorm_gaugeAct [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CovariantDerivExplicitForm] [Fact PlanarGaugeEquivariance] [Fact TipParallelSectionProperties] [Fact WeightedL2BoundTwoEnds]
    [Fact FibreAlgebraGaugeGroupProperties] : ∃ C, ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u,
    𝒮.algebraScale.levelNorm 0 g ≤ C * (1 + 𝒮.configScale.levelNorm 0 u + 𝒮.configScale.levelNorm 0 (𝒮.gaugeAct t g u)) := by
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_limitPart_le D hD 𝒮 h𝒮
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_connectionWeight_smul_section_le D hD 𝒮 h𝒮
  obtain ⟨Cn, hCn0, hCn⟩ := exists_norm_covariantDeriv_le_gaugeAct D hD 𝒮 h𝒮
  obtain ⟨c0, hc00, htip, hfar⟩ := exists_fderiv_bound_by_covariantDeriv D hD 𝒮 h𝒮
  obtain ⟨Cw, hCw0, hCw⟩ := exists_sq_norm_le_connectionWeight_smul_on_innerDisk
  obtain ⟨Ka, hKa0, hKa⟩ := exists_norm_le_connectionWeight_smul_on_annulus
  obtain ⟨CH, hCH⟩ := (Fact.out : WeightedL2BoundTwoEnds) ModelFibreAlgebra (1 / 10) (by norm_num)
  have hρ1 : ∀ z, 1 ≤ slowWeight z := fun z => ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hJi : Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.1
  have hJn : ∀ z, 0 ≤ slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 :=
    fun z => div_nonneg (Real.rpow_nonneg (by linarith [hρ1 z]) _) (sq_nonneg _)
  set J := ∫ z, slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 with hJdef
  have hJ0 : 0 ≤ J := integral_nonneg hJn
  set ann : Set ℂ := {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hann
  set I3c := ∫ z in ann, (Ka * K2) ^ 2 with hI3def
  have hI30 : 0 ≤ I3c := integral_nonneg fun _ => sq_nonneg _
  set CH' := max CH 0
  have hCH'0 : 0 ≤ CH' := le_max_right _ _
  refine ⟨1 + (K1 ^ 2 + CH' * (2 * Cw * K2 ^ 2 * J + I3c)) + CH' * (8 * c0 ^ 2 * Cn ^ 2), fun t g hg u => ?_⟩
  have iu := integrable_sq_norm_div_lengthScale_sq u.1 (isRapidlyDecaying_of_mem_rapidEquivariantSubmodule u)
  have iv := integrable_sq_norm_div_lengthScale_sq (𝒮.gaugeAct t g u).1 (isRapidlyDecaying_of_mem_rapidEquivariantSubmodule _)
  have inn := integrable_sq_norm_div_lengthScale_sq (𝒮.covariantDeriv t g).1 (isRapidlyDecaying_of_mem_rapidEquivariantSubmodule _)
  set X := ∫ z, ‖u.1 z‖ ^ 2 / lengthScale z ^ 2 with hXdef
  set Y := ∫ z, ‖(𝒮.gaugeAct t g u).1 z‖ ^ 2 / lengthScale z ^ 2 with hYdef
  set Nn := ∫ z, ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2 with hNdef
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have hN : Nn ≤ 2 * Cn ^ 2 * (X + Y) := by
    rw [← integral_add iu iv, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) ((iu.add iv).const_mul _) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    have h := hCn t g hg u z hz
    have hn0 := norm_nonneg ((𝒮.covariantDeriv t g).1 z)
    have a0 := norm_nonneg (u.1 z)
    have b0 := norm_nonneg ((𝒮.gaugeAct t g u).1 z)
    have h2 : ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 ≤ 2 * Cn ^ 2 * (‖u.1 z‖ ^ 2 + ‖(𝒮.gaugeAct t g u).1 z‖ ^ 2) := by
      have := pow_le_pow_left₀ hn0 h 2
      nlinarith [sq_nonneg (‖u.1 z‖ - ‖(𝒮.gaugeAct t g u).1 z‖), sq_nonneg Cn]
    show ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2 ≤
      2 * Cn ^ 2 * (‖u.1 z‖ ^ 2 / lengthScale z ^ 2 + ‖(𝒮.gaugeAct t g u).1 z‖ ^ 2 / lengthScale z ^ 2)
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (sq_nonneg _)
  have hW : weightedNormSq 0 0 g.2.1 ≤ CH' * (2 * c0 ^ 2 * Nn + 2 * Cw * K2 ^ 2 * J + 2 * c0 ^ 2 * Nn + I3c) := by
    have iG : Integrable (fun z => 2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) +
        2 * Cw * K2 ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2)) := (inn.const_mul _).add (hJi.const_mul _)
    have hGn : ∀ z, 0 ≤ 2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) +
        2 * Cw * K2 ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := fun z => by
      have := hJn z; positivity
    have mT : MeasurableSet {z : ℂ | ‖z‖ < 1 / 4} := measurableSet_lt measurable_norm measurable_const
    have mF : MeasurableSet outsideUnitDisk := measurableSet_lt measurable_const measurable_norm
    have mA : MeasurableSet ann := (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
    have hI1 : (∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ^ 2 / lengthScale z ^ 2) ≤
        2 * c0 ^ 2 * Nn + 2 * Cw * K2 ^ 2 * J := by
      calc _ ≤ ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, (2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) +
              2 * Cw * K2 ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) iG.integrableOn ?_
            refine (ae_restrict_iff' mT).2 ?_
            filter_upwards [ae_mem_puncturedPlane] with z hz hzT
            have hzT' : ‖z‖ < 1 / 4 := hzT
            have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
            have hell : lengthScale z = ‖z‖ := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 (by linarith)).1
            have h1 := htip t g hg z hz hzT
            have hγ := hCw z hz hzT (g.2.1 z)
            have hk := pow_le_pow_left₀ (norm_nonneg _) (hK2 g hg z hz) 2
            rw [hell] at hγ ⊢
            have hρ4 : 0 ≤ slowWeight z ^ (-4 : ℝ) / ‖z‖ ^ 2 := by rw [← hell]; exact hJn z
            have hγ2 : ‖g.2.1 z‖ ^ 2 ≤ Cw * K2 ^ 2 * (slowWeight z ^ (-4 : ℝ) / ‖z‖ ^ 2) :=
              hγ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hCw0) hρ4)
            have a0 := norm_nonneg (fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z)
            have n0 := norm_nonneg ((𝒮.covariantDeriv t g).1 z)
            have g0 := norm_nonneg (g.2.1 z)
            have ha2 : ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ^ 2 ≤
                2 * c0 ^ 2 * ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 + 2 * ‖z‖ ^ 2 * ‖g.2.1 z‖ ^ 2 := by
              have := pow_le_pow_left₀ a0 h1 2
              nlinarith [sq_nonneg (c0 * ‖(𝒮.covariantDeriv t g).1 z‖ - ‖z‖ * ‖g.2.1 z‖)]
            have e : (2 * c0 ^ 2 * ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 + 2 * ‖z‖ ^ 2 * ‖g.2.1 z‖ ^ 2) / ‖z‖ ^ 2 =
                2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / ‖z‖ ^ 2) + 2 * ‖g.2.1 z‖ ^ 2 := by
              field_simp
            calc _ ≤ (2 * c0 ^ 2 * ‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 + 2 * ‖z‖ ^ 2 * ‖g.2.1 z‖ ^ 2) / ‖z‖ ^ 2 :=
                  div_le_div_of_nonneg_right ha2 (sq_nonneg _)
              _ = _ := e
              _ ≤ _ := by linarith
        _ ≤ ∫ z, (2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) +
              2 * Cw * K2 ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2)) := setIntegral_le_integral iG (ae_of_all _ hGn)
        _ = _ := by
            rw [integral_add (inn.const_mul _) (hJi.const_mul _), integral_const_mul, integral_const_mul]
    have hI2 : (∫ z in outsideUnitDisk, (‖fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z‖ ^ 2 +
        ‖fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z‖ ^ 2)) ≤ 2 * c0 ^ 2 * Nn := by
      calc _ ≤ ∫ z in outsideUnitDisk, 2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (inn.const_mul _).integrableOn ?_
            refine (ae_restrict_iff' mF).2 (ae_of_all _ fun z hzF => ?_)
            have hz1 : 1 < ‖z‖ := hzF
            have hell : lengthScale z = 1 := (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 hz1.le).1
            obtain ⟨f1, f2⟩ := hfar t g hg z hzF
            have p1 := pow_le_pow_left₀ (norm_nonneg _) f1 2
            have p2 := pow_le_pow_left₀ (norm_nonneg _) f2 2
            dsimp only
            rw [hell]
            simp only [one_pow, div_one]
            nlinarith
        _ ≤ ∫ z, 2 * c0 ^ 2 * (‖(𝒮.covariantDeriv t g).1 z‖ ^ 2 / lengthScale z ^ 2) :=
            setIntegral_le_integral (inn.const_mul _) (ae_of_all _ fun z => by positivity)
        _ = _ := integral_const_mul _ _
    have hfin : volume ann ≠ ⊤ := by
      refine (lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := (0 : ℂ)) (r := 2))).ne
      intro z hz; simpa using hz.2
    have hI3 : (∫ z in ann, ‖g.2.1 z‖ ^ 2) ≤ I3c := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (integrableOn_const hfin) ?_
      refine (ae_restrict_iff' mA).2 (ae_of_all _ fun z hz => ?_)
      have hz' : z ∈ originComplement := by
        show z ≠ 0; intro h; have := hz.1; rw [h, norm_zero] at this; linarith
      have h1 := hKa z hz.1 hz.2 (g.2.1 z)
      have h2 : ‖g.2.1 z‖ ≤ Ka * K2 := h1.trans (mul_le_mul_of_nonneg_left (hK2 g hg z hz') hKa0)
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hS0 : 0 ≤ (∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ^ 2 / lengthScale z ^ 2) +
        (∫ z in outsideUnitDisk, (‖fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z‖ ^ 2 +
          ‖fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z‖ ^ 2)) +
        ∫ z in ann, ‖g.2.1 z‖ ^ 2 := by
      have := integral_nonneg (μ := volume.restrict {z : ℂ | ‖z‖ < 1 / 4})
        (f := fun z => ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ^ 2 / lengthScale z ^ 2) (fun z => by positivity)
      have := integral_nonneg (μ := volume.restrict outsideUnitDisk)
        (f := fun z => ‖fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z‖ ^ 2 +
          ‖fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z‖ ^ 2) (fun z => by positivity)
      have := integral_nonneg (μ := volume.restrict ann) (f := fun z => ‖g.2.1 z‖ ^ 2) (fun z => by positivity)
      linarith
    refine (hCH g.2.1 (isRapidlyDecaying_of_mem_rapidEquivariantSubmodule g.2)).trans ?_
    calc _ ≤ CH' * ((∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ^ 2 / lengthScale z ^ 2) +
        (∫ z in outsideUnitDisk, (‖fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z‖ ^ 2 +
          ‖fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z‖ ^ 2)) +
        ∫ z in ann, ‖g.2.1 z‖ ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCH'0
        linarith
  clear_value X Y Nn J I3c CH'
  have hip := algebraScale_inner_zero_self D hD 𝒮 h𝒮 g
  have hwn : weightedNormSq 0 0 g.2.1 = ∫ z, ‖g.2.1 z‖ ^ 2 / lengthScale z ^ 2 := by
    simp only [weightedNormSq, weightedDerivNorm_zero_zero]
  have hnu : 𝒮.configScale.levelNorm 0 u = √X := by rw [InnerProductScale.levelNorm, inner_zero_eq_integral_of_isStandardScale h𝒮.configScale_isStandard u, hXdef]
  have hnv : 𝒮.configScale.levelNorm 0 (𝒮.gaugeAct t g u) = √Y := by rw [InnerProductScale.levelNorm, inner_zero_eq_integral_of_isStandardScale h𝒮.configScale_isStandard, hYdef]
  rw [hnu, hnv, InnerProductScale.levelNorm]
  have hg1 := pow_le_pow_left₀ (norm_nonneg _) (hK1 g hg) 2
  refine sqrt_le_of_le_add_mul _ _ _ X Y (by positivity) (by positivity) hX0 hY0 ?_
  rw [hip, ← hwn]
  have : CH' * (2 * c0 ^ 2 * Nn + 2 * Cw * K2 ^ 2 * J + 2 * c0 ^ 2 * Nn + I3c) ≤
      CH' * (2 * Cw * K2 ^ 2 * J + I3c) + CH' * (8 * c0 ^ 2 * Cn ^ 2) * (X + Y) := by
    have h4 : 4 * c0 ^ 2 * Nn ≤ 4 * c0 ^ 2 * (2 * Cn ^ 2 * (X + Y)) := mul_le_mul_of_nonneg_left hN (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 hCH'0
    calc CH' * (2 * c0 ^ 2 * Nn + 2 * Cw * K2 ^ 2 * J + 2 * c0 ^ 2 * Nn + I3c)
        = CH' * (2 * Cw * K2 ^ 2 * J + I3c) + CH' * (4 * c0 ^ 2 * Nn) := by ring
      _ ≤ CH' * (2 * Cw * K2 ^ 2 * J + I3c) + CH' * (4 * c0 ^ 2 * (2 * Cn ^ 2 * (X + Y))) := by linarith
      _ = _ := by ring
  linarith

end MonopoleEquations.GaugeGroupL2Bounds
