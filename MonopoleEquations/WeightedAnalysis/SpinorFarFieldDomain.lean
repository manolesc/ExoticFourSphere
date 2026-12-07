import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ConfigurationFarField

theorem fieldNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (v : FieldSpace) : (D.fieldNormalization s z v).snd = D.spinorWeight s z • v.snd := rfl

theorem configuration_snd (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) :
    (D.configuration s u z).snd = (D.referenceConfigurationAt s z).snd + D.spinorWeight s z • (u z).snd := rfl

theorem referenceFamily_snd (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) : (referenceConfiguration τ y z).snd = (1 - diskCutoff z) • basePointSpinor + 0 := rfl

theorem referenceConfigurationAt_snd_of_one_le_norm (hW : ScaleFunctionsProperties) (D : CouplingPath) (s : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : (D.referenceConfigurationAt s z).snd = basePointSpinor := by
  have h0 : WeightedPuncturedPlane.diskCutoff z = 0 := (hW.2.1 z).2.2.2 hz
  change (1 - WeightedPuncturedPlane.diskCutoff z) • basePointSpinor + 0 = basePointSpinor
  simp [h0]

theorem spinorWeight_of_one_le_norm (hW : ScaleFunctionsProperties) (D : CouplingPath) (s : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    D.spinorWeight s z = (slowWeight z * √(coshWeight z))⁻¹ := by
  have h1 := ((hW.2.2.1 z).2.2.2.2.2.2 hz).1
  have h2 : lengthScale (2 * z) = 1 := ((hW.2.2.1 (2 * z)).2.2.2.2.2.2 (by rw [norm_mul]; simp; linarith)).1
  simp only [CouplingPath.spinorWeight, CouplingPath.commonWeight, doubledLengthScale, h1, h2, Real.one_rpow, mul_one]

theorem inv_slowWeight_mul_sqrt_nonneg_and_le_one (hW : ScaleFunctionsProperties) (z : ℂ) : 0 ≤ (slowWeight z * √(coshWeight z))⁻¹ ∧ (slowWeight z * √(coshWeight z))⁻¹ ≤ 1 := by
  have hr : 1 ≤ slowWeight z := (hW.2.2.1 z).2.2.1
  have hw : 1 ≤ coshWeight z := one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have hs : 1 ≤ √(coshWeight z) := Real.one_le_sqrt.mpr hw
  have hp : 1 ≤ slowWeight z * √(coshWeight z) := one_le_mul_of_one_le_of_one_le hr hs
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hp⟩

theorem configuration_snd_of_one_le_norm (hW : ScaleFunctionsProperties) (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (D.configuration s u z).snd = basePointSpinor + (slowWeight z * √(coshWeight z))⁻¹ • (u z).snd := by
  rw [configuration_snd, referenceConfigurationAt_snd_of_one_le_norm hW D s z hz, spinorWeight_of_one_le_norm hW D s z hz]

theorem exists_norm_le_mul_levelNorm_eight (hL : ScaledJetPointwiseBound) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hW : ScaleFunctionsProperties) (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hs : IsStandardScale sX) :
    ∃ C, 0 ≤ C ∧ ∀ v : rapidEquivariantSubmodule fieldNegationSymmetry, ∀ z ∈ originComplement, ‖v.1 z‖ ≤ C * sX.levelNorm 8 v := by
  obtain ⟨C1, hC1⟩ := (hL FieldSpace 4).2 8
  obtain ⟨C2, hC2pos, hC2⟩ := hs.exists_inner_self_comparable_weightedNormSq 8
  refine ⟨√(max C1 0 * C2), Real.sqrt_nonneg _, fun v z hz => ?_⟩
  have hR : IsRapidlyDecaying v.1 := v.2.1
  have hsm : ContDiffOn ℝ ∞ v.1 originComplement := (hR 0).contDiffOn
  have hint : Integrable (weightedNormIntegrand 8 (4 + 4) v.1) :=
    ((hT FieldSpace FieldSpace FieldSpace).2.2.2.1 (-10) v.1 (hR (-10))).2.2.2.2 8 (4 + 4) (by norm_num)
  have h1 := hC1 v.1 hsm hint z hz
  have hj : ∀ k, scaledJetNormSq k v.1 z ≤ scaledJetNormSq (k + 1) v.1 z := fun k => (((hJ FieldSpace FieldSpace FieldSpace k).1 v.1 hsm).2 z).2.1
  have hj0 : scaledJetNormSq 0 v.1 z = ‖v.1 z‖ ^ 2 := (((hJ FieldSpace FieldSpace FieldSpace 0).1 v.1 hsm).2 z).2.2
  have hj4nn : 0 ≤ scaledJetNormSq 4 v.1 z := (((hJ FieldSpace FieldSpace FieldSpace 4).1 v.1 hsm).2 z).1
  have hrho : 1 ≤ slowWeight z ^ (2 * (8 : ℝ)) := Real.one_le_rpow (hW.2.2.1 z).2.2.1 (by norm_num)
  have hwn : 0 ≤ weightedNormSq 8 (4 + 4) v.1 := by
    refine integral_nonneg fun x => ?_
    have a1 : 0 ≤ scaledJetNormSq (4 + 4) v.1 x := Finset.sum_nonneg fun j _ => sq_nonneg _
    have a2 : 0 ≤ slowWeight x ^ (2 * (8 : ℝ)) := Real.rpow_nonneg (by linarith [(hW.2.2.1 x).2.2.1]) _
    exact div_nonneg (mul_nonneg a2 a1) (sq_nonneg _)
  have hip : 0 ≤ sX.innerForm 8 v v := (sX.inner_zero_self_nonneg v).trans (sX.inner_zero_le 8 v)
  have hnrm : sX.levelNorm 8 v ^ 2 = sX.innerForm 8 v v := Real.sq_sqrt hip
  have h2 : weightedNormSq 8 (4 + 4) v.1 ≤ C2 * sX.innerForm 8 v v := (hC2 v).2
  have hsq : ‖v.1 z‖ ^ 2 ≤ max C1 0 * C2 * sX.levelNorm 8 v ^ 2 := by
    rw [hnrm, ← hj0]
    have e1 : scaledJetNormSq 0 v.1 z ≤ scaledJetNormSq 4 v.1 z := ((((hj 0).trans (hj 1)).trans (hj 2)).trans (hj 3))
    have e2 : scaledJetNormSq 4 v.1 z ≤ slowWeight z ^ (2 * (8 : ℝ)) * scaledJetNormSq 4 v.1 z := le_mul_of_one_le_left hj4nn hrho
    have e3 : C1 * weightedNormSq 8 (4 + 4) v.1 ≤ max C1 0 * weightedNormSq 8 (4 + 4) v.1 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hwn
    have e4 : max C1 0 * weightedNormSq 8 (4 + 4) v.1 ≤ max C1 0 * (C2 * sX.innerForm 8 v v) :=
      mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    rw [mul_assoc]
    linarith
  have hn0 : 0 ≤ sX.levelNorm 8 v := Real.sqrt_nonneg _
  calc ‖v.1 z‖ = √(‖v.1 z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(max C1 0 * C2 * sX.levelNorm 8 v ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(max C1 0 * C2) * sX.levelNorm 8 v := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hn0]

theorem exists_norm_le_div_norm (hT : ScaledDerivBoundedCalculus) (hW : ScaleFunctionsProperties) (v : rapidEquivariantSubmodule fieldNegationSymmetry) : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖v.1 z‖ ≤ C / ‖z‖ := by
  obtain ⟨C, hC⟩ := ((hT FieldSpace FieldSpace FieldSpace).2.2.2.1 (-1) v.1 (v.2.1 (-1))).2.1
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have hz0 : z ∈ originComplement := by
    show z ≠ 0
    intro h; rw [h, norm_zero] at hz; linarith
  have hr := ((hW.2.2.1 z).2.2.2.2.2.2 hz).2.1
  have hzp : 0 < ‖z‖ := by linarith
  have hrp : 0 < slowWeight z := by linarith
  have h1 := hC z hz0
  rw [Real.rpow_neg_one] at h1
  have h2 : (slowWeight z)⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hzp hr
  have h3 : C * (slowWeight z)⁻¹ ≤ max C 0 * (slowWeight z)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h4 : max C 0 * (slowWeight z)⁻¹ ≤ max C 0 * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  rw [div_eq_mul_inv]
  linarith

theorem exists_le_two_sub_of_lt_two (f : ℂ → ℝ) (R₁ R m : ℝ) (h0 : 0 < R₁) (hf : ContinuousOn f originComplement) (hlt : ∀ z, R₁ ≤ ‖z‖ → f z < 2)
    (hm : m < 2) (hR : ∀ z, R ≤ ‖z‖ → f z ≤ m) : ∃ η > 0, ∀ z, R₁ ≤ ‖z‖ → f z ≤ 2 - η := by
  set K : Set ℂ := {z | R₁ ≤ ‖z‖} ∩ Metric.closedBall 0 (max R R₁)
  have hK : IsCompact K := (isCompact_closedBall 0 (max R R₁)).inter_left (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ originComplement := fun z hz => by
    show z ≠ 0
    intro h; have h1 := hz.1; simp only [Set.mem_ofPred_eq, h, norm_zero] at h1; linarith
  have hne : K.Nonempty := ⟨(R₁ : ℂ), by
    refine ⟨?_, ?_⟩
    · show R₁ ≤ ‖(R₁ : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      exact le_max_right _ _⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (hf.mono hKO)
  have hfx : f x < 2 := hlt x hx.1
  refine ⟨min (2 - f x) (2 - m), lt_min (by linarith) (by linarith), fun z hz => ?_⟩
  by_cases hzK : ‖z‖ ≤ max R R₁
  · have : z ∈ K := ⟨hz, by rw [Metric.mem_closedBall, dist_zero_right]; exact hzK⟩
    have h5 : f z ≤ f x := hmax this
    have := min_le_left (2 - f x) (2 - m)
    linarith
  · have h1 : R ≤ ‖z‖ := by
      push Not at hzK; exact (le_max_left _ _).trans hzK.le
    have := hR z h1
    have := min_le_right (2 - f x) (2 - m)
    linarith

end ConfigurationFarField
open ConfigurationFarField

theorem realizationDomainCondition_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact RealizationFieldEquationFormulas] [Fact SeedReferenceProperties] :
    SpinorBoundDomainOpen := by
  intro D hD 𝒮 hM R₁ hR₁
  have hW : ScaleFunctionsProperties := Fact.out
  have hDict : RealizationFieldEquationFormulas := Fact.out
  have hmem_iff : ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), u ∈ D.spinorBoundDomain R₁ ↔ ∀ z, R₁ ≤ ‖z‖ → ‖(D.configuration s u.1 z).snd‖ < 2 := by
    intro s u
    show (∀ z, R₁ ≤ ‖z‖ → ‖(D.configuration 0 u.1 z).snd‖ < 2) ↔ _
    refine forall_congr' fun z => imp_congr_right fun hz => ?_
    rw [configuration_snd_of_one_le_norm hW D 0 _ z (by linarith), configuration_snd_of_one_le_norm hW D s _ z (by linarith)]
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_levelNorm_eight Fact.out Fact.out Fact.out hW 𝒮.configScale hM.configScale_isStandard
  have hP3 : ∀ δ > (0 : ℝ), ∃ ε > 0, ∀ s (u u' : rapidEquivariantSubmodule fieldNegationSymmetry), 𝒮.configScale.levelNorm 8 (u' - u) < ε → ∀ z, 1 ≤ ‖z‖ →
      ‖(D.configuration s u'.1 z).snd - (D.configuration s u.1 z).snd‖ < δ := by
    intro δ hδ
    have hK : 0 ≤ ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C := mul_nonneg (norm_nonneg _) hC0
    refine ⟨δ / (‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C + 1), by positivity, fun s u u' hn z hz => ?_⟩
    have hz0 : z ∈ originComplement := by
      show z ≠ 0
      intro h; rw [h, norm_zero] at hz; linarith
    rw [configuration_snd_of_one_le_norm hW D s _ z hz, configuration_snd_of_one_le_norm hW D s _ z hz, add_sub_add_left_eq_sub, ← smul_sub]
    have e : (u'.1 z).snd - (u.1 z).snd = spinorComponent ((u' - u).1 z) := by
      rw [Submodule.coe_sub, Pi.sub_apply, map_sub]; rfl
    rw [e, norm_smul]
    have hw := inv_slowWeight_mul_sqrt_nonneg_and_le_one hW z
    have hnn : 0 ≤ 𝒮.configScale.levelNorm 8 (u' - u) := Real.sqrt_nonneg _
    have h1 : ‖spinorComponent ((u' - u).1 z)‖ ≤ ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C * 𝒮.configScale.levelNorm 8 (u' - u) := by
      rw [mul_assoc]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hC _ z hz0) (norm_nonneg _))
    have h2 : ‖(slowWeight z * √(coshWeight z))⁻¹‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2
    have h3 : ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C * 𝒮.configScale.levelNorm 8 (u' - u) ≤
        ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C * (δ / (‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C + 1)) :=
      mul_le_mul_of_nonneg_left hn.le hK
    have h4 : ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C * (δ / (‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * C + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    calc ‖(slowWeight z * √(coshWeight z))⁻¹‖ * ‖spinorComponent ((u' - u).1 z)‖ ≤ 1 * ‖spinorComponent ((u' - u).1 z)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < δ := by linarith
  refine ⟨⟨?_, ?_⟩, hmem_iff, hP3⟩
  · intro t g hg u hu
    have hu' := (hmem_iff t u).1 hu
    refine (hmem_iff t _).2 fun z hz => ?_
    have hz0 : z ∈ originComplement := by
      show z ≠ 0
      intro h; rw [h, norm_zero] at hz; linarith
    rw [((hDict D hD 𝒮 hM t u).2.2.2 z hz0).2.2.2.1 g hg |>.1]
    show ‖bifundamentalDoubletFirstRep.groupAction (gaugeTransformation g z) (D.configuration t u.1 z).snd‖ < 2
    rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction (((hM.mem_gaugeGroup_iff g).1 hg).2 z hz0).1]
    exact hu' z hz
  · intro u hu
    have hu' := (hmem_iff 0 u).1 hu
    have ha : ‖basePointSpinor‖ < 2 := by
      have h3 : ‖basePointSpinor‖ ^ 2 = 3 := (Fact.out : SeedReferenceProperties).2.2.1
      nlinarith [norm_nonneg basePointSpinor]
    obtain ⟨Cu, hCu0, hCu⟩ := exists_norm_le_div_norm Fact.out hW u
    have hcont : ContinuousOn (fun z => ‖(D.configuration 0 u.1 z).snd‖) originComplement :=
      ((spinorComponent : FieldSpace →L[ℝ] MatterSpace).continuous.comp_continuousOn (hDict D hD 𝒮 hM 0 u).1.continuousOn).norm
    have hpos : 0 < 2 - ‖basePointSpinor‖ := by linarith
    obtain ⟨η, hη, hη'⟩ := exists_le_two_sub_of_lt_two _ R₁ (max 1 (2 * (‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * Cu) / (2 - ‖basePointSpinor‖)))
      ((2 + ‖basePointSpinor‖) / 2) (by linarith) hcont hu' (by linarith) (by
        intro z hz
        have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
        have hz2 : 2 * (‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * Cu) / (2 - ‖basePointSpinor‖) ≤ ‖z‖ := (le_max_right _ _).trans hz
        have hzp : 0 < ‖z‖ := by linarith
        rw [configuration_snd_of_one_le_norm hW D 0 _ z hz1]
        have hw := inv_slowWeight_mul_sqrt_nonneg_and_le_one hW z
        have h1 : ‖(slowWeight z * √(coshWeight z))⁻¹ • (u.1 z).snd‖ ≤ ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * Cu / ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1]
          have hs : ‖(u.1 z).snd‖ ≤ ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * ‖u.1 z‖ := (spinorComponent : FieldSpace →L[ℝ] MatterSpace).le_opNorm (u.1 z)
          have h5 : ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * ‖u.1 z‖ ≤ ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * (Cu / ‖z‖) :=
            mul_le_mul_of_nonneg_left (hCu z hz1) (norm_nonneg _)
          rw [mul_div_assoc]
          calc (slowWeight z * √(coshWeight z))⁻¹ * ‖(u.1 z).snd‖ ≤ 1 * ‖(u.1 z).snd‖ :=
                mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
            _ ≤ _ := by linarith
        have h2 : ‖(spinorComponent : FieldSpace →L[ℝ] MatterSpace)‖ * Cu / ‖z‖ ≤ (2 - ‖basePointSpinor‖) / 2 := by
          rw [div_le_iff₀ hzp]
          rw [div_le_iff₀ hpos] at hz2
          nlinarith
        calc ‖basePointSpinor + (slowWeight z * √(coshWeight z))⁻¹ • (u.1 z).snd‖ ≤ ‖basePointSpinor‖ + ‖(slowWeight z * √(coshWeight z))⁻¹ • (u.1 z).snd‖ :=
              norm_add_le _ _
          _ ≤ (2 + ‖basePointSpinor‖) / 2 := by linarith)
    obtain ⟨ε, hε, hε'⟩ := hP3 η hη
    refine ⟨ε, hε, fun u' hn => ?_⟩
    refine (hmem_iff 0 u').2 fun z hz => ?_
    have h1 := hε' 0 u u' hn z (by linarith)
    have h2 := hη' z hz
    calc ‖(D.configuration 0 u'.1 z).snd‖ = ‖(D.configuration 0 u.1 z).snd + ((D.configuration 0 u'.1 z).snd - (D.configuration 0 u.1 z).snd)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖(D.configuration 0 u.1 z).snd‖ + ‖(D.configuration 0 u'.1 z).snd - (D.configuration 0 u.1 z).snd‖ := norm_add_le _ _
      _ < 2 := by linarith

instance instFactSpinorBoundDomainOpen
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact RealizationFieldEquationFormulas] [Fact SeedReferenceProperties] :
    Fact SpinorBoundDomainOpen := ⟨realizationDomainCondition_holds⟩
end MonopoleEquations
