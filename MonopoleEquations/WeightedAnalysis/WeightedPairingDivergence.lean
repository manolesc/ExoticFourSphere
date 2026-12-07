import MonopoleEquations.WeightedAnalysis.WeightedPairingIntegrability
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPairingAdjoint
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem gaugeAlgebraFunction_zero_fst (D : CouplingPath) (γS : rapidEquivariantSubmodule gaugeNegationSymmetry) : gaugeAlgebraFunction ((0 : D.gaugeAlgebraLimitSubspace), γS) = fun x => connectionWeight x • γS.1 x := by
  funext x; simp [gaugeAlgebraFunction, CouplingPath.gaugeAlgebraAngularTransport]

theorem couplingWeightedInner_smul_right (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (x y : GaugeAlgebra) : couplingWeightedInner t x (a • y) = a * couplingWeightedInner t x y := by
  simp only [couplingWeightedInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem infinitesimalGaugeAction_eq_zero_of_norm_lt_half [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (ξ : ℂ → GaugeAlgebra) (hξ : ContDiffOn ℝ ∞ ξ originComplement) (z : ℂ) (hz : z ∈ originComplement) (h : ‖z‖ < 1 / 2) :
    (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z).fst 1 = 0 ∧ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z).fst 3 = 0 ∧
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z).snd = 0 := by
  obtain ⟨-, -, -, -, -, -, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -⟩ := hMD D hD
  have hτs := (hτ s).1
  have hmz := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ hτs
  have hsm : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := hmz.1
  have hchi : PlanarFieldEquations.radialCutoff z = 1 := ((Fact.out : InterpolatedMetricFamilyProperties).2.1 z).2.2.1 h.le
  have hsd := (Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ hτs (D.path.exponentsAt s)
  have hc : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) originComplement := hsd.1
  have hcd : DifferentiableAt ℝ (D.referenceConfigurationAt s) z :=
    (hc.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  have hξd : DifferentiableAt ℝ ξ z :=
    (hξ.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  have hinf := ((Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement hsm D.couplings (D.referenceConfigurationAt s) (D.referenceConfigurationAt s) z hz hcd hcd).2.2.2.2.2.2.2 ξ hξd
  have e := hsd.2.2 z hz
  have ha1 : firstFiberPotential (D.referenceConfigurationAt s) z = 0 := by
    change firstFiberPotential (referenceConfiguration _ _) z = 0; rw [e.2.2.2.2.1, hchi]; simp
  have ha3 : secondFiberPotential (D.referenceConfigurationAt s) z = 0 := by
    change secondFiberPotential (referenceConfiguration _ _) z = 0; rw [e.2.2.2.2.2.1, hchi]; simp
  have hph : spinorField (D.referenceConfigurationAt s) z = 0 := by
    change spinorField (referenceConfiguration _ _) z = 0; rw [e.2.2.2.2.2.2, hchi]; simp
  rw [hinf]
  refine ⟨?_, ?_, ?_⟩
  · show -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ξ z) = 0
    rw [ha1]; simp
  · show -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ξ z) = 0
    rw [ha3]; simp
  · show infinitesimalRepresentation (ξ z) (spinorField (D.referenceConfigurationAt s) z) = 0
    rw [hph]; simp

theorem inner_connectionComponent_fieldPairingScale_div_sq {t S : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * S f = 2 * t f) (ht : ∀ f, 0 < t f)
    (D : CouplingPath) (s : ℝ) (z : ℂ) (a y : FieldSpace) (i : Fin 4) (n w V l : ℝ) (hl : l ≠ 0)
    (hn : (![D.weightedPairingRatio s z, D.pairingRatio s z, D.weightedPairingRatio s z, D.pairingRatio s z] i) = n) (hwi : (![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.baseConnectionWeight s z, D.fiberConnectionWeight s z] i) = w)
    (hDS : D.sqrtTwiceCoupling = S) (h : n = w ^ 2 * V * l ^ 2 ∨ y.fst i = 0) :
    ⟪a.fst i, (D.fieldPairingScale s z y).fst i⟫ / l ^ 2 = (1 / 2) * couplingWeightedInner t ((D.fieldNormalization s z a).fst i) ((D.fieldNormalization s z y).fst i) * V := by
  rw [fieldPairingScale_fst, fieldNormalization_fst, fieldNormalization_fst, hn, hwi, hDS]
  exact inner_smul_div_sq_eq_couplingWeightedInner hS ht _ _ n w V l hl h

theorem inner_spinor_fieldPairingScale_div_sq (D : CouplingPath) (s : ℝ) (z : ℂ) (a y : FieldSpace) (V l : ℝ) (hl : l ≠ 0)
    (h : D.pairingRatio s z = D.spinorWeight s z ^ 2 * V * l ^ 2 ∨ y.snd = 0) :
    ⟪a.snd, (D.fieldPairingScale s z y).snd⟫ / l ^ 2 = ⟪(D.fieldNormalization s z a).snd, (D.fieldNormalization s z y).snd⟫ * V := by
  rw [fieldPairingScale_snd, fieldNormalization_snd, fieldNormalization_snd]
  exact inner_smul_div_sq_eq_inner_smul_smul_mul _ _ _ _ V l hl h

theorem inner_add_inner_div_sq_eq_divergence [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact RealizationFieldEquationFormulas] [Fact GaugeFixingIntegrationByParts] [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry)
    (γ γN γS : rapidEquivariantSubmodule gaugeNegationSymmetry) (w : rapidEquivariantSubmodule fieldNegationSymmetry) (hN : ∀ z ∈ originComplement, γN.1 z = D.weightedPairingRatio s z • γ.1 z)
    (hS : ∀ z ∈ originComplement, γS.1 z = InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z))
    (hw : ∀ z ∈ originComplement, w.1 z = D.fieldPairingScale s z ((𝒮.infinitesimalAction s 0 (0, γS)).1 z)) (z : ℂ) (hz : z ∈ originComplement) :
    ⟪(𝒮.gaugeFixing s 0 u).1 z, γN.1 z⟫ / lengthScale z ^ 2 + ⟪u.1 z, w.1 z⟫ / lengthScale z ^ 2 =
      -(1 / 2) * (derivAlongReal (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (D.variation s u.1) x) (connectionWeight x • γS.1 x)) z +
        derivAlongImag (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (D.variation s u.1) x) (connectionWeight x • γS.1 x)) z) := by
  have hG := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, hωw, -, -, hzz, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, hSt, hE, hwa, hwh, hwf, -⟩ := hMD D hD
  have hS2 : ∀ f, D.sqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 2 * D.couplings f := fun f => (hSt f).2.2
  have hSi : ∀ f, D.sqrtTwiceCoupling f * D.invSqrtTwiceCoupling f = 1 := fun f => (hSt f).2.1
  have ht : ∀ f, 0 < D.couplings f := fun f => (hSt f).1
  have hl : 0 < lengthScale z := (hG.2.2.1 z).1
  have hl1 : 0 < doubledLengthScale z := (hzz z).2.2.2.1
  have hρ : 0 < slowWeight z := by linarith [(hG.2.2.1 z).2.2.1]
  have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hd := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s (0 : rapidEquivariantSubmodule fieldNegationSymmetry)
  rw [configuration_zero] at hd
  obtain ⟨hc, -, -, hdz⟩ := hd
  obtain ⟨-, -, -, -, -, hδ, hdξ⟩ := hdz z hz
  have hδu := (hδ u).2
  have hy := hdξ (0, γS)
  rw [gaugeAlgebraFunction_zero_fst] at hy
  have hv : ContDiffOn ℝ ∞ (D.variation s u.1) originComplement := ((Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u).2.1
  have hξ : ContDiffOn ℝ ∞ (fun x => connectionWeight x • γS.1 x) originComplement := hωw.contDiffOn.smul (γS.2.1 0).contDiffOn
  have hgf := (Fact.out : GaugeFixingIntegrationByParts) D hD s (D.referenceConfigurationAt s) (D.variation s u.1) (fun x => connectionWeight x • γS.1 x) hc hv hξ z hz
  set y := (𝒮.infinitesimalAction s 0 (0, γS)).1 z with hy_def
  set ι := planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => connectionWeight x • γS.1 x) z with hι_def
  have hι : D.fieldNormalization s z y = ι := hy
  have hvz : D.variation s u.1 z = D.fieldNormalization s z (u.1 z) := rfl
  set V := (D.warpedMetricAt s).volumeDensity z with hV
  have L1 : ⟪(𝒮.gaugeFixing s 0 u).1 z, γN.1 z⟫ / lengthScale z ^ 2 =
      (1 / 2) * couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) (connectionWeight z • γS.1 z) * V := by
    rw [hδu, hN z hz, gaugeNormalization_apply, real_inner_smul_left, real_inner_smul_right, InfinitesimalGaugeAlgebra.inner_couplingScale,
      inner_couplingScale_invSqrtTwiceCoupling hS2 hSi ht, hS z hz, couplingWeightedInner_smul_right]
    have h4 := baseConnectionDualWeight_mul_weightedPairingRatio D s z (hE s z) hl hl1 hρ hW1
    field_simp
    linear_combination (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z))) * h4
  have hcase : doubledLengthScale z = 1 ∨ (y.fst 1 = 0 ∧ y.fst 3 = 0 ∧ y.snd = 0) := by
    by_cases h2 : 1 / 2 ≤ ‖z‖
    · exact Or.inl ((hzz z).2.2.2.2.2.1 h2)
    · right
      obtain ⟨i1, i3, isn⟩ := infinitesimalGaugeAction_eq_zero_of_norm_lt_half D hD s _ hξ z hz (lt_of_not_ge h2)
      rw [← hι_def, ← hι] at i1 i3 isn
      rw [fieldNormalization_fst] at i1 i3
      rw [fieldNormalization_snd] at isn
      have pwh := (hwh.pos s z hz).ne'
      have pwf := (hwf.pos s z hz).ne'
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, smul_eq_zero, pwh, pwf,
        false_or] at i1 i3 isn
      exact ⟨eq_zero_of_couplingScale_eq_zero hSi i1, eq_zero_of_couplingScale_eq_zero hSi i3, isn⟩
  have hii := weightedPairingRatio_eq D s z (hE s z) hl hl1 hρ hW1
  have c13 : ∀ i : Fin 4, i = 1 ∨ i = 3 → D.pairingRatio s z = D.fiberConnectionWeight s z ^ 2 * V * lengthScale z ^ 2 ∨ y.fst i = 0 := by
    intro i hi
    rcases hcase with h1 | ⟨h1, h3, -⟩
    · exact Or.inl (pairingRatio_eq_of_doubledLengthScale_eq_one D s z (hE s z) hl hl1 hρ hW1 h1).1
    · rcases hi with rfl | rfl
      · exact Or.inr h1
      · exact Or.inr h3
  have csp : D.pairingRatio s z = D.spinorWeight s z ^ 2 * V * lengthScale z ^ 2 ∨ y.snd = 0 := by
    rcases hcase with h1 | ⟨-, -, h3⟩
    · exact Or.inl (pairingRatio_eq_of_doubledLengthScale_eq_one D s z (hE s z) hl hl1 hρ hW1 h1).2
    · exact Or.inr h3
  have hl0 : lengthScale z ≠ 0 := hl.ne'
  have s0 := inner_connectionComponent_fieldPairingScale_div_sq hS2 ht D s z (u.1 z) y 0 _ _ V _ hl0 rfl rfl rfl (Or.inl hii)
  have s1 := inner_connectionComponent_fieldPairingScale_div_sq hS2 ht D s z (u.1 z) y 1 _ _ V _ hl0 rfl rfl rfl (c13 1 (by simp))
  have s2 := inner_connectionComponent_fieldPairingScale_div_sq hS2 ht D s z (u.1 z) y 2 _ _ V _ hl0 rfl rfl rfl (Or.inl hii)
  have s3 := inner_connectionComponent_fieldPairingScale_div_sq hS2 ht D s z (u.1 z) y 3 _ _ V _ hl0 rfl rfl rfl (c13 3 (by simp))
  have sp := inner_spinor_fieldPairingScale_div_sq D s z (u.1 z) y V _ hl0 csp
  have hinn := (Fact.out : FieldComponentProperties).2.2.1
  have L2 : ⟪u.1 z, w.1 z⟫ / lengthScale z ^ 2 = (1 / 2) * ((∑ i, couplingWeightedInner D.couplings ((D.variation s u.1 z).fst i) (ι.fst i)) +
      2 * ⟪(D.variation s u.1 z).snd, ι.snd⟫) * V := by
    rw [hw z hz, hinn, Fin.sum_univ_four, Fin.sum_univ_four, add_div, add_div, add_div, add_div, s0, s1, s2, s3,
      sp, hvz, ← hι]
    ring
  rw [L1, L2]
  linear_combination (1 / 2) * hgf
end WeightedPairingAdjoint
end MonopoleEquations
