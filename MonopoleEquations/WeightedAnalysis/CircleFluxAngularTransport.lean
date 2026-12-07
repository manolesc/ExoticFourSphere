import MonopoleEquations.WeightedAnalysis.CircleFluxPairing
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CircleFluxIntegral
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem mkField_zero : mkField (fun _ => 0) 0 = 0 := rfl
theorem mkField_vec_zero : mkField ![0, 0, 0, 0] 0 = 0 := by
  have : (![0, 0, 0, 0] : Fin 4 → GaugeAlgebra) = fun _ => 0 := by ext1 i; fin_cases i <;> rfl
  rw [this]; rfl
theorem cutoff_eq_one_of_norm_le [Fact ScaleFunctionsProperties] {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : diskCutoff z = 1 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.1 h
theorem cutoff_eq_zero_of_one_le_norm [Fact ScaleFunctionsProperties] {z : ℂ} (h : 1 ≤ ‖z‖) : diskCutoff z = 0 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.2 h
theorem contDiff_cutoff [Fact ScaleFunctionsProperties] : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem ne_zero_of_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : z ≠ 0 := hz
theorem puncturedPlane_mem_nhds {z : ℂ} (hz : z ∈ originComplement) : originComplement ∈ 𝓝 z := isOpen_puncturedPlane.mem_nhds hz

theorem fderiv_apply_self_eq_gaugeNegationSymmetry {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement) (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) {z : ℂ}
    (hz : z ∈ originComplement) : fderiv ℝ ζ z z = gaugeNegationSymmetry (fderiv ℝ ζ (-z) (-z)) := by
  have hn : -z ∈ originComplement := neg_ne_zero.2 (ne_zero_of_mem_puncturedPlane hz)
  have hd : DifferentiableAt ℝ ζ (-z) := (hζ.contDiffAt (puncturedPlane_mem_nhds hn)).differentiableAt (by simp)
  have h1 := gaugeNegationSymmetry.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg)
  have hev : ζ =ᶠ[𝓝 z] fun x => gaugeNegationSymmetry (ζ (-x)) := by
    filter_upwards [puncturedPlane_mem_nhds hz] with x hx using hs x hx
  rw [(h1.congr_of_eventuallyEq hev).fderiv]
  simp
theorem contDiffOn_of_isRapidlyDecaying_weighted [Fact WeightProperties] {ζ : ℂ → GaugeAlgebra} (h : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)) :
    ContDiffOn ℝ ∞ ζ originComplement := by
  have hl := (Fact.out : WeightProperties).1
  have hW := (Fact.out : WeightProperties).2.1
  have hpos : ∀ z ∈ originComplement, 0 < √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ) := fun z hz =>
    mul_pos (Real.sqrt_pos.2 (hW.pos z hz)) (Real.rpow_pos_of_pos (hl.pos z hz) _)
  have hw : ContDiffOn ℝ ∞ (fun z => √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) originComplement :=
    (hW.contDiffOn.sqrt fun z hz => (hW.pos z hz).ne').mul (hl.contDiffOn.rpow_const_of_ne fun z hz => (hl.pos z hz).ne')
  refine ((hw.inv fun z hz => (hpos z hz).ne').smul (h 0).contDiffOn).congr fun z hz => ?_
  show ζ z = (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ • ((√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)
  rw [smul_smul, inv_mul_cancel₀ (hpos z hz).ne', one_smul]

variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
include hD

theorem tauAt_mem_Icc [Fact WeightProperties] : D.path.tauAt s ∈ Icc (0 : ℝ) 1 :=
  (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s).1
theorem warpedMetricAt_isSmoothPositiveOn [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement :=
  ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (tauAt_mem_Icc D hD s)).1
theorem firstFiberWarp_neg [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) : (D.warpedMetricAt s).firstFiberWarp (-z) = (D.warpedMetricAt s).firstFiberWarp z :=
  (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (tauAt_mem_Icc D hD s)).2.2.2.1.firstFiberWarp_eq z hz).symm
theorem secondFiberWarp_neg [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) : (D.warpedMetricAt s).secondFiberWarp (-z) = (D.warpedMetricAt s).secondFiberWarp z :=
  (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (tauAt_mem_Icc D hD s)).2.2.2.1.secondFiberWarp_eq z hz).symm
theorem fiberWarpProduct_neg [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) : (D.warpedMetricAt s).fiberWarpProduct (-z) = (D.warpedMetricAt s).fiberWarpProduct z := by
  simp only [WarpedMetric.fiberWarpProduct, firstFiberWarp_neg D hD s hz, secondFiberWarp_neg D hD s hz]
theorem contDiffOn_fiberWarpProduct [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] : ContDiffOn ℝ ∞ (D.warpedMetricAt s).fiberWarpProduct originComplement :=
  (warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_firstFiberWarp.mul (warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_secondFiberWarp
theorem contDiffOn_referenceConfigurationAt [Fact WeightProperties] [Fact SeedReferenceProperties] : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) originComplement :=
  ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).1
theorem differentiableAt_referenceConfigurationAt [Fact WeightProperties] [Fact SeedReferenceProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ (D.referenceConfigurationAt s) z :=
  ((contDiffOn_referenceConfigurationAt D hD s).contDiffAt (puncturedPlane_mem_nhds hz)).differentiableAt (by simp)
theorem referenceConfigurationAt_components_eq [Fact WeightProperties] [Fact SeedReferenceProperties] {z : ℂ} (hz : z ∈ originComplement) :
    potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = (diskCutoff z * z.im / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -(diskCutoff z * z.re / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    firstFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (D.referenceConfigurationAt s) z = (1 - diskCutoff z) • basePointSpinor :=
  (((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).2.2 z hz).2.2

theorem infinitesimalGaugeAction_eq [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement)
    (hξ : DifferentiableAt ℝ ξ z) : planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z =
      mkField ![-(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z), -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ξ z),
        -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z), -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ξ z)]
        (infinitesimalRepresentation (ξ z) (spinorField (D.referenceConfigurationAt s) z)) :=
  ((Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) D.couplings (D.referenceConfigurationAt s) (D.referenceConfigurationAt s) z hz (differentiableAt_referenceConfigurationAt D hD s hz)
    (differentiableAt_referenceConfigurationAt D hD s hz)).2.2.2.2.2.2.2 ξ hξ

theorem contDiffOn_infinitesimalGaugeAction [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {ξ : ℂ → GaugeAlgebra}
    (hξ : ContDiffOn ℝ ∞ ξ originComplement) : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement := by
  have hσ := (warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_logConformalFactor
  have hc := contDiffOn_referenceConfigurationAt D hD s
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp (-(D.warpedMetricAt s).logConformalFactor z)) originComplement := Real.contDiff_exp.comp_contDiffOn hσ.neg
  have hd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ ξ z v) originComplement := fun v =>
    (hξ.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const
  have hcomp : ∀ i, ContDiffOn ℝ ∞ (fun z => (D.referenceConfigurationAt s z).fst i) originComplement := fun i => (connectionComponent i).contDiff.comp_contDiffOn hc
  have hAt : ContDiffOn ℝ ∞ (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s)) originComplement :=
    (Real.contDiff_exp.comp_contDiffOn hσ).smul (hcomp 0)
  have hAh : ContDiffOn ℝ ∞ (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s)) originComplement :=
    (Real.contDiff_exp.comp_contDiffOn hσ).smul (hcomp 2)
  have hbr : ∀ {f g : ℂ → GaugeAlgebra}, ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement →
      ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.bracket (f z) (g z)) originComplement := fun hf hg =>
    (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hf).clm_apply hg
  have hDt : ContDiffOn ℝ ∞ (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement := (hd 1).add (hbr hAt hξ)
  have hDh : ContDiffOn ℝ ∞ (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement := (hd Complex.I).add (hbr hAh hξ)
  have hph : ContDiffOn ℝ ∞ (spinorField (D.referenceConfigurationAt s)) originComplement := spinorComponent.contDiff.comp_contDiffOn hc
  have hG : ContDiffOn ℝ ∞ (fun z => ![-(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ξ z), -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ξ z)]) originComplement := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact (he.smul hDt).neg
    · exact (hbr (hcomp 1) hξ).neg
    · exact (he.smul hDh).neg
    · exact (hbr (hcomp 3) hξ).neg
  have hH : ContDiffOn ℝ ∞ (fun z => infinitesimalRepresentation (ξ z) (spinorField (D.referenceConfigurationAt s) z)) originComplement := (infinitesimalRepresentation.contDiff.comp_contDiffOn hξ).clm_apply hph
  let L : (Fin 4 → GaugeAlgebra) × MatterSpace →L[ℝ] FieldSpace := mkFieldCLM (fun i => (ContinuousLinearMap.proj i : (Fin 4 → GaugeAlgebra) →L[ℝ] GaugeAlgebra) ∘L
    ContinuousLinearMap.fst ℝ (Fin 4 → GaugeAlgebra) MatterSpace) (ContinuousLinearMap.snd ℝ (Fin 4 → GaugeAlgebra) MatterSpace)
  refine (L.contDiff.comp_contDiffOn (hG.prodMk hH)).congr fun z hz => ?_
  rw [infinitesimalGaugeAction_eq D hD s hz ((hξ.contDiffAt (puncturedPlane_mem_nhds hz)).differentiableAt (by simp))]
  rfl

theorem contDiffOn_gaugeAlgebraAngularTransport [Fact TipParallelSectionProperties] {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) : ContDiffOn ℝ ∞ (D.gaugeAlgebraAngularTransport p) originComplement :=
  (((Fact.out : TipParallelSectionProperties) D hD).2.2.1 p hp).2.1.contDiffOn
theorem differentiableAt_gaugeAlgebraAngularTransport [Fact TipParallelSectionProperties] {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ (D.gaugeAlgebraAngularTransport p) z :=
  ((contDiffOn_gaugeAlgebraAngularTransport D hD hp).contDiffAt (puncturedPlane_mem_nhds hz)).differentiableAt (by simp)
theorem gaugeAlgebraAngularTransport_eq_symmetry_neg [Fact TipParallelSectionProperties] {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) :
    D.gaugeAlgebraAngularTransport p z = gaugeNegationSymmetry (D.gaugeAlgebraAngularTransport p (-z)) :=
  ((((Fact.out : TipParallelSectionProperties) D hD).2.2.1 p hp).2.2 z hz).1
theorem fderiv_gaugeAlgebraAngularTransport_apply_one [Fact TipParallelSectionProperties] {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) :
    fderiv ℝ (D.gaugeAlgebraAngularTransport p) z 1 = (-(z.im / ‖z‖ ^ 2)) • InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)) (D.gaugeAlgebraAngularTransport p z) := by
  obtain ⟨-, h0, -, hI⟩ := (((Fact.out : TipParallelSectionProperties) D hD).2.2.1 p hp).2.2 z hz
  rw [one_eq_smul_add_smul_I_mul (ne_zero_of_mem_puncturedPlane hz), map_add, map_smul, map_smul, h0, hI s, smul_zero, zero_add]
theorem fderiv_gaugeAlgebraAngularTransport_apply_I [Fact TipParallelSectionProperties] {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) :
    fderiv ℝ (D.gaugeAlgebraAngularTransport p) z Complex.I = (z.re / ‖z‖ ^ 2) • InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)) (D.gaugeAlgebraAngularTransport p z) := by
  obtain ⟨-, h0, -, hI⟩ := (((Fact.out : TipParallelSectionProperties) D hD).2.2.1 p hp).2.2 z hz
  rw [complexI_eq_smul_add_smul_I_mul (ne_zero_of_mem_puncturedPlane hz), map_add, map_smul, map_smul, h0, hI s, smul_zero, zero_add]

variable [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties]

theorem infinitesimalGaugeAction_smul_transport_eq {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {a : ℂ → ℝ} {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement)
    (hz2 : ‖z‖ ≤ 1 / 2) (ha : DifferentiableAt ℝ a z) (hξ : ξ =ᶠ[𝓝 z] fun w => a w • D.gaugeAlgebraAngularTransport p w) :
    planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = mkField ![-(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * derivAlongReal a z) • D.gaugeAlgebraAngularTransport p z, 0,
      -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * derivAlongImag a z) • D.gaugeAlgebraAngularTransport p z, 0] 0 := by
  have hpd := differentiableAt_gaugeAlgebraAngularTransport D hD hp hz
  have hd : HasFDerivAt (fun w => a w • D.gaugeAlgebraAngularTransport p w)
      (a z • fderiv ℝ (D.gaugeAlgebraAngularTransport p) z + (fderiv ℝ a z).smulRight (D.gaugeAlgebraAngularTransport p z)) z :=
    ha.hasFDerivAt.smul hpd.hasFDerivAt
  have hξd : DifferentiableAt ℝ ξ z := hd.differentiableAt.congr_of_eventuallyEq hξ
  have hfd : ∀ v, fderiv ℝ ξ z v = a z • fderiv ℝ (D.gaugeAlgebraAngularTransport p) z v + fderiv ℝ a z v • D.gaugeAlgebraAngularTransport p z := by
    intro v; rw [hξ.fderiv_eq, hd.fderiv]; simp
  have hξz : ξ z = a z • D.gaugeAlgebraAngularTransport p z := hξ.eq_of_nhds
  obtain ⟨hAt, hAh, ha1, ha3, hph⟩ := referenceConfigurationAt_components_eq D hD s hz
  rw [cutoff_eq_one_of_norm_le hz2] at hAt hAh ha1 ha3 hph
  have hDt : adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = derivAlongReal a z • D.gaugeAlgebraAngularTransport p z := by
    simp only [adjointCovDerivRe, derivAlongReal, hfd, hξz, hAt, fderiv_gaugeAlgebraAngularTransport_apply_one D hD s hp hz, map_smul, ContinuousLinearMap.smul_apply]
    module
  have hDh : adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = derivAlongImag a z • D.gaugeAlgebraAngularTransport p z := by
    simp only [adjointCovDerivIm, derivAlongImag, hfd, hξz, hAh, fderiv_gaugeAlgebraAngularTransport_apply_I D hD s hp hz, map_smul, ContinuousLinearMap.smul_apply]
    module
  rw [infinitesimalGaugeAction_eq D hD s hz hξd, hDt, hDh, ha1, ha3, hph]
  simp [smul_smul]

theorem fieldPairing_mul_volumeDensity_radial_smul_transport {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {A : ℝ → ℝ} {ζ ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement)
    (hz2 : ‖z‖ ≤ 1 / 2) (hζ : DifferentiableAt ℝ ζ z) (hA : DifferentiableAt ℝ A ‖z‖)
    (hξ : ξ =ᶠ[𝓝 z] fun w => A ‖w‖ • D.gaugeAlgebraAngularTransport p w) :
    fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z) * (D.warpedMetricAt s).volumeDensity z =
      deriv A ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) := by
  have ipT_negR : ∀ (a b : GaugeAlgebra), couplingWeightedInner D.couplings a (-b) = -couplingWeightedInner D.couplings a b := by
    intro a b
    have h : -b = (-1 : ℝ) • b := (neg_one_smul ℝ b).symm
    rw [h, couplingWeightedInner_smul_right]
    first
      | ring
      | simp
  have hz0 := ne_zero_of_mem_puncturedPlane hz
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z := (contDiffAt_norm ℝ (n := 1) hz0).differentiableAt (by norm_num)
  have ha : DifferentiableAt ℝ (fun w : ℂ => A ‖w‖) z := hA.comp z hn
  rw [infinitesimalGaugeAction_smul_transport_eq D hD s hp hz hz2 ha hξ, infinitesimalGaugeAction_eq D hD s hz hζ]
  obtain ⟨hAt, hAh, -, -, -⟩ := referenceConfigurationAt_components_eq D hD s hz
  rw [cutoff_eq_one_of_norm_le hz2] at hAt hAh
  have e1 : derivAlongReal (fun w : ℂ => A ‖w‖) z = deriv A ‖z‖ / ‖z‖ * z.re := fderiv_radial_apply_one hz0 hA
  have e2 : derivAlongImag (fun w : ℂ => A ‖w‖) z = deriv A ‖z‖ / ‖z‖ * z.im := fderiv_radial_apply_I hz0 hA
  have e3 : fderiv ℝ ζ z z = z.re • fderiv ℝ ζ z 1 + z.im • fderiv ℝ ζ z Complex.I := by
    have := congrArg (fun v => fderiv ℝ ζ z v) (eq_re_smul_one_add_im_smul_I z)
    simpa only [map_add, map_smul] using this
  rw [e1, e2, e3]
  simp only [fieldPairing, Fin.sum_univ_four, mkField_fst, mkField_snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, inner_zero_right,
    couplingWeightedInner_zero_right, couplingWeightedInner_neg_left, ipT_negR, couplingWeightedInner_smul_left, couplingWeightedInner_smul_right, couplingWeightedInner_add_left, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag,
    hAt, hAh, map_smul, ContinuousLinearMap.smul_apply, WarpedMetric.volumeDensity]
  have hx : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
    rw [← Real.exp_add]; ring_nf
  rw [hx, Real.exp_neg]
  have := Real.exp_pos ((D.warpedMetricAt s).logConformalFactor z)
  field_simp
  ring

theorem infinitesimalGaugeAction_congr_of_eventuallyEq {ξ ξ' : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement) (h : ξ =ᶠ[𝓝 z] ξ') (hd : DifferentiableAt ℝ ξ' z) :
    planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ' z := by
  rw [infinitesimalGaugeAction_eq D hD s hz (hd.congr_of_eventuallyEq h), infinitesimalGaugeAction_eq D hD s hz hd]
  simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, h.fderiv_eq, h.eq_of_nhds]

theorem infinitesimalGaugeAction_eq_zero_of_eventuallyEq_zero {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement) (h : ξ =ᶠ[𝓝 z] fun _ => (0 : GaugeAlgebra)) :
    planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = 0 := by
  rw [infinitesimalGaugeAction_congr_of_eventuallyEq D hD s hz h (differentiableAt_const 0), infinitesimalGaugeAction_eq D hD s hz (differentiableAt_const 0)]
  simp [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag]
  exact mkField_vec_zero

theorem fiberWarpProduct_mul_inner_transport_neg {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) {z : ℂ} (hz : z ∈ originComplement) :
    (D.warpedMetricAt s).fiberWarpProduct (-z) * couplingWeightedInner D.couplings (fderiv ℝ ζ (-z) (-z)) (D.gaugeAlgebraAngularTransport p (-z)) =
      (D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z) := by
  rw [fiberWarpProduct_neg D hD s hz, fderiv_apply_self_eq_gaugeNegationSymmetry hζ hs hz, gaugeAlgebraAngularTransport_eq_symmetry_neg D hD hp hz, couplingWeightedInner_gaugeNegationSymmetry]

end CircleFluxIntegral
end MonopoleEquations
