import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ZeroPerturbation

theorem conjugate_zero (k : SpinGaugeMonoid 2 2) : BoundedPolynomialMap.conjugate k (0 : BoundedPolynomialMap) = 0 := by
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

theorem eval_zero (v : MatterSpace) : BoundedPolynomialMap.eval (0 : BoundedPolynomialMap) v = 0 := by
  simp [BoundedPolynomialMap.eval]

theorem admissiblePerturbation_zero (R₁ R₂ α : ℝ) : AdmissiblePerturbation R₁ R₂ α (0 : ℂ → BoundedPolynomialMap) where
  contDiff := contDiff_const
  eq_zero_of_norm_le_or_ge := fun _ _ => rfl
  isEquivariant := fun _ _ _ => conjugate_zero _
  eq_conj_rotation := fun _ => (conjugate_zero _).symm

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem continuous_coshWeight : Continuous coshWeight :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul
    (Real.continuous_cosh.comp Complex.continuous_im)

end ZeroPerturbation

theorem weightedSolutionDefectIntegrable_of_defectInequality [Fact DefectInequality] : WeightedSolutionDefectIntegrable := by
  intro t₀ t' h₀ h' R₁ R₂ e hR he τ y c hg hs
  exact ((Fact.out : DefectInequality) t₀ t' h₀ h' R₁ R₂ e hR he τ y c hg hs).1

instance instFactWeightedSolutionDefectIntegrable [Fact DefectInequality] : Fact WeightedSolutionDefectIntegrable := ⟨weightedSolutionDefectIntegrable_of_defectInequality⟩

theorem defectVanishesAtEndpoint_of_defectInequality [Fact DefectInequality] [Fact ExcessDensityBounds] [Fact CutoffSeedEquationEstimate] [Fact PointwiseSumOfSquaresIdentity] [Fact InterpolatedMetricFamilyProperties]
    [Fact WeightedGaugeGroupAction] : DefectVanishesAtEndpoint := by
  intro t₀ t' h₀ h' y c hg hs z hz
  have hM : InterpolatedMetricFamilyProperties := Fact.out
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := hM.2.2.2.1
  have hvol : ∀ z, hyperbolicPlaneProductMetric.volumeDensity z = coshWeight z := fun z => (hM.2.2.2.2.1 z).2.1
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsm : (warpedMetric 1).IsSmoothPositiveOn puncturedPlane := (hM.2.2.2.2.2.1 1 h1).1
  have hopen : IsOpen puncturedPlane := hsm.isOpen
  have hc : ContDiffOn ℝ ∞ c puncturedPlane := by
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : WeightedGaugeGroupAction) 1 h1 y
    exact (h8 c hs.weightedConfiguration).1
  obtain ⟨C, -, hQ, hnn, -⟩ := (Fact.out : CutoffSeedEquationEstimate) t₀ t' h₀ h'
  have hQ0 : equationWeightedNormSq (doubletCouplings t₀ t') (0 : EquationSpace) = 0 :=
    le_antisymm (by simpa using (hQ 0).2) (hQ 0).1
  have ht₀ : (0 : ℝ) < t₀ := by linarith
  have ht' : (0 : ℝ) < t' := by linarith
  have hdc : ContinuousOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) puncturedPlane := by
    have := (Fact.out : PointwiseSumOfSquaresIdentity) (warpedMetric 1) puncturedPlane hsm t₀ t' c ht₀ ht' hc
    rw [hm] at this
    exact this.2.2.1.continuousOn
  have hDL := (Fact.out : DefectInequality) t₀ t' h₀ h' 2 3 0 le_rfl (ZeroPerturbation.admissiblePerturbation_zero 2 3 _) 1 y c hg hs
  have hfun : defectVolumeDensity t₀ t' 1 c = fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z := by
    funext x
    simp only [defectVolumeDensity, hm, hvol]
  obtain ⟨hint, hle⟩ := hDL
  have hzero : (∫ x in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') (((0 : ℂ → BoundedPolynomialMap) x).eval (spinorField c x)) * (warpedMetric 1).volumeDensity x) = 0 := by
    have : ∀ x, equationWeightedNormSq (doubletCouplings t₀ t') (((0 : ℂ → BoundedPolynomialMap) x).eval (spinorField c x)) * (warpedMetric 1).volumeDensity x = 0 := fun x => by
      rw [Pi.zero_apply, ZeroPerturbation.eval_zero, hQ0, zero_mul]
    simp only [this, integral_zero]
  have hex : ∫ x in puncturedPlane, excessDensity 1 x = 0 := by
    rw [(Fact.out : ExcessDensityBounds).1]
    simp
  rw [hzero, hex, add_zero] at hle
  rw [hfun] at hint hle
  have hnonneg : ∀ x, 0 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c x * coshWeight x := fun x =>
    mul_nonneg (hnn hyperbolicPlaneProductMetric c x) (ZeroPerturbation.coshWeight_pos x).le
  have hint0 : ∫ x in puncturedPlane, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c x * coshWeight x = 0 :=
    le_antisymm hle (setIntegral_nonneg hopen.measurableSet fun x _ => hnonneg x)
  have hae : (fun x => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c x * coshWeight x) =ᵐ[volume.restrict puncturedPlane] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint).1 hint0
  have heq := Measure.eqOn_open_of_ae_eq hae hopen (hdc.mul ZeroPerturbation.continuous_coshWeight.continuousOn)
    continuousOn_const hz
  exact (mul_eq_zero.1 heq).resolve_right (ZeroPerturbation.coshWeight_pos z).ne'

instance instFactDefectVanishesAtEndpoint [Fact DefectInequality] [Fact ExcessDensityBounds]
    [Fact CutoffSeedEquationEstimate] [Fact PointwiseSumOfSquaresIdentity] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedGaugeGroupAction] :
    Fact DefectVanishesAtEndpoint := ⟨defectVanishesAtEndpoint_of_defectInequality⟩

end MonopoleEquations
