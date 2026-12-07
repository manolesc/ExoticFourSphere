import MonopoleEquations.ExponentialDecay.JetNormDefectDensityBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

theorem contDiff_basisVector (z₀ : ℂ) (i : Fin 4) : ContDiff ℝ ∞ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i) :=
  (contDiff_orthonormalFrame_normalized z₀).clm_apply contDiff_const

theorem continuousOn_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (z₀ : ℂ) (U : Set RealFourSpace) (hU : IsOpen U)
    (f : RealFourSpace → W) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContinuousOn (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv i f y) U :=
  (hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply
    (contDiff_basisVector z₀ i).continuous.continuousOn

theorem continuous_structureCoeff (z₀ : ℂ) (i j k : Fin 4) : Continuous ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.structureCoeff i j k) := by
  have hv : ∀ i, Continuous ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i) := fun i => (contDiff_basisVector z₀ i).continuous
  have hdv : ∀ i, Continuous (fderiv ℝ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i)) := fun i =>
    (contDiff_basisVector z₀ i).continuous_fderiv (by simp)
  have hl : Continuous (VectorField.lieBracket ℝ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i) ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector j)) := by
    have : VectorField.lieBracket ℝ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i) ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector j) = fun x =>
        fderiv ℝ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector j) x ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i x) - fderiv ℝ ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i) x ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector j x) := by
      exact VectorField.lieBracket_eq ..
    rw [this]
    exact ((hdv j).clm_apply (hv i)).sub ((hdv i).clm_apply (hv j))
  exact (EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ).continuous.comp ((continuous_coframe_orthonormalFrame_normalized z₀).clm_apply hl)

theorem continuousOn_jetNormSq [Fact NormalizedMetricIdentities] [Fact WarpedFrameFormulas] (t₀ t' U₀ b : ℝ) (z₀ : ℂ) (c : ℂ → FieldSpace) (e : ℂ → BoundedPolynomialMap)
    (hD : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e) :
    ContinuousOn ((localConfigurationOnDisc z₀ c).jetNormSq bifundamentalDoubletFirstRep 0) (planeComplexCoord ⁻¹' ball z₀ 5) := by
  have hU : IsOpen (planeComplexCoord ⁻¹' ball z₀ 5) := isOpen_ball.preimage complexCoordL.continuous
  have hok := localConfigurationOnDisc_isSmooth hD
  have hA : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have hAj : ∀ j, ContDiffOn ℝ ∞ (fun y => liftedPotential c y j) (planeComplexCoord ⁻¹' ball z₀ 5) := fun j =>
    (piLpProj GaugeAlgebra j).contDiff.comp_contDiffOn hA
  have hF : ∀ i j, ContinuousOn (fun y => fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y i j) (planeComplexCoord ⁻¹' ball z₀ 5) := by
    intro i j
    simp only [fieldStrength, PiLp.toLp_apply]
    refine (((continuousOn_directionalDeriv z₀ _ hU _ (hAj j) i).sub (continuousOn_directionalDeriv z₀ _ hU _ (hAj i) j)).add ?_).sub ?_
    · exact ((InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (hAj i).continuousOn)).clm_apply (hAj j).continuousOn
    · exact continuousOn_finset_sum _ fun k _ => (continuous_structureCoeff z₀ i j k).continuousOn.smul (hAj k).continuousOn
  have hC : ∀ i, ContinuousOn (fun y => covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y)
      (planeComplexCoord ⁻¹' ball z₀ 5) := by
    intro i
    simp only [covariantDerivAlong, QuaternionicRepresentation.gaugeConnection]
    exact (continuousOn_directionalDeriv z₀ _ hU _ hΦ i).add
      ((bifundamentalDoubletFirstRep.infinitesimalAction.continuous.comp_continuousOn (hAj i).continuousOn).clm_apply hΦ.continuousOn)
  have : (localConfigurationOnDisc z₀ c).jetNormSq bifundamentalDoubletFirstRep 0 = fun y => ∑ i, ∑ j, ‖fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y i j‖ ^ 2 +
      ∑ i, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y‖ ^ 2 := by
    funext y; exact jetNormSq_zero_eq _ y
  rw [this]
  exact (continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ((hF i j).norm.pow 2)).add
    (continuousOn_finset_sum _ fun i _ => (hC i).norm.pow 2)

end PolynomialPerturbationJets
end MonopoleEquations
