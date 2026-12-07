import MonopoleEquations.ExponentialDecay.JetNormContinuity
import MonopoleEquations.ExponentialDecay.ComplexProductMeasureEquiv
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations ComplexProductMeasureEquiv

theorem unitDiscVolume_nonneg : 0 ≤ unitDiscVolume := ENNReal.toReal_nonneg
theorem unitBallVolume_nonneg : 0 ≤ unitBallVolume := ENNReal.toReal_nonneg

theorem jetNormSq_nonneg (D : LocalConfiguration 2 2 MatterSpace) (y : RealFourSpace) : 0 ≤ D.jetNormSq bifundamentalDoubletFirstRep 0 y := by
  unfold LocalConfiguration.jetNormSq iteratedCovariantDerivNormSq
  positivity

end PolynomialPerturbationJets
open PolynomialPerturbationJets ComplexProductMeasureEquiv PlanarFieldEquations

theorem farDiscJetBounds [Fact PerturbedEpsilonRegularity] [Fact NormalizedMetricIdentities] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] :
    FarDiscJetBounds := by
  intro t₀ t' h0 h1 U₀
  obtain ⟨Kf, hKf1, hKf⟩ := exists_frameBoundedOn_normalized
  set K := max (max U₀ Kf) 1 with hK
  have hKf' : Kf ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hU₀K : U₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨ε, C₀, hε, hPR⟩ := (Fact.out : PerturbedEpsilonRegularity) 2 2 MatterSpace bifundamentalDoubletFirstRep (doubletCouplings t₀ t') QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary K
  obtain ⟨C₁, C₂, hC₁, hC₂, hjet⟩ := exists_jetNormSq_le_defectDensity t₀ t' U₀ h0 h1
  set ρ : ℝ := min 1 (ε / (2 * (C₁ * unitBallVolume + 1))) with hρdef
  have hvol₄ := unitBallVolume_nonneg
  have hvol₂ := unitDiscVolume_nonneg
  have hρ0 : 0 < ρ := lt_min one_pos (div_pos hε (by positivity))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρC : C₁ * ρ ^ 4 * unitBallVolume ≤ ε / 2 := by
    have h4 : ρ ^ 4 ≤ ρ := pow_le_of_le_one hρ0.le hρ1 (by norm_num)
    have h2 : ρ ≤ ε / (2 * (C₁ * unitBallVolume + 1)) := min_le_right _ _
    have h3 : C₁ * unitBallVolume * ρ ≤ C₁ * unitBallVolume * (ε / (2 * (C₁ * unitBallVolume + 1))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : C₁ * unitBallVolume * (ε / (2 * (C₁ * unitBallVolume + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hC₁ hvol₄]
    calc C₁ * ρ ^ 4 * unitBallVolume = C₁ * unitBallVolume * ρ ^ 4 := by ring
      _ ≤ C₁ * unitBallVolume * ρ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ ε / 2 := h3.trans h5
  obtain ⟨T, hT⟩ := hPR ρ 3 hρ0 hρ1
  obtain ⟨b₁, hb₁, hnbd⟩ := exists_pos_smoothBoundedNonlinearity_perturbation K (lt_of_lt_of_le one_pos (le_max_right _ _))
  set b₀ : ℝ := min (min 1 b₁) (ε / (2 * (C₂ * ρ ^ 2 * unitDiscVolume + 1))) with hb₀def
  have hb₀ : 0 < b₀ := lt_min (lt_min one_pos hb₁) (div_pos hε (by positivity))
  refine ⟨T, b₀, hb₀, fun b hb z₀ c e hD => ⟨localConfigurationOnDisc_isSmooth hD, fun x hx => ?_⟩⟩
  have hb1 : b ≤ 1 := hb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbb₁ : b ≤ b₁ := hb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hbε : b ≤ ε / (2 * (C₂ * ρ ^ 2 * unitDiscVolume + 1)) := hb.trans (min_le_right _ _)
  have hxb : ‖planeComplexCoord x - z₀‖ < 4 := by simpa [dist_eq_norm] using hx
  have hsub : ball x ρ ⊆ planeComplexCoord ⁻¹' ball z₀ 5 := by
    intro y hy
    have hy' : ‖y - x‖ < ρ := by simpa [dist_eq_norm] using hy
    have := norm_complexCoord_sub_le x y
    have h3 : ‖planeComplexCoord y - z₀‖ ≤ ‖planeComplexCoord y - planeComplexCoord x‖ + ‖planeComplexCoord x - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm]
    linarith
  have hsub2 : ball (planeComplexCoord x) ρ ⊆ ball z₀ 5 := by
    intro z hz
    have hz' : ‖z - planeComplexCoord x‖ < ρ := by simpa [dist_eq_norm] using hz
    have h3 : ‖z - z₀‖ ≤ ‖z - planeComplexCoord x‖ + ‖planeComplexCoord x - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [mem_ball, dist_eq_norm]
    linarith
  have hok := localConfigurationOnDisc_isSmooth hD
  obtain ⟨hNF, hND⟩ := hnbd b hbb₁ z₀ e hD.contDiffOn_perturbation hD.iteratedFDerivBoundedOn_perturbation
  have hPS : ((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).IsPerturbedSolution bifundamentalDoubletFirstRep (doubletCouplings t₀ t') (curvaturePerturbation e) (matterPerturbation e) (3 + 3) K := {
    isSmooth := ⟨⟨isOpen_ball, hok.frame_isSmoothOn.contDiffOn.mono hsub, fun y hy => hok.frame_isSmoothOn.isInvertible y (hsub hy)⟩,
      hok.potential_contDiffOn.mono hsub, hok.spinor_contDiffOn.mono hsub⟩
    frameBoundedOn := fun y hy => ⟨((hKf z₀ y (hsub hy)).1).trans hKf', fun j hj => ((hKf z₀ y (hsub hy)).2 j hj).trans hKf'⟩
    curvatureNonlinearity_bounded := fun a => ⟨(hNF a).contDiffOn.mono (Set.prod_mono hsub subset_rfl),
      fun j hj y hy v hv => (hNF a).norm_iteratedFDeriv_le j hj y (hsub hy) v hv⟩
    spinorNonlinearity_bounded := ⟨hND.contDiffOn.mono (Set.prod_mono hsub subset_rfl),
      fun j hj y hy v hv => hND.norm_iteratedFDeriv_le j hj y (hsub hy) v hv⟩
    curvatureNonlinearity_equivariant := fun a y hy g hg v => (eval_groupAction_of_isEquivariant _ (hD.isEquivariant _ (hsub hy)) g hg v).1 a
    spinorNonlinearity_equivariant := fun y hy g hg v => (eval_groupAction_of_isEquivariant _ (hD.isEquivariant _ (hsub hy)) g hg v).2
    norm_spinor_le := fun y hy => ((hD.perturbedEquations_eq_zero_and_norm_le _ (hsub hy)).2).trans hU₀K
    curvatureResidual_eq := fun a y hy => by
      have hy' := hsub hy
      have h1 := ((Fact.out : InvariantUnderFiberTranslations) (normalizedHyperbolicProductMetric z₀) (doubletCouplings t₀ t') c c (spinorField c) y).1
      have h2 := (((Fact.out : NormalizedMetricIdentities) z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field (planeComplexCoord y) hy').1 (doubletCouplings t₀ t')
      have h3 := (hD.perturbedEquations_eq_zero_and_norm_le (planeComplexCoord y) hy').1
      simp only [perturbedEquations, sub_eq_zero] at h3
      show (bifundamentalDoubletFirstRep.curvatureResidual (doubletCouplings t₀ t') (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (liftedSpinor c) y) a = curvaturePerturbation e a (y, liftedSpinor c y)
      rw [h1, h2, h3]; rfl
    chiralOperator_eq := fun y hy => by
      have hy' := hsub hy
      have h1 := ((Fact.out : InvariantUnderFiberTranslations) (normalizedHyperbolicProductMetric z₀) (doubletCouplings t₀ t') c c (spinorField c) y).2.1
      have h2 := (((Fact.out : NormalizedMetricIdentities) z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field (planeComplexCoord y) hy').1 (doubletCouplings t₀ t')
      have h3 := (hD.perturbedEquations_eq_zero_and_norm_le (planeComplexCoord y) hy').1
      simp only [perturbedEquations, sub_eq_zero] at h3
      show bifundamentalDoubletFirstRep.chiralOperator (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (liftedSpinor c) y = matterPerturbation e (y, liftedSpinor c y)
      rw [h1, h2, h3]; rfl }
  have hdom := integral_comp_complexCoord_le (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) x ρ hρ0 (hD.integrableOn_defectDensity.mono_set hsub2)
    (fun z _ => defectDensity_nonneg h0 h1 _ _ _)
  have hcst := integral_const_ball_eq x ρ C₁ hρ0
  have hg : IntegrableOn (fun y => C₁ + C₂ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c (planeComplexCoord y)) (ball x ρ) :=
    hcst.1.add (hdom.1.const_mul C₂)
  have hle : ∀ y ∈ ball x ρ, ((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).jetNormSq bifundamentalDoubletFirstRep 0 y ≤
      C₁ + C₂ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c (planeComplexCoord y) := fun y hy => hjet b hb1 z₀ c e hD y (hsub hy)
  have hmeas : AEStronglyMeasurable (((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).jetNormSq bifundamentalDoubletFirstRep 0)
      (volume.restrict (ball x ρ)) :=
    ((continuousOn_jetNormSq t₀ t' U₀ b z₀ c e hD).mono hsub).aestronglyMeasurable measurableSet_ball
  have hint : IntegrableOn (((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).jetNormSq bifundamentalDoubletFirstRep 0) (ball x ρ) :=
    Integrable.mono' hg hmeas (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (jetNormSq_nonneg _ y)]; exact hle y hy)
  have hI : ∫ z in ball (planeComplexCoord x) ρ, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ b :=
    (setIntegral_mono_set hD.integrableOn_defectDensity (ae_restrict_of_forall_mem measurableSet_ball
      fun z _ => defectDensity_nonneg h0 h1 _ _ _) hsub2.eventuallyLE).trans hD.integral_defectDensity_le
  have hEn : ((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).energy bifundamentalDoubletFirstRep (ball x ρ) ≤ ε := by
    have e1 : ((localConfigurationOnDisc z₀ c).restrict (ball x ρ)).energy bifundamentalDoubletFirstRep (ball x ρ) ≤
        ∫ y in ball x ρ, (C₁ + C₂ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c (planeComplexCoord y)) :=
      setIntegral_mono_on hint hg measurableSet_ball hle
    rw [integral_add hcst.1 (hdom.1.const_mul C₂), integral_const_mul, hcst.2] at e1
    have e2 : C₂ * ∫ y in ball x ρ, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c (planeComplexCoord y) ≤ C₂ * (ρ ^ 2 * unitDiscVolume * b) :=
      mul_le_mul_of_nonneg_left (hdom.2.trans (mul_le_mul_of_nonneg_left hI (by positivity))) hC₂
    have e3 : C₂ * (ρ ^ 2 * unitDiscVolume * b) ≤ ε / 2 := by
      have e4 : C₂ * (ρ ^ 2 * unitDiscVolume * b) ≤ (C₂ * ρ ^ 2 * unitDiscVolume) * (ε / (2 * (C₂ * ρ ^ 2 * unitDiscVolume + 1))) := by
        rw [show C₂ * (ρ ^ 2 * unitDiscVolume * b) = (C₂ * ρ ^ 2 * unitDiscVolume) * b by ring]
        exact mul_le_mul_of_nonneg_left hbε (by positivity)
      refine e4.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ C₂ * ρ ^ 2 * unitDiscVolume := by positivity
      nlinarith
    linarith
  have hJ := (hT _ (curvaturePerturbation e) (matterPerturbation e) x rfl hPS hint hEn).2 x (mem_ball_self (half_pos hρ0))
  exact ⟨hJ.fieldStrength_jetLe, hJ.spinor_jetLe⟩

instance instFactFarDiscJetBounds
    [Fact PerturbedEpsilonRegularity] [Fact NormalizedMetricIdentities] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] : Fact FarDiscJetBounds :=
  ⟨farDiscJetBounds⟩

end MonopoleEquations
