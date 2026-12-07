import MonopoleEquations.RoundFourSphere.SimilarityPullbackQuaternionMaps
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityPullback
variable {r s : ℕ}

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext m; simp [Pi.single_apply]

theorem cotangentTensorMap_id_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O O' : RealFourSpace →L[ℝ] RealFourSpace)
    (a : CotangentTensor W) : pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) (pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a) =
      pullbackTensorMap (O ∘L O') (ContinuousLinearMap.id ℝ W) a := by
  ext i
  simp only [pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    piLpProj_apply, ContinuousLinearMap.coe_id', id_eq]
  have key : ∀ l, O (O' (EuclideanSpace.single i 1)) l =
      ∑ j, O' (EuclideanSpace.single i 1) j * O (EuclideanSpace.single j 1) l := by
    intro l
    conv_lhs => rw [eq_sum_smul_single (O' (EuclideanSpace.single i 1))]
    simp [map_sum, map_smul]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem gaugeTransform_congr_potential {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A B : GaugePotential r s} {x : RealFourSpace} (h : A x = B x) :
    gaugeTransform e g A x = gaugeTransform e g B x := by simp only [gaugeTransform, h]

theorem gaugeTransform_congr_of_eventuallyEq {e : Frame} {g h : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (hg : g =ᶠ[𝓝 x] h) :
    gaugeTransform e g A x = gaugeTransform e h A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds]

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem contDiffOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y => star (g y)) U :=
  ((starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hg

def pulledClutchingMap (v : TwoChartConnection r s) (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) : GaugeAmbientAlgebra r s := v.clutchingMap (quaternionAffineMap c q (radialPushoff c q y))
def regaugedPulledPotential (v : TwoChartConnection r s) (c : RealFourSpace) (q : ℍ) : GaugePotential r s :=
  gaugeTransform Frame.flat (fun y => star (pulledClutchingMap v c q y)) (pullbackSimilarity v.potential c q)
def invertedRegaugedPotential (v : TwoChartConnection r s) (c : RealFourSpace) (q : ℍ) : GaugePotential r s := pullbackPotential (regaugedPulledPotential v c q) quaternionNegInv (fderiv ℝ quaternionNegInv)
def pulledPotentialAtInfinity (v : TwoChartConnection r s) (c : RealFourSpace) (q : ℍ) : GaugePotential r s := pullbackPotential v.potentialAtInfinity (inversionConjAffineMap c q) (fderiv ℝ (inversionConjAffineMap c q))
def gluedPotentialAtInfinity (v : TwoChartConnection r s) (c : RealFourSpace) (q : ℍ) : GaugePotential r s := fun w =>
  if ‖w‖ < reciprocalRadius c q then pulledPotentialAtInfinity v c q w else invertedRegaugedPotential v c q w
def invertedPotentialAtInfinity (v : TwoChartConnection r s) : GaugePotential r s := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)

section
variable {v : TwoChartConnection r s} {c : RealFourSpace} {q : ℍ}

theorem isClutchingMap_pulledClutchingMap [Fact ConstantCurvatureModels] (hv : v.IsSmoothAntiSelfDual) (hq : q ≠ 0) : IsClutchingMap (pulledClutchingMap v c q) :=
  ⟨hv.isClutchingMap.1.comp ((contDiff_quaternionAffineMap c q).comp_contDiffOn (contDiffOn_radialPushoff c q))
    (fun _ hy => quaternionAffineMap_radialPushoff_ne_zero hq hy), fun _ hy => hv.isClutchingMap.2 _ (quaternionAffineMap_radialPushoff_ne_zero hq hy)⟩

theorem pulledClutchingMap_eventuallyEq_comp_of_lt_norm {y : RealFourSpace} (hy : nonvanishingRadius c q + 2 < ‖y‖) : pulledClutchingMap v c q =ᶠ[𝓝 y] (v.clutchingMap ∘ quaternionAffineMap c q) := by
  have ho : IsOpen {z : RealFourSpace | nonvanishingRadius c q + 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds hy] with z hz
  simp only [pulledClutchingMap, Function.comp, radialPushoff_eq_self_of_lt_norm hz]

theorem contDiffOn_invertedPotentialAtInfinity [Fact NegInvPullbackIsConformal] (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (invertedPotentialAtInfinity v) {0}ᶜ := by
  have h := ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.1
  rwa [Set.preimage_univ, ← Set.compl_eq_univ_sdiff] at h

theorem contDiff_pullbackSimilarity_potential [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) : ContDiff ℝ ∞ (pullbackSimilarity v.potential c q) := by
  have h := ((Fact.out : SimilarityPullbackLaws) r s v.potential c q).2.2.2.1 univ isOpen_univ hv.contDiff_potential.contDiffOn
  rw [Set.preimage_univ, contDiffOn_univ] at h
  exact h.1

theorem regaugedPulledPotential_eq_pullbackSimilarity_of_lt_norm [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual)
    (hq : q ≠ 0) {y : RealFourSpace} (hy : nonvanishingRadius c q + 2 < ‖y‖) :
    regaugedPulledPotential v c q y = pullbackSimilarity (invertedPotentialAtInfinity v) c q y := by
  have h0 := nonvanishingRadius_nonneg c q
  have hm : quaternionAffineMap c q y ≠ 0 := quaternionAffineMap_ne_zero_of_nonvanishingRadius_lt hq (by linarith)
  have hB := contDiffOn_invertedPotentialAtInfinity hv
  have hPQ := ((Fact.out : SimilarityPullbackLaws) r s (invertedPotentialAtInfinity v) c q).2.2.2.1 {0}ᶜ isOpen_compl_singleton hB
  have hU : IsOpen (quaternionAffineMap c q ⁻¹' {0}ᶜ) :=
    (contDiff_quaternionAffineMap c q).continuous.isOpen_preimage _ isOpen_compl_singleton
  have hunit : IsSmoothUnitaryOn (v.clutchingMap ∘ quaternionAffineMap c q) (quaternionAffineMap c q ⁻¹' {0}ᶜ) :=
    ⟨hv.isClutchingMap.1.comp (contDiff_quaternionAffineMap c q).contDiffOn (fun _ hz => hz), fun _ hz => hv.isClutchingMap.2 _ hz⟩
  have hGC := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat _ (pullbackSimilarity (invertedPotentialAtInfinity v) c q) (v.clutchingMap ∘ quaternionAffineMap c q)
    (flat_isSmoothOn hU) hPQ.1 hunit).2.2.2.2.1 (show quaternionAffineMap c q y ∈ ({0}ᶜ : Set RealFourSpace) from hm)
  have h1 : pullbackSimilarity v.potential c q y = gaugeTransform Frame.flat (v.clutchingMap ∘ quaternionAffineMap c q) (pullbackSimilarity (invertedPotentialAtInfinity v) c q) y := by
    have : pullbackSimilarity v.potential c q y = pullbackSimilarity (gaugeTransform Frame.flat v.clutchingMap (invertedPotentialAtInfinity v)) c q y := by
      simp only [pullbackSimilarity, pullbackPotential]; rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ hm]; rfl
    rw [this]; exact hPQ.2.2 v.clutchingMap hv.isClutchingMap.1 y hm
  unfold regaugedPulledPotential
  rw [gaugeTransform_congr_potential h1, gaugeTransform_congr_of_eventuallyEq (h := fun z => star (v.clutchingMap (quaternionAffineMap c q z)))
    (by filter_upwards [pulledClutchingMap_eventuallyEq_comp_of_lt_norm (v := v) hy] with z hz; simp only [hz, Function.comp])]
  exact hGC

theorem pulledPotentialAtInfinity_eq_invertedRegaugedPotential [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual)
    (hq : q ≠ 0) {w : RealFourSpace} (hw : w ≠ 0) (hwd : ‖w‖ < reciprocalRadius c q) : pulledPotentialAtInfinity v c q w = invertedRegaugedPotential v c q w := by
  simp only [pulledPotentialAtInfinity, invertedRegaugedPotential, pullbackPotential]
  rw [regaugedPulledPotential_eq_pullbackSimilarity_of_lt_norm hv hq (nonvanishingRadius_add_two_lt_norm_quaternionNegInv hw hwd), inversionConjAffineMap_eq c q hw, fderiv_inversionConjAffineMap hq hw hwd]
  simp only [pullbackSimilarity, pullbackPotential, invertedPotentialAtInfinity]
  rw [cotangentTensorMap_id_comp, cotangentTensorMap_id_comp]

theorem gluedPotentialAtInfinity_eq_invertedRegaugedPotential [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual)
    (hq : q ≠ 0) {w : RealFourSpace} (hw : w ≠ 0) : gluedPotentialAtInfinity v c q w = invertedRegaugedPotential v c q w := by
  unfold gluedPotentialAtInfinity; split_ifs with h
  · exact pulledPotentialAtInfinity_eq_invertedRegaugedPotential hv hq hw h
  · rfl

end
end SimilarityPullback
end MonopoleEquations
