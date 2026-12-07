import MonopoleEquations.RadialAndCylinderGauges.ReducedFieldScaledDerivBigO
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ReducedFieldEquations

lemma norm_lt_and_differentiableAt_of_mem_puncturedDisc (F : ℂ → FieldSpace) (ρ : ℝ) (hρ8 : ρ ≤ 1 / 8) (hF : ContDiffOn ℝ ∞ F puncturedPlane) (z : ℂ) (hz : z ∈ puncturedDisc (2 * ρ)) :
    ‖z‖ < 1 / 2 ∧ DifferentiableAt ℝ F z := by
  obtain ⟨h1, h0⟩ := norm_lt_and_ne_zero_of_mem_puncturedDisc hz
  refine ⟨by linarith, ?_⟩
  exact (hF.contDiffAt (show puncturedPlane ∈ 𝓝 z from isOpen_compl_singleton.mem_nhds h0)).differentiableAt (by simp)

end ReducedFieldEquations
open ReducedFieldEquations

theorem branchedOriginRemovable [Fact FieldEquationsCoordFormulas] [Fact BranchedCoverMetricProperties] [Fact ScaledDerivBigOCalculus] [Fact RadialGaugeFormulaOnPuncturedDisc] [Fact RadialMomentIntegralBounds] [Fact ScaledBigOSubConstOfDbarBound]
    [Fact RemovableSingularityQuadraticSystem] : BranchedOriginRemovable := by
  intro t F ρ hρ hρ8 hF hAt hAh ha1 ha3 hph hrel
  have heq := fun z (hz : z ∈ puncturedDisc (2 * ρ)) =>
    coord_identities_of_fieldEquations_eq_zero t F z (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).1 (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).2 (hrel z hz).2
  have hcurv : ScaledDerivBigONearOrigin (-1) ρ (curvatureComponent (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F)) := by
    have h1 := scaledDerivBigONearOrigin_bilinear hρ (scaledMomentMapBilinear t 1) hph hph
    have h2 := scaledDerivBigONearOrigin_bilinear hρ InfinitesimalGaugeAlgebra.bracket ha3 ha1
    have h3 := scaledDerivBigONearOrigin_smul hρ (9 / 4 : ℝ) (scaledDerivBigONearOrigin_sub hρ (scaledDerivBigONearOrigin_mono hρ h1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2) + -(1 / 2)))
      (scaledDerivBigONearOrigin_mono hρ h2 (by norm_num : (-1 : ℝ) ≤ -(3 / 20) + -(3 / 20))))
    exact scaledDerivBigONearOrigin_congr hρ h3 (fun z hz => ((heq z hz).1).symm)
  have hrad := (Fact.out : RadialGaugeFormulaOnPuncturedDisc) ρ (3 / 20) (-1) (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F) hρ (by norm_num) (by norm_num) hAt hAh
    hcurv (fun z hz => (hrel z hz).1)
  obtain ⟨hK, -, hKI⟩ := (Fact.out : RadialMomentIntegralBounds) GaugeAlgebra (-1) ρ 1 (curvatureComponent (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F)) hρ (by norm_num) hcurv
  have hAt0 : ScaledDerivBigONearOrigin 0 ρ (potentialRe branchedCoverMetric F) := by
    have h := scaledDerivBigONearOrigin_bilinear hρ (-(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)) (scaledDerivBigONearOrigin_im hρ) hK
    refine scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_mono hρ h (by norm_num)) (fun z hz => ?_)
    rw [(hrad z hz).1, hKI]
    simp
  have hAh0 : ScaledDerivBigONearOrigin 0 ρ (potentialIm branchedCoverMetric F) := by
    have h := scaledDerivBigONearOrigin_bilinear hρ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra) (scaledDerivBigONearOrigin_re hρ) hK
    refine scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_mono hρ h (by norm_num)) (fun z hz => ?_)
    rw [(hrad z hz).2, hKI]
    simp
  have hdbph : ScaledDerivBigONearOrigin (7 / 20 - 1) ρ (dbar (imaginaryUnitAction 1) (spinorField F)) := by
    have t1 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_neg hρ (scaledDerivBigONearOrigin_bilinear hρ infinitesimalRepresentation hAt0 hph)) (by norm_num : (7 / 20 - 1 : ℝ) ≤ 0 + -(1 / 2))
    have t2 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_clm_comp hρ (imaginaryUnitAction 1) (scaledDerivBigONearOrigin_bilinear hρ infinitesimalRepresentation hAh0 hph)) (by norm_num : (7 / 20 - 1 : ℝ) ≤ 0 + -(1 / 2))
    have t3 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_clm_comp hρ (imaginaryUnitAction 0) (scaledDerivBigONearOrigin_bilinear hρ infinitesimalRepresentation ha1 hph)) (by norm_num : (7 / 20 - 1 : ℝ) ≤ -(3 / 20) + -(1 / 2))
    have hterm := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_clm_comp hρ (imaginaryUnitAction 2) (scaledDerivBigONearOrigin_bilinear hρ infinitesimalRepresentation ha3 hph)) (by norm_num : (7 / 20 - 1 : ℝ) ≤ -(3 / 20) + -(1 / 2))
    exact scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_add hρ t1 t2) (scaledDerivBigONearOrigin_smul hρ (3 / 2 : ℝ) (scaledDerivBigONearOrigin_add hρ t3 hterm)))
      (fun z hz => ((heq z hz).2.1).symm)
  obtain ⟨c, hc⟩ := (Fact.out : ScaledBigOSubConstOfDbarBound) MatterSpace (imaginaryUnitAction 1) isOrthogonalComplexStructure_imaginaryUnitAction_one (spinorField F) (1 / 2) (7 / 20) ρ (by norm_num) (by norm_num)
    (by norm_num) hρ hph hdbph
  have hph0 : ScaledDerivBigONearOrigin 0 ρ (spinorField F) :=
    scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_mono hρ hc (by norm_num)) (scaledDerivBigONearOrigin_const hρ c)) (fun z _ => by simp)
  have hf : ScaledDerivBigONearOrigin (-(3 / 20)) ρ (fun z => reducedFieldProj (F z)) := by
    have h12 := scaledDerivBigONearOrigin_clm_comp hρ (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).symm.toContinuousLinearMap (scaledDerivBigONearOrigin_prod_mk hρ ha1 ha3)
    have h3 := scaledDerivBigONearOrigin_clm_comp hρ (WithLp.prodContinuousLinearEquiv 2 ℝ (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace).symm.toContinuousLinearMap
      (scaledDerivBigONearOrigin_prod_mk hρ h12 (scaledDerivBigONearOrigin_mono hρ hph0 (by norm_num)))
    exact scaledDerivBigONearOrigin_congr hρ h3 (fun z _ => rfl)
  have hdbf : ScaledDerivBigONearOrigin (7 / 20 - 1) ρ (dbar reducedComplexStructure (fun z => reducedFieldProj (F z))) := by
    have t1 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_bilinear hρ reducedGaugeAction hAt0 hf) (by norm_num : (7 / 20 - 1 : ℝ) ≤ 0 + -(3 / 20))
    have t2 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_bilinear hρ twistedReducedGaugeAction hAh0 hf) (by norm_num : (7 / 20 - 1 : ℝ) ≤ 0 + -(3 / 20))
    have t3 := scaledDerivBigONearOrigin_mono hρ (scaledDerivBigONearOrigin_bilinear hρ (quadraticReducedTerm t) hf hf) (by norm_num : (7 / 20 - 1 : ℝ) ≤ -(3 / 20) + -(3 / 20))
    exact scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_add hρ t1 t2) t3) (fun z hz =>
      (dbar_reducedFieldProj_of_fieldEquations_eq_zero t F z (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).1 (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).2 (hrel z hz).2).symm)
  obtain ⟨cf, hcf⟩ := (Fact.out : ScaledBigOSubConstOfDbarBound) ReducedFieldSpace reducedComplexStructure isOrthogonalComplexStructure_reducedComplexStructure (fun z => reducedFieldProj (F z)) (3 / 20) (7 / 20) ρ (by norm_num)
    (by norm_num) (by norm_num) hρ hf hdbf
  have hG : ∀ x ∈ puncturedDisc (2 * ρ), curvatureComponent (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F) x = quadraticGaugeTerm t (reducedFieldProj (F x)) (reducedFieldProj (F x)) :=
    fun x hx => (heq x hx).1
  obtain ⟨⟨Fe, hFe, hFeq⟩, ⟨Ae, hAe, hAeq⟩, ⟨Be, hBe, hBeq⟩⟩ := (Fact.out : RemovableSingularityQuadraticSystem) ReducedFieldSpace reducedComplexStructure isOrthogonalComplexStructure_reducedComplexStructure GaugeAlgebra reducedGaugeAction twistedReducedGaugeAction (quadraticGaugeTerm t) (quadraticReducedTerm t)
    (7 / 20) ρ (fun z => reducedFieldProj (F z)) (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F) (by norm_num) (by norm_num) hρ ⟨cf, hcf⟩ (fun z hz =>
      ⟨by rw [(hrad z hz).1, radialIntegral_congr_of_eqOn_puncturedDisc _ _ ρ hG z hz], by rw [(hrad z hz).2, radialIntegral_congr_of_eqOn_puncturedDisc _ _ ρ hG z hz],
        dbar_reducedFieldProj_of_fieldEquations_eq_zero t F z (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).1 (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).2 (hrel z hz).2⟩)
  have hRec : ∀ z, ‖z‖ < 1 / 2 → fieldOfComponents (potentialRe branchedCoverMetric F z, potentialIm branchedCoverMetric F z, reducedFieldProj (F z)) = F z := by
    intro z hz
    simp only [potentialRe, potentialIm, (branchedCoverMetric_eq_of_norm_lt_half z hz).1, exp_log_three_halves]
    exact fieldOfComponents_reducedFieldProj (F z)
  have hFx : ContDiffOn ℝ ∞ (fun z => fieldOfComponents (Ae z, Be z, Fe z)) (ball 0 (2 * ρ)) :=
    fieldOfComponents.contDiff.comp_contDiffOn (hAe.prodMk (hBe.prodMk hFe))
  have hFxF : ∀ z ∈ puncturedDisc (2 * ρ), fieldOfComponents (Ae z, Be z, Fe z) = F z := by
    intro z hz
    rw [hAeq z hz, hBeq z hz, hFeq z hz]
    exact hRec z (norm_lt_and_differentiableAt_of_mem_puncturedDisc F ρ hρ8 hF z hz).1
  refine ⟨fun u => if u = 0 then fieldOfComponents (Ae 0, Be 0, Fe 0) else F u, ?_, fun u hu => by simp [hu]⟩
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hb : ball (0 : ℂ) (2 * ρ) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self (by linarith))
    apply (hFx.contDiffAt hb).congr_of_eventuallyEq
    filter_upwards [hb] with z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [hz0, if_false]
      exact (hFxF z ⟨hz, hz0⟩).symm
  · have ho : puncturedPlane ∈ 𝓝 u := isOpen_compl_singleton.mem_nhds hu
    apply (hF.contDiffAt ho).congr_of_eventuallyEq
    filter_upwards [ho] with z hz
    simp [show z ≠ 0 from hz]

instance instFactBranchedOriginRemovable
    [Fact FieldEquationsCoordFormulas] [Fact BranchedCoverMetricProperties] [Fact ScaledDerivBigOCalculus] [Fact RadialGaugeFormulaOnPuncturedDisc] [Fact RadialMomentIntegralBounds] [Fact ScaledBigOSubConstOfDbarBound] [Fact RemovableSingularityQuadraticSystem] :
    Fact BranchedOriginRemovable := ⟨branchedOriginRemovable⟩

end MonopoleEquations
