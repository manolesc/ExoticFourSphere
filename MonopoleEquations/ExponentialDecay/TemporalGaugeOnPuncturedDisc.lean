import MonopoleEquations.ExponentialDecay.CylinderFrameGaugeTransform
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations CylinderExpBoundedPotentials

theorem temporalGaugeOnPuncturedDisc_of_existsTemporalGauge [htg : Fact ExistsTemporalGauge] [hcy : Fact CylinderChartProperties] [hcf : Fact CylinderFrameFormulas]
    [hcc : Fact ConformalCoordChangeCovariance] [hgf : Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [hact : Fact FrameChangeActionProperties] [hmz : Fact InterpolatedMetricFamilyProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : TemporalGaugeOnPuncturedDisc := by
  intro t₀ t' _ _ τ hτ y c s₁ hs₁ hc hsol
  have hs0 : 0 < s₁ := by linarith
  have hA : IsOpenSupersetOfLeftHalfPlane (leftHalfPlane s₁) 0 := isOpenSupersetOfLeftHalfPlane_leftHalfPlane hs0
  have hUo : IsOpen (leftHalfPlane s₁) := hA.1
  obtain ⟨-, -, -, -, -, -, hzK, -, hnu, -⟩ := hact.out
  have hSo := isOpen_puncturedPlane_inter_ball s₁
  have hmap : MapsTo Complex.exp (leftHalfPlane s₁) (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) := fun w hw =>
    mem_puncturedPlane_inter_ball_iff.2 ⟨Complex.exp_ne_zero w, by rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hw⟩
  have hchS : ConformalCoordChange (leftHalfPlane s₁) (cylinderMetric τ) (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) (warpedMetric τ) Complex.exp (fun w => w.im) :=
    conformalCoordChange_mono (hcy.out.1 τ hτ).1 hUo (subset_univ _) hSo inter_subset_left hmap
  have hcO := contDiffOn_of_weightedConfiguration hτ hc
  have hcS : ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) := hcO.mono inter_subset_left
  have hcoord := hcc.out _ _ _ _ _ _ hchS 1 (one_mem _) c hcS
  have htoC : ContDiffOn ℝ ∞ (toCylinderFrame c) (leftHalfPlane s₁) := hcoord.1
  obtain ⟨ha1, Ca, hCa⟩ := smoothAndExpBounded_potentialRe_of_weightedConfiguration hτ hc hA
  obtain ⟨gh, hgh, htemp, ⟨C', hC'⟩, hper⟩ :=
    htg.out 0 s₁ (1 / 10) (potentialRe (cylinderMetric τ) (toCylinderFrame c)) Ca hs0 (by norm_num) ha1 hCa
  have hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)) := fun z hz => by
    rw [apply_eq_sub_apply_add c (referenceConfiguration τ y) z, apply_eq_sub_apply_add c (referenceConfiguration τ y) (-z), map_add, hc.eq_act_apply_neg z hz, (referenceConfiguration_symmetry_and_components hτ y hz).1]
  have hpa : ∀ w : ℂ, w.re < s₁ →
      potentialRe (cylinderMetric τ) (toCylinderFrame c) w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (potentialRe (cylinderMetric τ) (toCylinderFrame c) (w + (Real.pi : ℂ) * Complex.I)) := by
    intro w _
    have h5 := (hcf.out τ hτ c w).2.2.2.2.1 (hceq _ (Complex.exp_ne_zero w))
    have h6 := ((hcf.out τ hτ c w).2.2.2.2.2.1 (toCylinderFrame c (w + Real.pi * Complex.I))).1 0
    have hσ : (cylinderMetric τ).logConformalFactor (w + Real.pi * Complex.I) = (cylinderMetric τ).logConformalFactor w := by
      simp [cylinderMetric, warpedMetric, radialCutoff, Complex.exp_add, Complex.exp_pi_mul_I]
    simp only [potentialRe]
    rw [h5, h6, hσ, map_smul]
  have hp := hper imaginaryUnitGauge hnu Real.pi hpa
  have hgsm : ContDiffOn ℝ ∞ (gaugeOnPuncturedDisc s₁ gh) (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) := contDiffOn_gaugeOnPuncturedDisc hnu hp hgh.contDiffOn
  have hgG : IsSmoothUnitaryGauge (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) (gaugeOnPuncturedDisc s₁ gh) := ⟨hgsm, fun z _ => gaugeOnPuncturedDisc_mem_unitary hgh.mem_unitary z⟩
  have hKEY : ∀ w ∈ leftHalfPlane s₁, toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c) w = planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c) w := by
    intro w hw
    have e := (hcoord.2 w hw).2.2.2.1 (gaugeOnPuncturedDisc s₁ gh) hgG
    rw [show toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c) w = _ from e.symm]
    apply gaugeAction_congr _ rfl
    filter_upwards [hUo.mem_nhds hw] with x hx
    simp only [one_mul, star_one, mul_one]
    exact gaugeOnPuncturedDisc_exp hnu hp x hx
  have hGF := hgf.out (cylinderMetric τ) (leftHalfPlane s₁) hchS.isSmoothPositiveOn_source gh hgh (toCylinderFrame c) htoC
  have h4 : ∀ w ∈ leftHalfPlane s₁, potentialRe (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = 0 := by
    intro w hw
    have e1 : potentialRe (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = potentialRe (cylinderMetric τ) (planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c)) w := by
      simp only [potentialRe]; rw [hKEY w hw]
    rw [e1, (hGF.2.2.2 w hw).1]
    exact htemp w hw
  have hsmZ : (warpedMetric τ).IsSmoothPositiveOn (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) := isSmoothPositiveOn_mono (warpedMetric_isSmoothPositiveOn hτ) hSo inter_subset_left
  have hGZ := hgf.out (warpedMetric τ) _ hsmZ (gaugeOnPuncturedDisc s₁ gh) hgG c hcS
  have hCC2 := hcc.out _ _ _ _ _ _ hchS 1 (one_mem _) _ hGZ.1
  have hHalf : leftHalfPlane (1 / 2) ⊆ leftHalfPlane s₁ := fun w (hw : w.re < 1 / 2) => show w.re < s₁ by linarith
  have hc'' : ∀ z ∈ puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁),
      planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c z = fieldSymmetryAction negationLift (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c (-z)) := by
    have hchN : ConformalCoordChange (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) (warpedMetric τ) (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) (warpedMetric τ)
        (fun z => -z) (fun _ => -Real.pi) :=
      conformalCoordChange_mono ((hmz.out.2.2.2.2.2.1 τ hτ).2.2.2.1) hSo inter_subset_left hSo inter_subset_left
        (fun z hz => by
          have := mem_puncturedPlane_inter_ball_iff.1 hz
          exact mem_puncturedPlane_inter_ball_iff.2 ⟨neg_ne_zero.2 this.1, by rw [norm_neg]; exact this.2⟩)
    have hN := hcc.out _ _ _ _ _ _ hchN imaginaryUnitGauge hnu c hcS
    intro z hz
    have e := (hN.2 z hz).2.2.2.1 (gaugeOnPuncturedDisc s₁ gh) hgG
    have hfun : (fun y => imaginaryUnitGauge * gaugeOnPuncturedDisc s₁ gh (-y) * star imaginaryUnitGauge) = gaugeOnPuncturedDisc s₁ gh := funext fun y => by
      rw [← gaugeOnPuncturedDisc_mul_imaginaryUnitGauge hnu hp y, mul_assoc, Unitary.mul_star_self_of_mem hnu, mul_one]
    rw [hfun] at e
    have e2 : planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c z =
        planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) (fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ => -Real.pi) z) imaginaryUnitGauge) c) z :=
      gaugeAction_congr EventuallyEq.rfl (by simp only [fieldPullback]; rw [← hzK]; exact hceq z hz.1)
    rw [e2, e]
    simp only [fieldPullback]
    rw [hzK]
  have hG1 : SmoothAndExpBounded (leftHalfPlane s₁) (1 / 10) 0 (fun w => gh w - 1) := ⟨hgh.contDiffOn.sub contDiffOn_const, C', hC'⟩
  obtain ⟨hP1, hpotSnd, hP3⟩ := smoothAndExpBounded_gaugeTransform_components hτ hc hA hG1
  have b1 : SmoothAndExpBounded (leftHalfPlane s₁) (1 / 10) 0 (shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c))) := hP1.congr_of_eqOn hA fun w hw => by
    show potentialIm (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w + torusVector y = _
    rw [show potentialIm (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = potentialIm (cylinderMetric τ) (planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c)) w by
      simp only [potentialIm]; rw [hKEY w hw], (hGF.2.2.2 w hw).2.1]
  have b2 : SmoothAndExpBounded (leftHalfPlane s₁) (-(1 / 10)) 0 (fiberPotentials (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c))) := hpotSnd.congr_of_eqOn hA fun w hw => by
    show (firstFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w, secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w) = _
    rw [show firstFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = firstFiberPotential (planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c)) w by
      simp only [firstFiberPotential]; rw [hKEY w hw], show secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w =
      secondFiberPotential (planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c)) w by simp only [secondFiberPotential]; rw [hKEY w hw],
      (hGF.2.2.2 w hw).2.2.1, (hGF.2.2.2 w hw).2.2.2.1]
  have b3 : SmoothAndExpBounded (leftHalfPlane s₁) (-(coneExponent τ / 2)) 0 (spinorField (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c))) := hP3.congr_of_eqOn hA fun w hw => by
    rw [show spinorField (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = spinorField (planarGaugeAction (cylinderMetric τ) gh (toCylinderFrame c)) w by
      simp only [spinorField]; rw [hKEY w hw], (hGF.2.2.2 w hw).2.2.2.2.1]
  obtain ⟨-, C1, k1⟩ := b1
  obtain ⟨-, C2, k2⟩ := b2
  obtain ⟨-, C3, k3⟩ := b3
  refine ⟨gaugeOnPuncturedDisc s₁ gh, hgG, fun z _ => gaugeOnPuncturedDisc_mul_imaginaryUnitGauge hnu hp z, ?_, h4, ⟨hCC2.1.mono hHalf, ?_, ?_,
    fun w hw => h4 w (hHalf hw), ⟨fun j => max (C1 j) (max (C2 j) (C3 j)),
      CylinderDerivBound.mono_bound k1 fun j => le_max_left _ _,
      CylinderDerivBound.mono_bound k2 fun j => (le_max_left _ _).trans (le_max_right _ _),
      CylinderDerivBound.mono_bound k3 fun j => (le_max_right _ _).trans (le_max_right _ _)⟩⟩⟩
  · refine scaledDerivBound_sub_one_of_expBounded hs₁ hgsm (C := C') (CylinderDerivBound.congr_of_eventuallyEq hC' fun w hw => ?_)
    filter_upwards [hUo.mem_nhds (show w.re < s₁ by linarith)] with x hx
    rw [gaugeOnPuncturedDisc_exp hnu hp x hx]
  · intro w hw
    have e := ((hCC2.2 w (hHalf hw)).2.2.1 t₀ t').1
    have hz := hmap (hHalf hw)
    have e2 := (hGZ.2.2.2 _ hz).2.2.2.2.2.2.2.2.1 (doubletCouplings t₀ t')
    have hn : ‖Complex.exp w‖ < 2 := by
      rw [Complex.norm_exp]
      exact (Real.exp_lt_exp.2 (show w.re < 1 / 2 from hw)).trans exp_half_lt_two
    have e3 := hsol _ (Complex.exp_ne_zero w) hn
    rw [show fieldEquations (doubletCouplings t₀ t') (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) (gaugeOnPuncturedDisc s₁ gh) c)) w = _ from e, e2, e3, map_zero, map_zero]
  · intro w hw
    exact (hcf.out τ hτ _ w).2.2.2.2.1 (hc'' _ (hmap (hHalf hw)))

instance instFactExistsCylinderTipGauge
    [Fact ExistsTemporalGauge] [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact ConformalCoordChangeCovariance] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties]
    [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact TemporalGaugeOnPuncturedDisc := ⟨temporalGaugeOnPuncturedDisc_of_existsTemporalGauge⟩
end MonopoleEquations
