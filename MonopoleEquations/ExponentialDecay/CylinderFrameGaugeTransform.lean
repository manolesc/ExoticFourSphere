import MonopoleEquations.ExponentialDecay.WeightedVariationPotentials
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

theorem toCylinderFrame_eq_sub_add (c c' : ℂ → FieldSpace) (w : ℂ) : toCylinderFrame c w = toCylinderFrame (c - c') w + toCylinderFrame c' w := by
  simp only [toCylinderFrame, fieldPullback]
  rw [← map_add, ← apply_eq_sub_apply_add]

theorem potentialIm_toCylinderFrame_eq_sub_add (m : WarpedMetric) (c c' : ℂ → FieldSpace) (w : ℂ) :
    potentialIm m (toCylinderFrame c) w = potentialIm m (toCylinderFrame (c - c')) w + potentialIm m (toCylinderFrame c') w := by
  simp only [potentialIm]; rw [toCylinderFrame_eq_sub_add c c' w, fst_add_apply, smul_add]

theorem potentialRe_toCylinderFrame_eq_sub_add (m : WarpedMetric) (c c' : ℂ → FieldSpace) (w : ℂ) :
    potentialRe m (toCylinderFrame c) w = potentialRe m (toCylinderFrame (c - c')) w + potentialRe m (toCylinderFrame c') w := by
  simp only [potentialRe]; rw [toCylinderFrame_eq_sub_add c c' w, fst_add_apply, smul_add]

theorem potentialRe_toCylinderFrame_referenceConfiguration [h : Fact CylinderFrameFormulas] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (y : Fin 4 → ℝ) (w : ℂ) : potentialRe (cylinderMetric τ) (toCylinderFrame (referenceConfiguration τ y)) w = 0 := by
  rw [(h.out τ hτ (referenceConfiguration τ y) w).1]
  have hz := referenceConfiguration_symmetry_and_components hτ y (show Complex.exp w ∈ puncturedPlane from Complex.exp_ne_zero w)
  rw [hz.2.2.1, hz.2.2.2.1]
  module

theorem smoothAndExpBounded_potentialRe_of_weightedConfiguration [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hc : WeightedConfiguration τ y c) {U : Set ℂ} (hA : IsOpenSupersetOfLeftHalfPlane U 0) :
    SmoothAndExpBounded U (1 / 10) 0 (potentialRe (cylinderMetric τ) (toCylinderFrame c)) :=
  (smoothAndExpBounded_potentials_of_weightedVariation hτ hc hA).2.congr_of_eqOn hA fun w _ => by rw [potentialRe_toCylinderFrame_eq_sub_add (cylinderMetric τ) c (referenceConfiguration τ y) w, potentialRe_toCylinderFrame_referenceConfiguration hτ y w, add_zero]

theorem adjointAction_sub_self (g : GaugeAmbientAlgebra 2 2) (T : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction g T - T =
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((g - 1) * InfinitesimalGaugeAlgebra.toGaugeAlgebra T * star g) + InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra T * star (g - 1)) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, ← map_add]
  conv_lhs => arg 2; rw [← InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra T]
  rw [← map_sub]
  congr 1
  rw [star_sub, star_one]
  noncomm_ring

theorem smoothAndExpBounded_gaugeTransform_components [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [hv1 : Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hc : WeightedConfiguration τ y c)
    {U : Set ℂ} (hA : IsOpenSupersetOfLeftHalfPlane U 0) {gh : ℂ → GaugeAmbientAlgebra 2 2} (hG1 : SmoothAndExpBounded U (1 / 10) 0 (fun w => gh w - 1)) :
    SmoothAndExpBounded U (1 / 10) 0 (fun w => InfinitesimalGaugeAlgebra.adjointAction (gh w) (potentialIm (cylinderMetric τ) (toCylinderFrame c) w) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag gh w * star (gh w)) + torusVector y) ∧
    SmoothAndExpBounded U (-(1 / 10)) 0 (fun w => (InfinitesimalGaugeAlgebra.adjointAction (gh w) (firstFiberPotential (toCylinderFrame c) w), InfinitesimalGaugeAlgebra.adjointAction (gh w) (secondFiberPotential (toCylinderFrame c) w))) ∧
    SmoothAndExpBounded U (-(coneExponent τ / 2)) 0 (fun w => bifundamentalDoubletFirstRep.groupAction (gh w) (spinorField (toCylinderFrame c) w)) := by
  have hcf := fun w => (Fact.out : CylinderFrameFormulas) τ hτ c w
  have hG0 : SmoothAndExpBounded U 0 0 gh := ((hG1.mono (by norm_num) le_rfl).add hA (SmoothAndExpBounded.const (1 : GaugeAmbientAlgebra 2 2))).congr_of_eqOn hA
    fun w _ => by simp
  have hAd : SmoothAndExpBounded U 0 0 (fun w => InfinitesimalGaugeAlgebra.adjointAction (gh w)) := hG0.contDiff_comp hA _ InfinitesimalGaugeAlgebra.contDiff_adjointAction
  have hact : SmoothAndExpBounded U 0 0 (fun w => bifundamentalDoubletFirstRep.groupAction (gh w)) := hG0.contDiff_comp hA _ hv1.out.contDiff_groupAction
  have hst : SmoothAndExpBounded U 0 0 (fun w => star (gh w)) :=
    (hG0.clm_apply hA GaugeAlgebraBracketFormulas.starCLM).congr_of_eqOn hA fun w _ => rfl
  have hph : SmoothAndExpBounded U (-(coneExponent τ / 2)) 0 (fun w => spinorField (toCylinderFrame c) w) :=
    (SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace)) smoothAndExpBounded_quaternionMul_expJ (smoothAndExpBounded_spinorField_comp_exp hτ hc) (zero_add _)).congr_of_eqOn hA
      fun w _ => by rw [(hcf w).2.2.2.1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hHv := (smoothAndExpBounded_potentials_of_weightedVariation hτ hc hA).1
    have hHr := smoothAndExpBounded_potentialIm_reference_add_torus hτ y hA
    have p1 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) hAd hHv (zero_add _)
    have p2 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) hAd hHr (zero_add _)
    have q1 : SmoothAndExpBounded U (1 / 10) 0 (fun w => (gh w - 1) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) :=
      (hG1.clm_apply hA ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)))).congr_of_eqOn hA
        fun w _ => rfl
    have q2 : SmoothAndExpBounded U (1 / 10) 0 (fun w => (gh w - 1) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * star (gh w)) :=
      (SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) q1 hst (add_zero _)).congr_of_eqOn hA fun w _ => rfl
    have q3 : SmoothAndExpBounded U (1 / 10) 0 (fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * star (gh w - 1)) :=
      ((hG1.clm_apply hA GaugeAlgebraBracketFormulas.starCLM).clm_apply hA (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)))).congr_of_eqOn
        hA fun w _ => rfl
    have p3 : SmoothAndExpBounded U (1 / 10) 0 (fun w => InfinitesimalGaugeAlgebra.adjointAction (gh w) (torusVector y) - torusVector y) :=
      ((q2.clm_apply hA InfinitesimalGaugeAlgebra.ofGaugeAlgebra).add hA (q3.clm_apply hA InfinitesimalGaugeAlgebra.ofGaugeAlgebra)).congr_of_eqOn hA fun w _ => adjointAction_sub_self (gh w) (torusVector y)
    have hd : SmoothAndExpBounded U (1 / 10) 0 (fun w => derivAlongImag gh w) :=
      (hG1.fderiv_apply_const hA Complex.I).congr_of_eqOn hA fun w _ => by simp only [derivAlongImag]; rw [fderiv_sub_const]
    have p4 : SmoothAndExpBounded U (1 / 10) 0 (fun w => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag gh w * star (gh w))) :=
      ((SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hd hst (add_zero _)).clm_apply hA InfinitesimalGaugeAlgebra.ofGaugeAlgebra).congr_of_eqOn hA
        fun w _ => rfl
    refine (((p1.add hA p2).sub hA p3).sub hA p4).congr_of_eqOn hA fun w _ => ?_
    simp only [ContinuousLinearMap.id_apply]
    rw [potentialIm_toCylinderFrame_eq_sub_add (cylinderMetric τ) c (referenceConfiguration τ y) w, map_add, map_add]
    abel
  · have hbb := smoothAndExpBounded_fiberPotentials_comp_exp hτ hc (U := U)
    have h1 : SmoothAndExpBounded U (-(1 / 10)) 0 (fun w => firstFiberPotential (toCylinderFrame c) w) :=
      (hbb.clm_apply hA (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)).congr_of_eqOn hA fun w _ => by
        show firstFiberPotential (toCylinderFrame c) w = (fiberPotentials c (Complex.exp w)).1
        rw [← (hcf w).2.2.1]; rfl
    have h3 : SmoothAndExpBounded U (-(1 / 10)) 0 (fun w => secondFiberPotential (toCylinderFrame c) w) :=
      (hbb.clm_apply hA (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)).congr_of_eqOn hA fun w _ => by
        show secondFiberPotential (toCylinderFrame c) w = (fiberPotentials c (Complex.exp w)).2
        rw [← (hcf w).2.2.1]; rfl
    have p1 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) hAd h1 (zero_add _)
    have p3 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) hAd h3 (zero_add _)
    exact ((p1.clm_apply hA (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)).add hA (p3.clm_apply hA (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra))).congr_of_eqOn
      hA fun w _ => by simp
  · exact (SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace)) hact hph (zero_add _)).congr_of_eqOn hA
      fun w _ => rfl
end CylinderExpBoundedPotentials
end MonopoleEquations
