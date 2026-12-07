import MonopoleEquations.ExponentialDecay.TemporalGaugeComponents
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

lemma exp_mem_puncturedPlane_inter_ball {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∈ leftHalfPlane (Real.log R)) : Complex.exp w ∈ puncturedPlane ∩ ball 0 R := by
  refine ⟨Complex.exp_ne_zero w, ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp]
  have : w.re < Real.log R := hw
  calc Real.exp w.re < Real.exp (Real.log R) := Real.exp_lt_exp.2 this
    _ = R := Real.exp_log hR

lemma isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const

lemma isOpen_puncturedPlane_inter_ball (R : ℝ) : IsOpen (puncturedPlane ∩ ball (0 : ℂ) R) := isOpen_compl_singleton.inter isOpen_ball

lemma contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := funext quaternionExpJ_eq
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma components_exp_eq_toCylinderFrame (hCF : CylinderFrameFormulas) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace)
    (R : ℝ) (hAt : ∀ w ∈ leftHalfPlane (Real.log R), potentialRe (cylinderMetric τ) (toCylinderFrame c) w = 0) (w : ℂ) (hw : w ∈ leftHalfPlane (Real.log R)) :
    potentialRe (warpedMetric τ) c (Complex.exp w) = -(Real.exp (-w.re) * Real.sin w.im) • (shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y) ∧
    potentialIm (warpedMetric τ) c (Complex.exp w) = (Real.exp (-w.re) * Real.cos w.im) • (shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y) ∧
    firstFiberPotential c (Complex.exp w) = firstFiberPotential (toCylinderFrame c) w ∧ secondFiberPotential c (Complex.exp w) = secondFiberPotential (toCylinderFrame c) w ∧
    spinorField c (Complex.exp w) = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hCF τ hτ c w
  rw [hAt w hw, complex_exp_re, complex_exp_im] at h1
  rw [complex_exp_re, complex_exp_im] at h2
  have hAC : shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y = potentialIm (cylinderMetric τ) (toCylinderFrame c) w := by simp [shiftedPotentialIm]
  obtain ⟨ha, hb⟩ := eq_of_temporal_gauge _ _ _ w.re w.im h1.symm (hAC.trans h2)
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · have := congrArg Prod.fst h3; simpa [fiberPotentials] using this.symm
  · have := congrArg Prod.snd h3; simpa [fiberPotentials] using this.symm
  · rw [h4, show -w.im / 2 = -(w.im / 2) by ring, quaternionMul_quaternionExpJ_inv_cancel hV]

lemma contDiffOn_warpedMetric_components (hMZ : InterpolatedMetricFamilyProperties) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (c : ℂ → FieldSpace) (U : Set ℂ) (hU : U ⊆ puncturedPlane)
    (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialRe (warpedMetric τ) c) U ∧ ContDiffOn ℝ ∞ (potentialIm (warpedMetric τ) c) U ∧
    ContDiffOn ℝ ∞ (firstFiberPotential c) U ∧ ContDiffOn ℝ ∞ (secondFiberPotential c) U ∧ ContDiffOn ℝ ∞ (spinorField c) U ∧
    ContDiffOn ℝ ∞ (fun z => Real.exp (-(warpedMetric τ).logConformalFactor z)) U := by
  have hσ : ContDiffOn ℝ ∞ (warpedMetric τ).logConformalFactor U := ((hMZ.2.2.2.2.2.1 τ hτ).1.contDiffOn_logConformalFactor).mono hU
  have hE : ContDiffOn ℝ ∞ (fun z => Real.exp ((warpedMetric τ).logConformalFactor z)) U := Real.contDiff_exp.comp_contDiffOn hσ
  refine ⟨hE.smul ((connectionComponent 0).contDiff.comp_contDiffOn hc), hE.smul ((connectionComponent 2).contDiff.comp_contDiffOn hc),
    (connectionComponent 1).contDiff.comp_contDiffOn hc, (connectionComponent 3).contDiff.comp_contDiffOn hc,
    matterComponent.contDiff.comp_contDiffOn hc, Real.contDiff_exp.comp_contDiffOn hσ.neg⟩

lemma contDiffOn_toCylinderFrame_components (hCF : CylinderFrameFormulas) (hMZ : InterpolatedMetricFamilyProperties) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace)
    (R : ℝ) (hR : 0 < R) (hc : ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R)) :
    ContDiffOn ℝ ∞ (shiftedPotentialIm τ y (toCylinderFrame c)) (leftHalfPlane (Real.log R)) ∧ ContDiffOn ℝ ∞ (firstFiberPotential (toCylinderFrame c)) (leftHalfPlane (Real.log R)) ∧
    ContDiffOn ℝ ∞ (secondFiberPotential (toCylinderFrame c)) (leftHalfPlane (Real.log R)) ∧ ContDiffOn ℝ ∞ (spinorField (toCylinderFrame c)) (leftHalfPlane (Real.log R)) := by
  obtain ⟨hAt, hAh, h1, h3, hph, -⟩ := contDiffOn_warpedMetric_components hMZ τ hτ c _ inter_subset_left hc
  have hm : ∀ w ∈ leftHalfPlane (Real.log R), Complex.exp w ∈ puncturedPlane ∩ ball 0 R := fun w hw => exp_mem_puncturedPlane_inter_ball hR hw
  have cAt := hAt.comp contDiff_complex_exp.contDiffOn hm
  have cAh := hAh.comp contDiff_complex_exp.contDiffOn hm
  have cre : ContDiff ℝ ∞ (fun w : ℂ => (Complex.exp w).re) := Complex.reCLM.contDiff.comp contDiff_complex_exp
  have cim : ContDiff ℝ ∞ (fun w : ℂ => (Complex.exp w).im) := Complex.imCLM.contDiff.comp contDiff_complex_exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun w => ((Complex.exp w).re • potentialIm (warpedMetric τ) c (Complex.exp w) -
        (Complex.exp w).im • potentialRe (warpedMetric τ) c (Complex.exp w)) + torusVector y) (leftHalfPlane (Real.log R)) :=
      ((cre.contDiffOn.smul cAh).sub (cim.contDiffOn.smul cAt)).add contDiffOn_const
    refine hs.congr fun w _ => ?_
    obtain ⟨-, h2, -⟩ := hCF τ hτ c w
    simp only [shiftedPotentialIm, h2]
  · refine (h1.comp contDiff_complex_exp.contDiffOn hm).congr fun w _ => ?_
    obtain ⟨-, -, h3, -⟩ := hCF τ hτ c w
    have := congrArg Prod.fst h3; simpa [fiberPotentials] using this
  · refine (h3.comp contDiff_complex_exp.contDiffOn hm).congr fun w _ => ?_
    obtain ⟨-, -, h3, -⟩ := hCF τ hτ c w
    have := congrArg Prod.snd h3; simpa [fiberPotentials] using this
  · have cq : ContDiff ℝ ∞ (fun w : ℂ => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2))) :=
      bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp (contDiff_quaternionExpJ.comp ((Complex.imCLM.contDiff.neg).div_const 2))
    refine (cq.contDiffOn.clm_apply (hph.comp contDiff_complex_exp.contDiffOn hm)).congr fun w _ => ?_
    obtain ⟨-, -, -, h4, -⟩ := hCF τ hτ c w
    rw [h4]; rfl

end LogStripDerivativeBounds
end MonopoleEquations
