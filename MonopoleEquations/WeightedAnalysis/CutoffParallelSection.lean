import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedCoefficient
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fibreAlgebraAngularTransport_spec [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport w) ∧
    ∀ z ∈ originComplement, D.fibreAlgebraAngularTransport w z = fibreNegationSymmetry (D.fibreAlgebraAngularTransport w (-z)) ∧ fderiv ℝ (D.fibreAlgebraAngularTransport w) z z = 0 ∧
      ∀ s, fderiv ℝ (D.fibreAlgebraAngularTransport w) z (Complex.I * z) = fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))) (D.fibreAlgebraAngularTransport w z) := by
  obtain ⟨-, h2, -⟩ := (Fact.out : TipParallelSectionProperties) D hD
  obtain ⟨-, -, -, -, ht, hz⟩ := h2 w hw
  refine ⟨ht, fun z hz' => ?_⟩
  obtain ⟨a, b, -, d⟩ := hz z hz'
  exact ⟨a, b, d⟩

theorem referenceConfigurationAt_fst_zero_eq_smul_potentialRe (D : CouplingPath) (s : ℝ) (z : ℂ) : (D.referenceConfigurationAt s z).fst 0 = Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z := by
  simp only [potentialRe, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem referenceConfigurationAt_fst_two_eq_smul_potentialIm (D : CouplingPath) (s : ℝ) (z : ℂ) : (D.referenceConfigurationAt s z).fst 2 = Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z := by
  simp only [potentialIm, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem referenceConfigurationAt_of_norm_le_half [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement)
    (h : ‖z‖ ≤ 1 / 2) : (D.referenceConfigurationAt s z).fst 1 = 0 ∧ (D.referenceConfigurationAt s z).fst 3 = 0 ∧ (D.referenceConfigurationAt s z).snd = 0 ∧
      potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = (z.im / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
      potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -(z.re / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) := by
  have hc : PlanarFieldEquations.radialCutoff z = 1 := (cutoff_mem_Icc_and_support z).2.2.1 h
  obtain ⟨-, hA, hH, h1, h3, hp⟩ := referenceConfiguration_symm_and_components _ ((coneExponentAt_spec_of_isAdmissible hD).2.1 s).1 (D.path.exponentsAt s) z hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : firstFiberPotential (D.referenceConfigurationAt s) z = _ := h1; simp only [hc, sub_self, zero_mul, zero_div, zero_smul] at this; exact this
  · have : secondFiberPotential (D.referenceConfigurationAt s) z = _ := h3; simp only [hc, sub_self, zero_mul, zero_div, zero_smul] at this; exact this
  · have : spinorField (D.referenceConfigurationAt s) z = _ := hp; simp only [hc, sub_self, zero_smul] at this; exact this
  · have : potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = _ := hA; rw [this, hc, one_mul]
  · have : potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = _ := hH; rw [this, hc, one_mul]

def cutoffSmulParallel (D : CouplingPath) (w : ModelFibreAlgebra) (x : ℂ) : ModelFibreAlgebra := diskCutoff x • D.fibreAlgebraAngularTransport w x

theorem gaugeCovariantDerivative_cutoffSmulParallel_eq_zero_of_not_mem_annulus [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact TipParallelSectionProperties]
    {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement)
    (h : ‖z‖ < 1 / 2 ∨ 1 < ‖z‖) : D.gaugeCovariantDerivative s 0 (cutoffSmulParallel D w) z = 0 := by
  obtain ⟨hpt, hpz⟩ := fibreAlgebraAngularTransport_spec hD hw
  rcases h with h | h
  · have hGe : cutoffSmulParallel D w =ᶠ[𝓝 z] D.fibreAlgebraAngularTransport w := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx
      simp [cutoffSmulParallel, (cutoff_mem_Icc_and_support x).2.2.1 (le_of_lt hx)]
    have hGz : cutoffSmulParallel D w z = D.fibreAlgebraAngularTransport w z := hGe.eq_of_nhds
    obtain ⟨e1, e2, e3⟩ := hpz z hz
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hr2 : (‖z‖ ^ 2 : ℝ) = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hr2' : (0 : ℝ) < z.re ^ 2 + z.im ^ 2 := by rw [← hr2]; positivity
    have k1 : (1 : ℂ) = (z.re / ‖z‖ ^ 2) • z + (-(z.im / ‖z‖ ^ 2)) • (Complex.I * z) := by
      rw [hr2]; apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;>
        field_simp <;> ring
    have k2 : Complex.I = (z.im / ‖z‖ ^ 2) • z + (z.re / ‖z‖ ^ 2) • (Complex.I * z) := by
      rw [hr2]; apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;>
        field_simp <;> ring
    set K := commutatorRep (torusVector (D.path.exponentsAt s)) (D.fibreAlgebraAngularTransport w z) with hK
    have hdt : fderiv ℝ (cutoffSmulParallel D w) z 1 = -(z.im / ‖z‖ ^ 2) • K := by
      rw [hGe.fderiv_eq, k1, map_add, map_smul, map_smul, e2, e3 s, smul_zero, zero_add]; rfl
    have hdh : fderiv ℝ (cutoffSmulParallel D w) z Complex.I = (z.re / ‖z‖ ^ 2) • K := by
      rw [hGe.fderiv_eq, k2, map_add, map_smul, map_smul, e2, e3 s, smul_zero, zero_add]; rfl
    obtain ⟨z1, z3, zs, hA, hH⟩ := referenceConfigurationAt_of_norm_le_half hD s z hz h.le
    refine fibreTensorSpace_ext (fun j => ?_) ?_
    · fin_cases j
      · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongReal, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, toLp_prod_fst, cotangentTensor_toLp_apply, hdt, fibreCommutator_infinitesimalToFibreAlgebra,
          hGz, referenceConfigurationAt_fst_zero_eq_smul_potentialRe, hA, commutatorRep_smul, ContinuousLinearMap.smul_apply, fibreTensorSpace_zero_fst]
        rw [← hK]; module
      · simp [CouplingPath.gaugeCovariantDerivative, fibreCommutator_infinitesimalToFibreAlgebra, z1, commutatorRep_zero]
      · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongImag, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply, hdh, fibreCommutator_infinitesimalToFibreAlgebra,
          hGz, referenceConfigurationAt_fst_two_eq_smul_potentialIm, hH, commutatorRep_smul, ContinuousLinearMap.smul_apply, fibreTensorSpace_zero_fst]
        rw [← hK]; module
      · simp [CouplingPath.gaugeCovariantDerivative, fibreCommutator_infinitesimalToFibreAlgebra, z3, commutatorRep_zero]
    · simp [CouplingPath.gaugeCovariantDerivative, zs]
  · have hGe : cutoffSmulParallel D w =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
      simp [cutoffSmulParallel, (cutoff_mem_Icc_and_support x).2.2.2 (le_of_lt hx)]
    have hGz : cutoffSmulParallel D w z = 0 := hGe.eq_of_nhds
    have hd : fderiv ℝ (cutoffSmulParallel D w) z = 0 := by rw [hGe.fderiv_eq]; simp
    refine fibreTensorSpace_ext (fun j => ?_) ?_
    · fin_cases j <;> simp [CouplingPath.gaugeCovariantDerivative, derivAlongReal, derivAlongImag, hd, hGz]
    · simp [CouplingPath.gaugeCovariantDerivative, hGz, positivePart_zero]

theorem differentiableAt_cutoffSmulParallel [Fact ScaleFunctionsProperties] [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) :
    DifferentiableAt ℝ (cutoffSmulParallel D w) z := by
  have h1 := (fibreAlgebraAngularTransport_spec hD hw).1.contDiffOn
  have : ContDiffOn ℝ ∞ (cutoffSmulParallel D w) originComplement := contDiff_cutoff.contDiffOn.smul h1
  exact ((this.differentiableOn (by simp)) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem gaugeCovariantDerivative_cutoffSmulParallel_eq_negationSymmetry [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact TipParallelSectionProperties]
    {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) :
    D.gaugeCovariantDerivative s 0 (cutoffSmulParallel D w) z = fibreTensorNegationSymmetry (D.gaugeCovariantDerivative s 0 (cutoffSmulParallel D w) (-z)) := by
  refine gaugeCovariantDerivative_comp_neg hD s _ _ (fun x hx => ?_) z hz (differentiableAt_cutoffSmulParallel hD hw (by simp only [originComplement, Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] at hz ⊢; exact hz))
  simp only [cutoffSmulParallel, map_smul, (lengthScale_slowWeight_bounds x).2.2.2.1, ← ((fibreAlgebraAngularTransport_spec hD hw).2 x hx).1]

theorem isScaledDerivBoundedFamily_covariantDeriv_cutoffSmulParallel [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact SeedReferenceProperties] [Fact FieldComponentProperties]
    [Fact FibreAlgebraOperationsContinuousLinear] [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (p : ℝ) :
    IsScaledDerivBoundedFamily p fun s => D.gaugeCovariantDerivative s 0 (cutoffSmulParallel D w) := by
  set u : ℂ → ModelFibreAlgebra := fun x => (connectionWeight x)⁻¹ • cutoffSmulParallel D w x with hu_def
  have hGu : cutoffSmulParallel D w = fun x => connectionWeight x • u x := by
    funext x; simp [u, smul_smul, (connectionWeight_pos x).ne']
  have hu : ContDiffOn ℝ ∞ u originComplement :=
    (isWeight_connectionWeight.contDiffOn.inv (fun x _ => (connectionWeight_pos x).ne')).smul (contDiff_cutoff.contDiffOn.smul (fibreAlgebraAngularTransport_spec hD hw).1.contDiffOn)
  have hud : ∀ z ∈ originComplement, DifferentiableAt ℝ u z := fun z hz =>
    ((hu.differentiableOn (by simp)) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  have hfu : ContDiffOn ℝ ∞ (fderiv ℝ u) originComplement := hu.fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : ℝ × ℂ → ℂ) (Set.univ ×ˢ originComplement) := contDiff_snd.contDiffOn
  have hmap : Set.MapsTo (Prod.snd : ℝ × ℂ → ℂ) (Set.univ ×ˢ originComplement) originComplement := fun q hq => hq.2
  have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => slowWeight q.2) (Set.univ ×ˢ originComplement) := isWeight_slowWeight.contDiffOn.comp hsnd hmap
  have hℓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => lengthScale q.2) (Set.univ ×ˢ originComplement) := isWeight_lengthScale.contDiffOn.comp hsnd hmap
  have hd1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ u q.2 1) (Set.univ ×ˢ originComplement) :=
    (hfu.comp hsnd hmap).clm_apply contDiffOn_const
  have hdI : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ u q.2 Complex.I) (Set.univ ×ˢ originComplement) :=
    (hfu.comp hsnd hmap).clm_apply contDiffOn_const
  have hu2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => u q.2) (Set.univ ×ˢ originComplement) := hu.comp hsnd hmap
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => covariantDerivCoeff D q.1 q.2) (Set.univ ×ˢ originComplement) := (isScaledDerivBoundedFamily_covariantDerivCoeff hD).contDiffOn
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => slowWeight q.2 • (lengthScale q.2 • (pairedSlotInclusion 0 (fderiv ℝ u q.2 1) +
      pairedSlotInclusion 1 (fderiv ℝ u q.2 Complex.I)) + covariantDerivCoeff D q.1 q.2 (u q.2))) (Set.univ ×ˢ originComplement) :=
    hρ.smul ((hℓ.smul (((pairedSlotInclusion 0).contDiff.comp_contDiffOn hd1).add ((pairedSlotInclusion 1).contDiff.comp_contDiffOn hdI))).add
      (hB.clm_apply hu2))
  refine isScaledDerivBoundedFamily_of_eq_zero_of_lt_slowWeight 3 p (hF.congr fun q hq => ?_) (fun t z hz hr => gaugeCovariantDerivative_cutoffSmulParallel_eq_zero_of_not_mem_annulus hD hw t z hz (norm_lt_half_or_one_lt_norm_of_three_lt_slowWeight hr))
  rw [hGu, gaugeCovariantDerivative_connectionWeight_smul hD q.1 u q.2 hq.2 (hud _ hq.2)]
  simp [firstOrderOperator, Fin.sum_univ_two, coordDirection]

end MonopoleEquations.CovariantDerivCoefficient
