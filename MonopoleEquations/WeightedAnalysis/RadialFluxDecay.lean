import MonopoleEquations.WeightedAnalysis.RadialFluxDensityIntegrability
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem slowWeight_le_three [Fact ScaleFunctionsProperties] {z : ℂ} (h1 : 1 / 2 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 3 := by
  obtain ⟨-, hchi, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨c0, c1, -, -⟩ := hchi z
  unfold slowWeight
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    refine (Real.sqrt_le_sqrt (show 1 + ‖z‖ ^ 2 ≤ 4 by nlinarith [norm_nonneg z])).trans_eq ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl1 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h2
  have hl2 : -1 ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h1
    have h2' : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  nlinarith

theorem mem_puncturedPlane_of_norm_pos {z : ℂ} (h : 0 < ‖z‖) : z ∈ originComplement := by
  simp only [originComplement, mem_compl_iff, mem_singleton_iff]; exact norm_pos_iff.1 h

theorem isScaledDerivBounded_lengthScale_smul_potential [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) : IsScaledDerivBounded 0 (fun z => lengthScale z • potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) ∧ IsScaledDerivBounded 0 (fun z => lengthScale z • potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) := by
  obtain ⟨-, hchi, -, hgeo2, -, hellW, -, -, -, -, -, -, hre, him⟩ := (Fact.out : ScaleFunctionsProperties)
  have hO : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hO' : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hR : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 2} ∪ {z | 1 < ‖z‖} := ⟨3, fun z hz hr => by
    by_contra h
    simp only [mem_union, mem_setOf_eq, not_or, not_and, not_lt] at h
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have := slowWeight_le_three (h.1 hz0) h.2
    linarith⟩
  have hAt := potential_referenceConfigurationAt_eq_torusVector hD s
  have e1 : ∀ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < 1 / 2 → lengthScale z = ‖z‖ ∧ diskCutoff z = 1 := fun z hz =>
    ⟨((hgeo2 z (mem_puncturedPlane_of_norm_pos hz.1)).2.2 hz.2.le).1, (hchi z).2.2.1 hz.2.le⟩
  constructor
  · refine isScaledDerivBounded_of_eqOn_open_cover ((hellW.contDiffOn).smul (contDiffOn_potentialRe_potentialIm hD s).1) hO hO' hR
      (g := fun z => (z.im / ‖z‖) • torusVector (D.path.exponentsAt s)) (g' := 0) ?_ ?_ ?_ (IsScaledDerivBounded.zero 0)
    · intro z hz
      obtain ⟨h1, h2⟩ := e1 z hz
      simp only
      rw [(hAt z (mem_puncturedPlane_of_norm_pos hz.1)).1, h1, h2, smul_smul]
      congr 1
      have : ‖z‖ ≠ 0 := hz.1.ne'
      field_simp
    · intro z hz
      have hz1 : (1 : ℝ) ≤ ‖z‖ := le_of_lt hz
      simp only [Pi.zero_apply]
      rw [(hAt z (mem_puncturedPlane_of_norm_pos (by linarith))).1, (hchi z).2.2.2 hz1]
      simp
    · exact isScaledDerivBounded_of_eqOn (isScaledDerivBounded_clm_apply ((ContinuousLinearMap.id ℝ ℝ).smulRight (torusVector (D.path.exponentsAt s))) him)
        (fun z _ => by simp)
  · refine isScaledDerivBounded_of_eqOn_open_cover ((hellW.contDiffOn).smul (contDiffOn_potentialRe_potentialIm hD s).2) hO hO' hR
      (g := fun z => (z.re / ‖z‖) • (-torusVector (D.path.exponentsAt s))) (g' := 0) ?_ ?_ ?_ (IsScaledDerivBounded.zero 0)
    · intro z hz
      obtain ⟨h1, h2⟩ := e1 z hz
      simp only
      rw [(hAt z (mem_puncturedPlane_of_norm_pos hz.1)).2, h1, h2, smul_smul, smul_neg, ← neg_smul]
      congr 1
      have : ‖z‖ ≠ 0 := hz.1.ne'
      field_simp
      try ring
    · intro z hz
      have hz1 : (1 : ℝ) ≤ ‖z‖ := le_of_lt hz
      simp only [Pi.zero_apply]
      rw [(hAt z (mem_puncturedPlane_of_norm_pos (by linarith))).2, (hchi z).2.2.2 hz1]
      simp
    · exact isScaledDerivBounded_of_eqOn (isScaledDerivBounded_clm_apply ((ContinuousLinearMap.id ℝ ℝ).smulRight (-torusVector (D.path.exponentsAt s))) hre)
        (fun z _ => by simp)

theorem isRapidlyDecaying_mul_couplingWeightedInner_covDeriv [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] {t : GaugeFactor 2 2 → ℝ} {f : ℂ → GaugeAlgebra} (hf : IsRapidlyDecaying f) {u : ℂ → ℝ}
    (hu : IsWeight u) {k : ℂ → ℝ} (hk : IsScaledDerivBounded 0 k) {A : ℂ → GaugeAlgebra} (hA : IsScaledDerivBounded 0 (fun z => lengthScale z • A z)) (e : Fin 2)
    {T : ℂ → ℝ} (hT : EqOn T (fun z => k z * couplingWeightedInner t (lengthScale z • fderiv ℝ f z (coordDirection e) +
      (lengthScale z * fderiv ℝ u z (coordDirection e) / u z) • f z + InfinitesimalGaugeAlgebra.bracket (lengthScale z • A z) (f z)) (f z)) originComplement) : IsRapidlyDecaying T := by
  obtain ⟨-, -, -, -, -, hdlog, -⟩ := (Fact.out : WeightClassProperties)
  intro p
  have h1 : IsScaledDerivBounded (p / 2) (fun z => lengthScale z • fderiv ℝ f z (coordDirection e)) :=
    isScaledDerivBounded_of_eqOn (isScaledDerivBounded_clm_apply (ContinuousLinearMap.apply ℝ GaugeAlgebra (coordDirection e)) (isScaledDerivBounded_lengthScale_smul_fderiv (hf (p / 2)))) (fun z _ => by simp)
  have h2 : IsScaledDerivBounded (p / 2) (fun z => (lengthScale z * fderiv ℝ u z (coordDirection e) / u z) • f z) := by
    have := isScaledDerivBounded_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra) (hdlog u hu e) (hf (p / 2))
    rw [zero_add] at this
    exact isScaledDerivBounded_of_eqOn this (fun z _ => by simp)
  have h3 : IsScaledDerivBounded (p / 2) (fun z => InfinitesimalGaugeAlgebra.bracket (lengthScale z • A z) (f z)) := by
    have := isScaledDerivBounded_bilinear_apply InfinitesimalGaugeAlgebra.bracket hA (hf (p / 2)); rwa [zero_add] at this
  have hY := (h1.add h2).add h3
  have hip := isScaledDerivBounded_bilinear_apply (invCouplingInnerBilinear t) hY (hf (p / 2))
  have hkip := isScaledDerivBounded_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ) hk hip
  rw [show (0 : ℝ) + (p / 2 + p / 2) = p by ring] at hkip
  refine isScaledDerivBounded_of_eqOn hkip (fun z hz => ?_)
  rw [hT hz]
  simp only [ContinuousLinearMap.mul_apply', invCouplingInnerBilinear_apply, Pi.add_apply]

theorem mul_couplingWeightedInner_neg_smul_eq (t : GaugeFactor 2 2 → ℝ) (W p l u u' : ℝ) (hu : u ≠ 0) (f f' A : GaugeAlgebra) :
    l * (W * couplingWeightedInner t (-(u • f' + u' • f + InfinitesimalGaugeAlgebra.bracket A (u • f))) (p • (u • f))) =
    -(W * p * (u * u)) * couplingWeightedInner t (l • f' + (l * u' / u) • f + InfinitesimalGaugeAlgebra.bracket (l • A) f) f := by
  simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, couplingWeightedInner_neg_left, couplingWeightedInner_add_left,
    couplingWeightedInner_smul_left, couplingWeightedInner_smul_right]
  field_simp

end RadialFluxEstimates
end MonopoleEquations
