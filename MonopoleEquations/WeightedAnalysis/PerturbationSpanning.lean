import MonopoleEquations.WeightedAnalysis.CokernelElement
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open CokernelSpanning

theorem perturbationsSpan [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact SolutionsNearOrbitAtInfinity] [Fact CokernelUniqueContinuation] [Fact EquivariantPolynomialsSpan]
    [Fact BumpPerturbationAdmissible] [Fact PerturbationRepresentable] [Fact RealizationFieldEquationFormulas] [Fact SectionVariationCorrespondence] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact StandardScaleOperatorBounds]
    [Fact InterpolatedMetricFamilyProperties] : PerturbationsSpanCokernel := by
  intro t₀ t'
  by_cases ht : 1 ≤ t₀ ∧ 2 < t'
  swap
  · refine ⟨2, le_rfl, fun D hD _ _ h0 h1 => ?_⟩
    exact absurd ⟨h0 ▸ hD.one_le_firstCoupling, h1 ▸ hD.two_lt_secondCoupling⟩ ht
  obtain ⟨δ, hδ, hspan⟩ := (Fact.out : EquivariantPolynomialsSpan)
  obtain ⟨R₀, hR₀, hnear, -⟩ := (Fact.out : SolutionsNearOrbitAtInfinity) t₀ t' ht.1 ht.2 δ hδ
  refine ⟨R₀, hR₀, fun D hD 𝒮 hM h0 h1 R₁ hR₁ s u y hF hDF hN => ?_⟩
  subst h0 h1
  have hdict := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  have hcsm : ContDiffOn ℝ ∞ (D.configuration s u.1) originComplement := hdict.1
  have hτ : D.path.tauAt s ∈ Icc (0 : ℝ) 1 := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s).1
  have hysm : ContDiffOn ℝ ∞ y.1 originComplement := (y.2.1 0).contDiffOn
  have hχsm : ContDiffOn ℝ ∞ (cokernelElement D s y.1) originComplement := contDiffOn_cokernelElement D hD s y.1 hysm
  have hχeq : ∀ z, cokernelElement D s y.1 z = equationSymmetryAction negationLift (cokernelElement D s y.1 (-z)) := cokernelElement_eq_symmetryAction_neg D hD s y.1 (fun z => y.2.2.2 z)
  have hceq : ∀ z, D.configuration s u.1 z = fieldSymmetryAction negationLift (D.configuration s u.1 (-z)) := configuration_eq_fieldSymmetryAction_neg D hD s u
  have heqn : ∀ z ∈ originComplement, fieldEquations (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.path.tauAt s)) (D.configuration s u.1) z = 0 := fun z hz => by
    have h : (𝒮.equation s u).1 z = D.equationNormalization s z (fieldEquations (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.path.tauAt s)) (D.configuration s u.1) z) :=
      (hdict.2.2.2 z hz).2.2.2.2.1
    rw [hF] at h
    apply ((hdict.2.2.2 z hz).2.1).bijective.1
    rw [← h, map_zero]; rfl
  have hsol : WeightedSolution D.firstCoupling D.secondCoupling (D.path.tauAt s) (D.path.exponentsAt s) 0 (D.configuration s u.1) :=
    ⟨(((Fact.out : SectionVariationCorrespondence) D hD 𝒮 hM).1 s u).2, fun z hz => by simp [perturbedEquations, heqn z hz, boundedPolynomialMap_eval_zero]⟩
  have hnr : ∀ z : ℂ, R₀ ≤ ‖z‖ → NearBasePointOrbit δ (D.configuration s u.1 z).snd := hnear _ _ _ (hD.path_isAdmissible.admissibleAt s) hsol
  have hOm : {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₁ + 1} ⊆ originComplement := fun z hz =>
    mem_puncturedPlane_iff.2 (norm_pos_iff.1 (by linarith [hz.1]))
  have hOo : IsOpen {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₁ + 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzero : ∀ z ∈ {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₁ + 1}, cokernelElement D s y.1 z = 0 := by
    intro z₀ hz₀
    by_contra hne
    obtain ⟨e₀, he₀, hev⟩ := hspan _ (hnr z₀ (by linarith [hz₀.1])) (cokernelElement D s y.1 z₀)
    have hevc := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hΦc : ContinuousOn (fun z => (D.configuration s u.1 z).snd) originComplement :=
      (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp_continuousOn hcsm.continuousOn
    have hψc : ContinuousOn (fun z => ⟪e₀.eval (D.configuration s u.1 z).snd, cokernelElement D s y.1 z⟫ * (D.warpedMetricAt s).volumeDensity z) originComplement :=
      ((hevc.continuous.comp_continuousOn (continuousOn_const.prodMk hΦc)).inner
        hχsm.continuousOn).mul (contDiffOn_volumeDensity D hD s).continuousOn
    have hψ0 : 0 < ⟪e₀.eval (D.configuration s u.1 z₀).snd, cokernelElement D s y.1 z₀⟫ * (D.warpedMetricAt s).volumeDensity z₀ := by
      rw [hev, real_inner_self_eq_norm_sq]
      exact mul_pos (pow_pos (norm_pos_iff.2 hne) 2) (volumeDensity_pos D hD s z₀ (hOm hz₀))
    obtain ⟨φ, hφsm, hφU, hint, hpos⟩ := exists_contDiff_integral_mul_pos _ z₀ _ (hOo.inter isOpen_puncturedPlane) ⟨hz₀, hOm hz₀⟩
      (hψc.mono inter_subset_right) hψ0
    have hpert : AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) fun z => φ z • e₀ + φ (-z) • e₀.conjugate (rotationLift (-Real.pi) 1) :=
      (Fact.out : BumpPerturbationAdmissible) R₁ (R₁ + 1) e₀ φ he₀ hφsm fun z hz => by
        by_contra h
        have := (hφU z h).1
        rcases hz with hz | hz
        · linarith [this.1]
        · linarith [this.2]
    obtain ⟨N, DN, hRep, -⟩ := (Fact.out : PerturbationRepresentable) D hD 𝒮 hM R₁ (R₁ + 1) _ (by linarith) hpert
    have h0 := hN _ N DN hpert hRep
    rw [inner_eq_integral_cokernelElement D hD 𝒮 hM s (N s u) y _ (fun z hz => hRep.perturbation_apply s u z hz)] at h0
    have hpt : ∀ z ∈ originComplement, ⟪(φ z • e₀ + φ (-z) • e₀.conjugate (rotationLift (-Real.pi) 1)).eval (D.configuration s u.1 z).snd,
        cokernelElement D s y.1 z⟫ * (D.warpedMetricAt s).volumeDensity z =
        φ z * (⟪e₀.eval (D.configuration s u.1 z).snd, cokernelElement D s y.1 z⟫ * (D.warpedMetricAt s).volumeDensity z) +
        φ (-z) * (⟪e₀.eval (D.configuration s u.1 (-z)).snd, cokernelElement D s y.1 (-z)⟫ * (D.warpedMetricAt s).volumeDensity (-z)) := by
      intro z _
      have hΦ : (D.configuration s u.1 z).snd = bifundamentalDoubletFirstRep.positiveAction negationLift (D.configuration s u.1 (-z)).snd := by rw [hceq z]; rfl
      have h2 : ⟪(e₀.conjugate (rotationLift (-Real.pi) 1)).eval (D.configuration s u.1 z).snd, cokernelElement D s y.1 z⟫ =
          ⟪e₀.eval (D.configuration s u.1 (-z)).snd, cokernelElement D s y.1 (-z)⟫ := by
        rw [hΦ, conjugate_rotationLift_eval_positiveAction e₀ he₀, hχeq z, inner_equationSymmetryAction_negationLift]
      rw [smul_add_smul_eval, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2, volumeDensity_neg D hD s z]
      ring
    have hneg := integral_neg_eq_self (fun z => φ z * (⟪e₀.eval (D.configuration s u.1 z).snd, cokernelElement D s y.1 z⟫ *
      (D.warpedMetricAt s).volumeDensity z)) volume
    rw [integral_congr_ae (ae_mem_puncturedPlane.mono hpt), integral_add hint hint.comp_neg, hneg] at h0
    linarith
  have hint : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ originComplement →
      (∀ z, v z = fieldSymmetryAction negationLift (v (-z))) →
      ∫ z, ⟪linearizedEquations (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.path.tauAt s)) (D.configuration s u.1) v z, cokernelElement D s y.1 z⟫ * (warpedMetric (D.path.tauAt s)).volumeDensity z = 0 := by
    intro v hv hcs hs he
    obtain ⟨w, hw⟩ := exists_variation_eq_of_hasCompactSupport D hD 𝒮 hM s v hv hcs hs he
    have := hDF w
    rw [inner_eq_integral_cokernelElement D hD 𝒮 hM s (𝒮.equationDeriv s u w) y (fun z => linearizedEquations (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.path.tauAt s)) (D.configuration s u.1) (D.variation s w.1) z)
      (fun z hz => ((hdict.2.2.2 z hz).2.2.2.2.2.1 w).1)] at this
    rw [hw] at this; exact this
  have hp : ‖((R₁ + 1 / 2 : ℝ) : ℂ)‖ = R₁ + 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hall := (Fact.out : CokernelUniqueContinuation) D.firstCoupling D.secondCoupling hD.one_le_firstCoupling hD.two_lt_secondCoupling (D.path.tauAt s) (D.configuration s u.1) (cokernelElement D s y.1)
    {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₁ + 1} hτ hcsm hχsm (fun z _ => hceq z) (fun z _ => hχeq z) hint hOo
    ⟨_, show R₁ < _ ∧ _ by rw [hp]; constructor <;> linarith⟩ hOm hzero
  have hy0 : ∀ z ∈ originComplement, y.1 z = 0 := fun z hz => by
    have h : cokernelElement D s y.1 z = 0 := hall z hz
    unfold cokernelElement at h
    rcases smul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (mul_pos (pow_pos (isWeight_lengthScale_and_pos_and_neg.2 z).1 2) (volumeDensity_pos D hD s z hz)).ne')
    · exact ((hdict.2.2.2 z hz).2.1).bijective.1 (h.trans (map_zero _).symm)
  exact ((Fact.out : StandardScaleOperatorBounds) EquationSpace equationNegationSymmetry 𝒮.equationScale hM.equationScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale hM.equationScale_isStandard).1 y 0 fun z hz => by simpa using hy0 z hz

instance instFactModelPerturbationsSpan
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact SolutionsNearOrbitAtInfinity] [Fact CokernelUniqueContinuation] [Fact EquivariantPolynomialsSpan]
    [Fact BumpPerturbationAdmissible] [Fact PerturbationRepresentable] [Fact RealizationFieldEquationFormulas] [Fact SectionVariationCorrespondence] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact StandardScaleOperatorBounds]
    [Fact InterpolatedMetricFamilyProperties] : Fact PerturbationsSpanCokernel := ⟨perturbationsSpan⟩

end MonopoleEquations
