import MonopoleEquations.WeightedAnalysis.FieldNormalizationInvertibility
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationLinearCombinationEval
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem rapidEquivariantSubmodule_apply_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) :
    u.1 0 = 0 := by
  obtain ⟨-, h0, -⟩ := u.2
  exact h0

theorem rapidEquivariantSubmodule_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u v : rapidEquivariantSubmodule σ)
    (h : ∀ z ∈ originComplement, u.1 z = v.1 z) : u = v := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z = 0
  · subst hz; rw [rapidEquivariantSubmodule_apply_zero u, rapidEquivariantSubmodule_apply_zero v]
  · exact h z hz

theorem rapidEquivariantSubmodule_differentiableAt {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ u.1 z := by
  obtain ⟨hr, -, -⟩ := u.2
  exact ((hr 0).contDiffOn.differentiableOn (by simp) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem rapidEquivariantSubmodule_sum_smul_apply {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W}
    (l : RealCoordinateSpace n) (f : Fin n → rapidEquivariantSubmodule σ) (z : ℂ) : (∑ j, l j • f j).1 z = ∑ j, l j • (f j).1 z := by
  simp [Finset.sum_apply]

end PerturbationLinearCombinationEval
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PerturbationLinearCombinationEval

theorem sum_smul_apply_eq_equationNormalization_eval {n : ℕ} (D : CouplingPath) (e : Fin n → ℂ → BoundedPolynomialMap) (N : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry)
    (DN : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (hRN : ∀ j, CouplingPath.RepresentsPerturbation D (e j) (N j) (DN j))
    (s : ℝ) (l : RealCoordinateSpace n) (u : rapidEquivariantSubmodule fieldNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (∑ j, l j • N j s u).1 z = D.equationNormalization s z ((linearCombination l e z).eval (D.configuration s u.1 z).snd) := by
  rw [rapidEquivariantSubmodule_sum_smul_apply, eval_linearCombination, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hRN j).perturbation_apply s u z hz, map_smul]

theorem sum_smul_deriv_apply_eq_equationNormalization_fderiv {n : ℕ} (D : CouplingPath) (e : Fin n → ℂ → BoundedPolynomialMap) (N : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry)
    (DN : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (hRN : ∀ j, CouplingPath.RepresentsPerturbation D (e j) (N j) (DN j))
    (s : ℝ) (l : RealCoordinateSpace n) (u v : rapidEquivariantSubmodule fieldNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (∑ j, l j • DN j s u v).1 z =
      D.equationNormalization s z (fderiv ℝ (linearCombination l e z).eval (D.configuration s u.1 z).snd (D.variation s v.1 z).snd) := by
  rw [rapidEquivariantSubmodule_sum_smul_apply, fderiv_eval_linearCombination, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hRN j).perturbationDeriv_apply s u v z hz, map_smul]

end PerturbationLinearCombinationEval

set_option maxHeartbeats 1600000 in
open PerturbationLinearCombinationEval in
theorem zeroRegularityCorrespondence [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact SectionVariationCorrespondence] [Fact RealizationFieldEquationFormulas]
    [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact DecayImprovement] [Fact StandardScaleOperatorBounds] [Fact FrameChangeActionProperties] [Fact FieldComponentProperties]
    [Fact ExistsStandardScale] : ZeroRegularityCorrespondence := by
  intro D hD 𝒮 hM R₁ hR₁ R₂ n e N DN hP hRN s l u
  have hF : FieldComponentProperties := Fact.out
  have hW : ScaleFunctionsProperties := Fact.out
  obtain ⟨hcs, -, -, hpt⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  have hDV := (Fact.out : SectionVariationCorrespondence) D hD 𝒮 hM
  have hω1 : (D.fieldNormalization s 1).IsInvertible := (hpt 1 one_ne_zero).1
  have hωi : ∀ z, (D.fieldNormalization s z).IsInvertible := fieldNormalization_isInvertible_of_one hW hF D s hω1
  refine ⟨⟨fun h => ⟨(hDV.1 s u).2, fun z hz => ?_⟩, fun h => rapidEquivariantSubmodule_ext _ _ fun z hz => ?_⟩, ?_⟩
  · obtain ⟨-, hνi, -, -, hFz, -⟩ := hpt z hz
    have e1 := congrArg (fun x : rapidEquivariantSubmodule equationNegationSymmetry => x.1 z) h
    simp only at e1
    rw [hFz, sum_smul_apply_eq_equationNormalization_eval D e N DN hRN s l u hz] at e1
    exact sub_eq_zero.2 (injective_of_isInvertible hνi e1)
  · obtain ⟨-, -, -, -, hFz, -⟩ := hpt z hz
    rw [hFz, sum_smul_apply_eq_equationNormalization_eval D e N DN hRN s l u hz]
    exact congrArg _ (sub_eq_zero.1 (h.perturbedEquations_eq_zero z hz))
  constructor
  · intro hR v hv hq
    have hMW : WeightProperties := Fact.out
    have hA : FrameChangeActionProperties := Fact.out
    obtain ⟨-, -, hg, -, -, -, hrho, -⟩ := hW
    set v' : ℂ → FieldSpace := fun z => (D.fieldNormalization s z).inverse (v z) with hv'
    have hvar : D.variation s v' = v := funext fun z => apply_inverse_of_isInvertible (hωi z) (v z)
    have hlin : ∀ z ∈ originComplement, linearizedEquations D.couplings (D.warpedMetricAt s) (D.configuration s u.1) v z =
        fderiv ℝ (linearCombination l e z).eval (D.configuration s u.1 z).snd (v z).snd := fun z hz => sub_eq_zero.1 (hq z hz).1
    have hgf : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.configuration s u.1) v z = 0 := fun z hz => (hq z hz).2
    obtain ⟨hsm, hint⟩ := hDV.2.2 s v hv
    have hdv : ∀ z ∈ originComplement, DifferentiableAt ℝ v' z := fun z hz =>
      (hsm.differentiableOn (by simp) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
    obtain ⟨sW, hsW⟩ := (Fact.out : ExistsStandardScale) DeformationTarget deformationNegationSymmetry
    obtain ⟨_qY, _qM, _jY, _jM, -, -, -, -, -, -, hK⟩ := (Fact.out : DeformationTargetSplitting) D hD 𝒮 hM sW hsW
    obtain ⟨K, hKr, -, -, -, hTn⟩ := hK s u
    have hTC := (Fact.out : ScaledDerivBoundedCalculus)
    have hMT := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
    have hMC := (Fact.out : HomotopyCoercivity) D hD s
    have hTB : IsScaledDerivBounded 0 (fun z => D.modelCoefficient s z + K z) :=
      (((hTC (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 0 D.modelCoefficient hMT.2.2.2.1).1 s).add (hKr 0)
    have hTk : IsScaledDerivBounded (-1) (fun z => D.remainderPart s z + K z) :=
      (((hTC (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 (-1) D.remainderPart hMT.2.2.1).1 s).add (hKr (-1))
    have hCo : IsGloballyCoercive fieldNegationSymmetry symbol (fun z => D.modelCoefficient s z + K z) := by
      have e : (fun z => D.modelCoefficient s z + K z) = fun z => D.symmetricModelPart s z + (1 : ℝ) • D.fiberDirectionPart s z + (D.remainderPart s z + K z) := by
        funext z; simp only [CouplingPath.modelCoefficient, one_smul]; abel
      rw [e]; exact (hMC.2.2.1 1 _ hTk).1
    set G : ℂ → DeformationTarget := fun z => (slowWeight z)⁻¹ •
      deformationEquationIncl (D.equationNormalization s z (fderiv ℝ (linearCombination l e z).eval (D.configuration s u.1 z).snd (v z).snd)) with hG
    have hTv : ∀ z ∈ originComplement, D.normalizedDeformationOperator s (D.configuration s u.1) v' z =
        deformationEquationIncl (D.equationNormalization s z (fderiv ℝ (linearCombination l e z).eval (D.configuration s u.1 z).snd (v z).snd)) := by
      intro z hz
      unfold CouplingPath.normalizedDeformationOperator
      rw [hvar, hlin z hz, hgf z hz, map_zero, map_zero, zero_add]
    have hL : ∀ z ∈ originComplement, G z = firstOrderOperator symbol (fun z => D.modelCoefficient s z + K z) v' z := by
      intro z hz
      have h1 := hTn v' z hz (hdv z hz)
      rw [hTv z hz] at h1
      have h0 : slowWeight z ≠ 0 := (lt_of_lt_of_le one_pos (hg z).2.2.1).ne'
      show (slowWeight z)⁻¹ • _ = _
      rw [h1, inv_smul_smul₀ h0]
    have hGr : IsRapidlyDecaying G := by
      have hρsm : ContDiffOn ℝ ∞ (fun z => (slowWeight z)⁻¹) originComplement :=
        hrho.contDiffOn.inv fun z _ => (lt_of_lt_of_le one_pos (hg z).2.2.1).ne'
      have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (linearCombination l e z).eval (D.configuration s u.1 z).snd (v z).snd) originComplement :=
        ((contDiff_fderiv_eval hA).comp_contDiffOn ((contDiff_linearCombination l e fun j => (hP j).contDiff).contDiffOn.prodMk
          (spinorComponent.contDiff.comp_contDiffOn hcs))).clm_apply (spinorComponent.contDiff.comp_contDiffOn hv.contDiffOn)
      refine (hTC DeformationTarget ℝ ℝ).2.2.2.2.2.2.2.1 G (R₂ + 1)
        (hρsm.smul (deformationEquationIncl.contDiff.comp_contDiffOn ((contDiffOn_equationNormalization hF hMW D hD s).clm_apply hfd))) fun z hz hr => ?_
      have hc : linearCombination l e z = 0 := by
        apply linearCombination_eq_zero_of_norm_le_or_le l hP z
        by_cases h1 : ‖z‖ ≤ R₁
        · exact Or.inl h1
        · right
          have h1' : 1 ≤ ‖z‖ := by linarith [not_le.1 h1]
          have := ((hg z).2.2.2.2.2.2 h1').2.2
          linarith
      show (slowWeight z)⁻¹ • _ = 0
      rw [hc, fderiv_eval_zero, map_zero, map_zero, smul_zero]
    have heqv : ∀ z ∈ originComplement, v' z = fieldNegationSymmetry (v' (-z)) := by
      intro z hz
      show (D.fieldNormalization s z).inverse (v z) = fieldNegationSymmetry ((D.fieldNormalization s (-z)).inverse (v (-z)))
      rw [hv.eq_act_apply_neg z hz, fieldNormalization_neg hMW D hD s z]
      exact inverse_apply_comm_of_comp_comm (hωi z) (fieldNormalization_comm_fieldNegationSymmetry hF D s z) _
    have hv'r : IsRapidlyDecaying v' := (Fact.out : DecayImprovement) FieldSpace DeformationTarget fieldNegationSymmetry symbol _ hMC.1 hTB hCo v' (-3) hsm heqv hint
      fun p => (hTC DeformationTarget ℝ ℝ).2.2.1 p G _ (hGr p) hL
    obtain ⟨ũ, hũ⟩ := ((Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard).2.1 v' hv'r heqv
    have hloc : ∀ z ∈ originComplement, D.normalizedDeformationOperator s (D.configuration s u.1) ũ.1 z = D.normalizedDeformationOperator s (D.configuration s u.1) v' z := by
      intro z hz
      rw [hTn ũ.1 z hz (rapidEquivariantSubmodule_differentiableAt ũ hz), hTn v' z hz (hdv z hz)]
      have hE : ũ.1 =ᶠ[𝓝 z] v' := Filter.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) hũ
      unfold firstOrderOperator
      rw [hE.fderiv_eq, hũ hz]
    have hw : ∀ z ∈ originComplement, D.variation s ũ.1 z = v z := by
      intro z hz
      show D.fieldNormalization s z (ũ.1 z) = v z
      rw [hũ hz]; exact apply_inverse_of_isInvertible (hωi z) (v z)
    have hDFe : 𝒮.equationDeriv s u ũ = ∑ j, l j • DN j s u ũ := rapidEquivariantSubmodule_ext _ _ fun z hz => by
      obtain ⟨-, -, -, -, -, hDFz, -⟩ := hpt z hz
      rw [(hDFz ũ).1, sum_smul_deriv_apply_eq_equationNormalization_fderiv D e N DN hRN s l u ũ hz]
      have e1 := congrArg deformationEquationProj (hloc z hz)
      unfold CouplingPath.normalizedDeformationOperator at e1
      rw [deformationEquationProj_gaugeIncl_add_equationIncl hF, deformationEquationProj_gaugeIncl_add_equationIncl hF, hvar] at e1
      rw [e1, hw z hz, hlin z hz]
    have hδe : 𝒮.gaugeFixing s u ũ = 0 := rapidEquivariantSubmodule_ext _ _ fun z hz => by
      obtain ⟨-, -, -, -, -, hDFz, -⟩ := hpt z hz
      rw [(hDFz ũ).2]
      have e1 := congrArg deformationGaugeProj (hloc z hz)
      unfold CouplingPath.normalizedDeformationOperator at e1
      rw [deformationGaugeProj_gaugeIncl_add_equationIncl hF, deformationGaugeProj_gaugeIncl_add_equationIncl hF, hvar, hgf z hz, map_zero] at e1
      rw [e1]; rfl
    have hũ0 := hR ũ hDFe hδe
    intro z hz
    rw [← congrFun hvar z]
    show D.fieldNormalization s z (v' z) = 0
    rw [← hũ hz, hũ0]
    exact map_zero _
  · intro hW' v hDF hδ
    have heqs : ∀ z ∈ originComplement, perturbedLinearization (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.weightParameter s)) (linearCombination l e) (D.configuration s u.1) (D.variation s v.1) z = 0 ∧
        gaugeFixingCondition (doubletCouplings D.firstCoupling D.secondCoupling) (warpedMetric (D.weightParameter s)) (D.configuration s u.1) (D.variation s v.1) z = 0 := by
      intro z hz
      obtain ⟨-, hνi, hνMi, -, -, hDFz, -⟩ := hpt z hz
      have e1 : (𝒮.equationDeriv s u v).1 z = (∑ j, l j • DN j s u v).1 z := by rw [hDF]
      have e2 : (𝒮.gaugeFixing s u v).1 z = 0 := by rw [hδ]; rfl
      rw [(hDFz v).1, sum_smul_deriv_apply_eq_equationNormalization_fderiv D e N DN hRN s l u v hz] at e1
      rw [(hDFz v).2] at e2
      exact ⟨sub_eq_zero.2 (injective_of_isInvertible hνi e1), injective_of_isInvertible hνMi (e2.trans (map_zero _).symm)⟩
    refine rapidEquivariantSubmodule_ext _ _ fun z hz => ?_
    have hv0 := hW' (D.variation s v.1) (hDV.1 s v).1 heqs z hz
    have : v.1 z = 0 := injective_of_isInvertible (hωi z) (by rw [map_zero]; exact hv0)
    rw [this]; rfl

instance instFactZeroRegularityCorrespondence
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact SectionVariationCorrespondence] [Fact RealizationFieldEquationFormulas]
    [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact DecayImprovement] [Fact StandardScaleOperatorBounds] [Fact FrameChangeActionProperties] [Fact FieldComponentProperties]
    [Fact ExistsStandardScale] : Fact ZeroRegularityCorrespondence := ⟨zeroRegularityCorrespondence⟩
end MonopoleEquations
