import MonopoleEquations.LinearizationLimits.LinearizationBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem snd_eqOnTargets_chiralOperator_of_isOrthogonalToRange [Fact DeformationOperatorGlobalProperties] [Fact LinearizationMapsSections] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (hc : M.IsSmoothConfigurationSection z.configuration) {τ : GaugeFactor r s → ℝ} {y : 𝒜.LocalFamily (EquationFibre r s V)} {h : 𝒜.LocalFamily V}
    (hco : z.IsOrthogonalToRange M τ y h) {C : ℝ} (hL : LinearizationBounds M p z C) :
    𝒜.EqOnTargets (fun a x => (y a x).snd) (fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (h a)) := by
  have hG := integralProperties M.frameGeometry
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hMA := (‹Fact HasSmoothOperations›).out M τ hP
  have cM := smoothSectionCalculus M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hY := (hD.2.2.2.2.2.2.2.1 y).1 hco.1.1
  have hw := hY.2
  have hDh : B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) := hMA.isSmoothSection_chiralOperator hc.1.isConnection hco.2.1.1
  set η : 𝒜.LocalFamily V := 𝒜.indicatorTarget fun a x => (y a x).snd - P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x with hηdef
  have hηS : B.negativeActionCocycle.IsSmoothSection η := cM.isSmoothSection_indicatorTarget (cM.isSmoothSection_sub hw hDh)
  have hη : η ∈ B.negativeActionCocycle.smoothSections := ⟨hηS, fun a x hx => Set.indicator_of_notMem hx _⟩
  have hηU : ∀ a, ∀ x ∈ 𝒜.chartTarget a, η a x = (y a x).snd - P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x :=
    fun a x hx => Set.indicator_of_mem hx _
  have h0 : (0 : 𝒜.LocalFamily (ConfigurationFibre r s V)) ∈ B.configCocycle.smoothSections := Submodule.zero_mem _
  have hdw0 := weightDeriv_eq_zero_of_snd_eq_zero hL h0 (fun _ _ => rfl)
  have hdU0 := wordCombinationDeriv_zero hP hp hx hc τ hL
  have key := hco.2.2 0 h0 (η, 0, 0) hη
  have e1 : M.l2Inner y (z.linearizedFieldEquations M τ 0 (η, 0, 0)) = M.frameGeometry.integral fun a x => -⟪(y a x).snd, η a x⟫ := by
    unfold CompatibleMetric.l2Inner
    refine hG.integral_congr fun a x hx => ?_
    simp only [StabilizedConfiguration.linearizedFieldEquations, BlockWeightedExtension.curvatureEquationDeriv, hdw0, ThickeningChoice.wordCombination]
    simp [codiffSelfDualOperator, firstOrderOperator_zero, scaledMomentMap_zero_left, scaledMomentMap_zero_right, chiralOperator_zero, hdU0 z.curvatureParameter a x hx]
  have e2 : M.l2Inner h (z.linearizedAdjointEquation M 0 (η, 0, 0)) =
      M.frameGeometry.integral fun a x => ⟪h a x, P.chiralOperatorAdjoint (M.frame a) (z.configuration.potential a) (η a) x⟫ := by
    unfold CompatibleMetric.l2Inner
    refine hG.integral_congr fun a x hx => ?_
    simp [StabilizedConfiguration.linearizedAdjointEquation, ThickeningChoice.wordCombination, hdU0 z.spinorParameter a x hx]
  have hu : B.positiveFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (h a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) := by
    refine (hD.2.2.2.2.1 _).2 ⟨hco.2.1.1, ?_, ?_⟩
    · exact (smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero
    · exact (smoothSectionCalculus M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)).isSmoothSection_zero
  have hχ : B.negativeFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (η a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) := by
    refine (hD.2.2.2.2.2.1 _).2 ⟨hηS, ?_⟩
    exact (smoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle).isSmoothSection_zero
  have hadj := (hD.2.2.2.2.2.2.2.2 z.configuration.potential hc.1.isConnection).2.2.2.2 _ _ hu hχ
  have e3 : M.frameGeometry.integral (fun a x => ⟪h a x, P.chiralOperatorAdjoint (M.frame a) (z.configuration.potential a) (η a) x⟫) =
      M.frameGeometry.integral (fun a x => ⟪P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x, η a x⟫) := by
    have l : M.l2Inner (M.localDeformationOperator z.configuration.potential fun a x => orthogonalSumMk (h a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
        (fun a x => orthogonalSumMk (η a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) =
        M.frameGeometry.integral (fun a x => ⟪P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x, η a x⟫) := by
      unfold CompatibleMetric.l2Inner CompatibleMetric.localDeformationOperator QuaternionicRepresentation.unperturbedDeformationOperator; congr 1; funext a x; simp
    have rr : M.l2Inner (fun a x => orthogonalSumMk (h a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
        (M.localDeformationAdjoint z.configuration.potential fun a x => orthogonalSumMk (η a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) =
        M.frameGeometry.integral (fun a x => ⟪h a x, P.chiralOperatorAdjoint (M.frame a) (z.configuration.potential a) (η a) x⟫) := by
      unfold CompatibleMetric.l2Inner CompatibleMetric.localDeformationAdjoint QuaternionicRepresentation.adjointChiralCodiffOperator; congr 1; funext a x; simp
    rw [← l, ← rr, hadj]
  have cw : 𝒜.IsContinuous fun a x => ⟪(y a x).snd, η a x⟫ := (cM.isSmooth_inner (negativeActionCocycle_isOrthogonalCocycle hP) hw hηS).1
  have cD : 𝒜.IsContinuous fun a x => ⟪P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x, η a x⟫ := (cM.isSmooth_inner (negativeActionCocycle_isOrthogonalCocycle hP) hDh hηS).1
  have e4 : M.frameGeometry.integral (fun a x => -⟪(y a x).snd, η a x⟫ + ⟪P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x, η a x⟫) = 0 := by
    rw [hG.integral_add (isContinuous_neg cw) cD, ← e3, ← e1, ← e2, key]
  have e5 : M.frameGeometry.integral (fun a x => -⟪(y a x).snd, η a x⟫ + ⟪P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x, η a x⟫) =
      -1 * M.l2NormSq η := by
    unfold CompatibleMetric.l2NormSq; rw [← hG.integral_const_mul]
    refine hG.integral_congr fun a x hx => ?_
    show _ = -1 * ‖η a x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    rw [hηU a x hx]
    simp only [inner_sub_left, inner_sub_right]; ring
  have hn : M.l2NormSq η ≤ 0 := by linarith
  intro a x hx
  have := eq_zero_of_l2NormSq_nonpos M (negativeActionCocycle_isOrthogonalCocycle hP) hηS hn a x hx
  rw [hηU a x hx, sub_eq_zero] at this
  exact this

end CokernelEstimates
end MonopoleEquations
