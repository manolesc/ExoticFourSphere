import MonopoleEquations.ProductDecompositionDegree.ConstantCentralGaugeCompletion
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantCentralGauge

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} {Y : S.CompletedSpaceSplitting}

set_option maxHeartbeats 1600000 in
theorem passiveEquationAction_eq_of_const [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra]
    (hS : S.IsAdmissible) (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (γ : S.realization.gaugeGroup) (w : S.bundle.fibreAlgebraCocycle.smoothSections)
    (hγ : S.realization.groupToAlgebra γ = S.algebraScale.toCompletedLevel (7 + 2) w) {c : GaugeAmbientAlgebra r s} (hwc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = S.jointRepresentation.gaugeToFibreAlgebra c)
    (p q : ℝ) (hQ : S.passiveRep.groupAction c = p • 1 + q • S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor))) :
    D.fiberEquationAction γ = p • 1 + q • D.targetComplexStructure := by
  have hE := (Fact.out : ContinuousExtensionProperties)
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hPv S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  obtain ⟨-, hSV2, -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ S.realization.scaledSystem hV 7 (by norm_num) _ _ S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
  obtain ⟨-, -, -, haY, -, -⟩ := hSV2 w γ hγ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hPr, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V S.jointRepresentation hPv
  obtain ⟨-, -, -, -, hact, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  refine DFunLike.coe_injective ((denseRange_toCompletedLevel hE Y.passiveNegativeScale 7).equalizer (D.fiberEquationAction γ).continuous
    (p • 1 + q • D.targetComplexStructure).continuous (funext fun v => ?_))
  show D.fiberEquationAction γ (Y.passiveNegativeScale.toCompletedLevel 7 v) = (p • 1 + q • D.targetComplexStructure) (Y.passiveNegativeScale.toCompletedLevel 7 v)
  obtain ⟨z, hz⟩ := hY.equationSplitting_surjective_on_smooth 0 0 v
  rw [map_zero, map_zero] at hz
  have hz' : Y.equationEquiv.symm (0, 0, Y.passiveNegativeScale.toCompletedLevel 7 v) = S.equationScale.toCompletedLevel 7 z := by
    rw [← hz, ContinuousLinearEquiv.symm_apply_apply]
  have hx : S.realization.gaugeSystem.equationAction γ (S.equationScale.toCompletedLevel 7 z) = S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equationRep w z) := by
    have h1 := congrArg (fun T : S.equationScale.CompletedLevel 7 →L[ℝ] S.equationScale.CompletedLevel 7 => T (S.equationScale.toCompletedLevel 7 z)) haY
    refine h1.trans (extend_toCompletedLevel hE (bdd_apply_of_bilinearBdd (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1 w) z)
  obtain ⟨v₁, hv₁, hv₁'⟩ := hY.equationEquiv_passive_extends (S.realization.scaledSystem.equationRep w z)
  obtain ⟨v₂, hv₂, hv₂'⟩ := hY.equationEquiv_passive_extends z
  have hv₂v : v₂ = v := by
    apply toCompletedLevel_injective hE Y.passiveNegativeScale 7
    have e : (Y.equationEquiv (S.equationScale.toCompletedLevel 7 z)).2.2 = Y.passiveNegativeScale.toCompletedLevel 7 v₂ := hv₂'
    rw [← e, hz]
  subst hv₂v
  obtain ⟨v₃, hv₃, hv₃'⟩ := hD.isLinearData.equationComplexStructure_isPointwise v₂
  have hv : v₁ = p • v₂ + q • v₃ := by
    refine ext_of_eqOn_chartTarget fun a x hx => ?_
    have e1 : v₁.1 a x = S.passiveProjection (((S.realization.scaledSystem.equationRep w z).1 a x).snd) := hv₁ a hx
    have e2 : S.passiveProjection ((z.1 a x).snd) = v₂.1 a x := (hv₂ a hx).symm
    have e3 : v₃.1 a x = S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor)) (v₂.1 a x) := hv₃ a hx
    show v₁.1 a x = p • v₂.1 a x + q • v₃.1 a x
    rw [e1, S.realization.isGeometric.equationRep_apply w z a x hx, equationAction_snd, hwc a x hx, gaugeToFibreAlgebra_negativeAction hPr, (hact c _).2, e2, hQ, e3]
    simp
  have e1 : (Y.equationEquiv (S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equationRep w z))).2.2 = Y.passiveNegativeScale.toCompletedLevel 7 v₁ := hv₁'
  rw [hD.passiveEquationAction_eq, hz', hx, e1, hv, map_add, map_smul, map_smul, ← hv₃']
  simp

end ConstantCentralGauge
end MonopoleEquations
