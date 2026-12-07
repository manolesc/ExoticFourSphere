import MonopoleEquations.ProductDecompositionDegree.PassivePairingSmoothSections
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

set_option maxHeartbeats 1600000 in
theorem continuous_productGaugeSystem_infinitesimalAction (hV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting) :
    Continuous fun p : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) × (S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2)) =>
      Y.productGaugeSystem.infinitesimalAction S.time p.1 p.2 := by
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have h𝒮 : S.realization.scaledSystem.IsAdmissible := hGV X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  have hdc := continuous_infinitesimalAction_uncurry hV S.realization.scaledSystem h𝒮 S.timeSet S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion S.time
  have e : (fun p : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) × (S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2)) =>
      Y.productGaugeSystem.infinitesimalAction S.time p.1 p.2) = fun p => Y.configEquiv (S.realization.gaugeSystem.infinitesimalAction S.time (Y.configEquiv.symm p.1) (Y.infinitesimalEquiv.symm p.2)) := by
    funext p; exact productGaugeSystem_infinitesimalAction_eq Y S.time p.1 p.2
  rw [e]
  exact Y.configEquiv.continuous.comp (hdc.comp ((Y.configEquiv.symm.continuous.comp continuous_fst).prodMk
    (Y.infinitesimalEquiv.symm.continuous.comp continuous_snd)))

set_option maxHeartbeats 1600000 in
theorem pairing_add_eq_inner_passive_infinitesimalAction (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra)
    (hL : CompletedSpaceExtensionExists) (hK : BundleCocyclesOrthogonal) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible)
    {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) (x : Y.passivePositiveScale.CompletedLevel (7 + 1))
    (ξ : S.subInfinitesimalScale.CompletedLevel (7 + 2)) (f : Y.functionScale.CompletedLevel (7 + 2)) :
    D.factorPairing (D.spinorPairingGauge z.2.2 x) ξ + D.circlePairing (D.spinorPairingForm z.2.2 x) f = D.spinorInner x (Y.productGaugeSystem.infinitesimalAction S.time z (ξ, f)).2.2 := by
  have hF : DenseRange (Prod.map (Y.configEquiv ∘ S.configScale.toCompletedLevel (7 + 1)) (Prod.map (Y.passivePositiveScale.toCompletedLevel (7 + 1))
      (Prod.map (S.subInfinitesimalScale.toCompletedLevel (7 + 2)) (Y.functionScale.toCompletedLevel (7 + 2))))) :=
    (Y.configEquiv.surjective.denseRange.comp (denseRange_toCompletedLevel hE _ _) Y.configEquiv.continuous).prodMap
      ((denseRange_toCompletedLevel hE _ _).prodMap ((denseRange_toCompletedLevel hE _ _).prodMap (denseRange_toCompletedLevel hE _ _)))
  let g1 : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) × Y.passivePositiveScale.CompletedLevel (7 + 1) × S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2)
    → ℝ := fun p => D.factorPairing (D.spinorPairingGauge p.1.2.2 p.2.1) p.2.2.1 + D.circlePairing (D.spinorPairingForm p.1.2.2 p.2.1) p.2.2.2
  let g2 : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) × Y.passivePositiveScale.CompletedLevel (7 + 1) × S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2)
    → ℝ := fun p => D.spinorInner p.2.1 (Y.productGaugeSystem.infinitesimalAction S.time p.1 (p.2.2.1, p.2.2.2)).2.2
  have hg1 : Continuous g1 := by fun_prop
  have hdc := continuous_productGaugeSystem_infinitesimalAction hV hGV hS Y
  have hg2 : Continuous g2 := by
    have h1 : Continuous fun p : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) × Y.passivePositiveScale.CompletedLevel (7 + 1) ×
        S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2) => Y.productGaugeSystem.infinitesimalAction S.time p.1 (p.2.2.1, p.2.2.2) :=
      hdc.comp (continuous_fst.prodMk (by fun_prop))
    exact (D.spinorInner.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp (continuous_snd.comp h1))
  have heq : g1 = g2 := hF.equalizer hg1 hg2 (funext fun q =>
    pairing_add_eq_inner_passive_infinitesimalAction_of_smooth hE hV hGV hGD hPA hL hK hS hY hD q.1 q.2.1 q.2.2.1 q.2.2.2)
  exact congrFun heq (z, x, ξ, f)

set_option maxHeartbeats 1600000 in
theorem passive_infinitesimalAction_one_eq (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra)
    {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible)
    {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) :
    (Y.productGaugeSystem.infinitesimalAction S.time z (0, D.constOne)).2.2 = D.complexStructure z.2.2 := by
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have h𝒮 : S.realization.scaledSystem.IsAdmissible := hGV X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  obtain ⟨u, -, hu, -, hone, -⟩ := hD.isLinearData.exists_constant_sections_eq_one_neg_one
  obtain ⟨ζ, hζ, -⟩ := hY.gaugeSplitting_surjective_on_smooth 0 u
  have hl : Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = (0, D.constOne) := by rw [hζ, hone, map_zero]
  have pζ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ζ.1 a x = InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor) := fun a x hx => by
    have p := restrict_eq_and_circleFactorCoord_eq_of_split hE hY ζ 0 u hζ a x hx
    rw [← include_restrict_add_circleFactorCoord_smul_basis hPA hS (ζ.1 a x), p.1, p.2, hu a hx]; simp
  have hF : DenseRange (Y.configEquiv ∘ S.configScale.toCompletedLevel (7 + 1)) := Y.configEquiv.surjective.denseRange.comp (denseRange_toCompletedLevel hE _ _) Y.configEquiv.continuous
  have hdc := continuous_productGaugeSystem_infinitesimalAction hV hGV hS Y
  have hg1 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) =>
      (Y.productGaugeSystem.infinitesimalAction S.time z (0, D.constOne)).2.2 :=
    continuous_snd.comp (continuous_snd.comp (hdc.comp (continuous_id.prodMk continuous_const)))
  have hg2 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) => D.complexStructure z.2.2 := by fun_prop
  have heq := hF.equalizer hg1 hg2 (funext fun w => by
    simp only [Function.comp]
    rw [← hl, productGaugeSystem_infinitesimalAction_eq, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      infinitesimalAction_toCompletedLevel hE hV S.realization.scaledSystem h𝒮 S.timeSet S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion]
    obtain ⟨φ₁, φ₂, es, es₂, hss⟩ := exists_passiveComponent_infinitesimalAction_apply hGD hPA hS hY w ζ
    rw [es, es₂]
    obtain ⟨φ₃, h₃, e₃⟩ := hD.isLinearData.configComplexStructure_isPointwise φ₁
    dsimp only at h₃ e₃
    rw [e₃]
    congr 1
    refine smoothSections_ext _ _ fun a x hx => ?_
    rw [hss a x hx, h₃ a hx, pζ a x hx])
  exact congrFun heq z
end InfinitesimalActionAdjoint
end MonopoleEquations
