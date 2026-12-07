import MonopoleEquations.ProductDecompositionDegree.ReducedPairingDelta
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
theorem continuous_infinitesimalAction_uncurry (hV : LevelCompletionExtendsSmoothData) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (h𝒮 : 𝒮.IsAdmissible) (J : Set ℝ) {G : Type}
    [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) :
    Continuous fun p : 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.infinitesimalScale.CompletedLevel (7 + 2) => 𝒢.infinitesimalAction t p.1 p.2 := by
  have hd := (hV SX SY SL SA ST 𝒮 h𝒮 7 le_rfl J G 𝒢 val hR).2.2.1
  have : (fun p : 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.infinitesimalScale.CompletedLevel (7 + 2) => 𝒢.infinitesimalAction t p.1 p.2) = fun p =>
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (7 + 2) (7 + 2) 𝒮.infinitesimalEmbedding p.2) p.1 +
        𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (7 + 2) (7 + 1) (𝒮.infinitesimalAction t 0) p.2 := by
    funext p; exact hd t p.1 p.2
  rw [this]; fun_prop

theorem infinitesimalAction_toCompletedLevel (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (h𝒮 : 𝒮.IsAdmissible) (J : Set ℝ) {G : Type}
    [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (w : SX) (ζ : SL) :
    𝒢.infinitesimalAction t (𝒮.configScale.toCompletedLevel (7 + 1) w) (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.infinitesimalAction t w ζ) := by
  have h := (hV SX SY SL SA ST 𝒮 h𝒮 7 le_rfl J G 𝒢 val hR).2.2.2.2 t w
  rw [h.2.2.2.2.1, extend_toCompletedLevel hE _ _ _ _ _ h.2.1]
end

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

set_option maxHeartbeats 1600000 in
theorem productGaugeSystem_infinitesimalAction_eq {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (Y : S.CompletedSpaceSplitting) (t : ℝ) (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1))
    (η : S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2)) : Y.productGaugeSystem.infinitesimalAction t z η = Y.configEquiv (S.realization.gaugeSystem.infinitesimalAction t (Y.configEquiv.symm z) (Y.infinitesimalEquiv.symm η)) := by
  have h := transport_deriv_apply (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S) Y.configEquiv (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) Y.infinitesimalEquiv Y.infinitesimalEquivLower t (Y.configEquiv.symm z) (Y.infinitesimalEquiv.symm η)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 1600000 in
theorem restrict_eq_and_circleFactorCoord_eq_of_split (hE : ContinuousExtensionProperties) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (z : S.bundle.adjointCocycle.smoothSections)
    (u : S.reducedBundle.adjointCocycle.smoothSections) (u' : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections)
    (h : Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) z) = (S.subInfinitesimalScale.toCompletedLevel (7 + 2) u, Y.functionScale.toCompletedLevel (7 + 2) u')) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, InfinitesimalGaugeAlgebra.restrict S.factorMap (z.1 a x) = u.1 a x ∧ InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (z.1 a x) = u'.1 a x := by
  obtain ⟨r1, hr1, he1⟩ := hY.infinitesimalEquiv_subsystem_extends z
  obtain ⟨r2, hr2, he2⟩ := hY.infinitesimalEquiv_function_extends z
  dsimp only at he1 he2 hr1 hr2
  rw [h] at he1 he2
  have e1 : u = r1 := injective_toCompletedLevel hE _ _ he1
  have e2 : u' = r2 := injective_toCompletedLevel hE _ _ he2
  intro a x hx
  subst e1 e2
  exact ⟨(hr1 a hx).symm, (hr2 a hx).symm⟩
end InfinitesimalActionAdjoint
end MonopoleEquations
