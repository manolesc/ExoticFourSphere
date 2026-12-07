import MonopoleEquations.RoundFourSphere.ChiralOperatorOriginChartInjectivity
import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralOperator

theorem tensorCocycle_adjointCocycle_congr {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] {P₁ : QuaternionicRepresentation r s V₁} {P₂ : QuaternionicRepresentation r s V₂} (B₁ : LiftedPrincipalBundle P₁ 𝒜) (B₂ : LiftedPrincipalBundle P₂ 𝒜)
    (h : B₁.liftedTransition = B₂.liftedTransition) : B₁.cotangentTensorCocycle B₁.adjointCocycle = B₂.cotangentTensorCocycle B₂.adjointCocycle := by
  unfold LiftedPrincipalBundle.cotangentTensorCocycle LiftedPrincipalBundle.adjointCocycle
  rw [h]

theorem connection_radialComponent_eq_add {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {T : InversionChartPair X} {r s : ℕ}
    {v : TwoChartConnection r s} (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (Γ.connectionOfSection u).roundPotentials 0 = fun y => v.roundPotentials T.originChartIndex y + (u.1 T.originChartIndex y).fst := by
  funext y
  simp only [AntiSelfDualGaugeSystem.connectionOfSection, TwoChartConnection.addRoundOneForm, TwoChartConnection.roundPotentials, Matrix.cons_val_zero]
  rw [smul_add, smul_smul, mul_inv_cancel₀ (roundConformalFactor_pos y).ne', one_smul]

end ChiralOperator
open ChiralOperator

set_option maxHeartbeats 1600000 in
theorem exists_chiralOperator_gaugeSystem [hS : Fact ClutchedBundleFlatCorrespondence] [hX : Fact ExistsCoordinateScale] [hC : Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact LocalOperatorsExist]
    [Fact HasSmoothOperations] [Fact GaugeConnectionIdentities] [Fact FirstOrderSymmetricIsElliptic] [Fact IntegrationByPartsIdentities] [Fact HasEquivariantBundleMaps] [hEH : Fact EllipticRangeKernelDecomposition]
    [hHS : Fact HypoellipticConsequences] [hES : Fact ContinuousExtensionProperties] [Fact CoordinateScaleBilinearBounds] [hKV : Fact BundleCocyclesOrthogonal] [Fact ChiralOperatorConformalCovariance] [Fact WeightedSectionCalculus]
    [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] : CoupledOperatorFamilySurjectiveFiniteKernel := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ V _ _ _ P S hP
  have hd := hS.out r s V P 0 hP X T v hv
  have hU := hd.2.2.1
  have hpot : S.metric.IsConnection v.roundPotentials := (hd.2.2.2 S).1 v hv rfl
  have hB := liftedPrincipalBundle_adjointCocycle_operations S.bundle hP
  obtain ⟨σ, hσ, hl⟩ := (hX.out X T.toFiniteAtlas V S.bundle.negativeActionCocycle hB.negativeActionCocycle_isOrthogonalCocycle).1 S.metric.frameGeometry
  obtain ⟨σ', hσ', hl'⟩ := (hX.out X T.toFiniteAtlas V S.bundle.positiveActionCocycle hB.positiveActionCocycle_isOrthogonalCocycle).1 S.metric.frameGeometry
  obtain ⟨Dadj, hDadj⟩ := exists_chiralOperatorAdjoint_linearMap S.metric hP hpot
  obtain ⟨D0, hD0⟩ := exists_chiralOperator_linearMap S.metric hP hpot
  have hell := isElliptic_and_hypoelliptic_chiralOperator hU S.metric hP hpot σ σ' hσ hσ' hl hl' Dadj hDadj D0 hD0
  have hc := (hEH.out _ σ _ σ' Dadj D0 hell.1 hell.2.1 hell.2.2.1).2.2.1
  have hker := injective_of_eqOn_chiralOperator hP hv S D0 hD0
  have hsurj : Function.Surjective Dadj := by
    rw [← LinearMap.range_eq_top]
    simpa [hker] using hc.sup_eq_top
  have hHS0 := hHS.out _ σ _ σ' 1 Dadj hell.1 hell.2.1 hell.2.2.2
  have hκX : Γ.bundleData.bundle.configCocycle.IsOrthogonalCocycle := (hKV.out X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle).1
  obtain ⟨β, hβ⟩ : ∃ β : ConfigurationFibre r s ZeroDimensionalInnerProductSpace →L[ℝ] V →L[ℝ] V, ∀ w u, β w u = negSumAdjointSymbolAction P w.fst u :=
    ⟨(negSumAdjointSymbolAction P).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace), fun _ _ => rfl⟩
  have hfst : ∀ w : Γ.smoothConfigSections, (S.bundle.adjointCocycle.cotangentTensor S.metric.frameGeometry).IsSmoothSection fun a x => (w.1 a x).fst := by
    intro w
    have h1 := (hC.out S.metric.frameGeometry ((Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle).orthogonalSum Γ.bundleData.bundle.positiveActionCocycle) (Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle)).isSmoothSection_map
      (hC.out S.metric.frameGeometry (Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle) Γ.bundleData.bundle.positiveActionCocycle).hom_orthogonalSumFst w.2.1
    have h2 : S.bundle.adjointCocycle.cotangentTensor S.metric.frameGeometry = Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle :=
      (tensorCocycle_adjointCocycle_congr Γ.bundleData.bundle S.bundle (Γ.bundleData.transition_eq_clutching.trans S.transition_eq_clutching.symm)).symm
    rw [h2]
    exact h1
  have hpot' : ∀ w : Γ.smoothConfigSections, S.metric.IsConnection fun a x => v.roundPotentials a x + (w.1 a x).fst :=
    fun w => (compatibleMetric_smoothOperations S.metric hP).isConnection_add_of_isSmoothSection hpot (hfst w)
  have hsm : ∀ (w : Γ.bundleData.bundle.configCocycle.smoothSections) (u : S.bundle.negativeActionCocycle.smoothSections), S.bundle.positiveActionCocycle.IsSmoothSection fun a x => β (w.1 a x) (u.1 a x) :=
    fun w u => by simp only [hβ]; exact isSmoothSection_negSumAdjointSymbolAction S.metric hP hpot (hfst w) u
  obtain ⟨Q, hQrep, hQalg⟩ := exists_isTameBilinear_of_pointwise (W := ConfigurationFibre r s ZeroDimensionalInnerProductSpace) (κ := Γ.bundleData.bundle.configCocycle) (κ' := S.bundle.negativeActionCocycle) (κ'' := S.bundle.positiveActionCocycle) hκX hB.negativeActionCocycle_isOrthogonalCocycle hB.positiveActionCocycle_isOrthogonalCocycle β hsm
  obtain ⟨C, hCQ⟩ := (hQalg Γ.scaledSystem.configScale σ σ' Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm hσ hσ' 8 8 (by norm_num) le_rfl).1
  have hmono : ∀ z, σ'.levelNorm 7 z ≤ σ'.levelNorm 8 z := fun z => (hES.out _ σ' _ σ' 8 7).2.2.2.2.1 z (by norm_num)
  have hQ87 : Γ.scaledSystem.configScale.IsBoundedBilinear σ σ' 8 8 7 Q := ⟨C, fun w u => (hmono _).trans (hCQ w u)⟩
  obtain ⟨-, -, -, -, -, -, -, hext, -, huniq, hadd, -⟩ := hES.out _ σ _ σ' 8 7
  have hext2 := ((hES.out _ Γ.scaledSystem.configScale _ σ 8 8).2.2.2.2.2.2.2.2.2.2.2 _ σ' 7).2.1 Q hQ87
  have hbdd0 : σ.IsBoundedLinear σ' 8 7 Dadj := hell.2.2.2.isBoundedLinear 7
  have hbddQ : ∀ w, σ.IsBoundedLinear σ' 8 7 (Q w) := fun w =>
    ⟨C * Γ.scaledSystem.configScale.levelNorm 8 w, fun u => (hmono _).trans (hCQ w u)⟩
  have hkey : ∀ w : Γ.smoothConfigSections, σ.continuousExtension σ' 8 7 (Dadj + Q w) =
      σ.continuousExtension σ' 8 7 Dadj + Γ.scaledSystem.configScale.bilinearExtension σ σ' 8 8 7 Q (Γ.toConfigCompletion w) := by
    intro w
    have h1 := hadd Dadj (Q w) 1 hbdd0 (hbddQ w)
    simp only [one_smul] at h1
    rw [h1.2]
    congr 1
    exact (huniq (Q w) _ fun u => hext2 w u).2
  have hform : ∀ w : Γ.smoothConfigSections, ∀ u, T.toFiniteAtlas.EqOnTargets ((Dadj + Q w) u).1
      fun a => P.chiralOperatorAdjoint (S.metric.frame a) (fun y => v.roundPotentials a y + (w.1 a y).fst) (u.1 a) := by
    intro w u a x hx
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
    rw [hDadj u a hx, hQrep w u a x hx, hβ, chiralOperatorAdjoint_potential_add]
  have hellw : ∀ w : Γ.smoothConfigSections, InnerProductScale.HasEllipticRegularity σ σ' 1 (Dadj + Q w) := by
    intro w
    obtain ⟨Dw, hDw⟩ := exists_chiralOperator_linearMap S.metric hP (hpot' w)
    exact (isElliptic_and_hypoelliptic_chiralOperator hU S.metric hP (hpot' w) σ σ' hσ hσ' hl hl' (Dadj + Q w) (hform w) Dw hDw).2.2.2
  refine ⟨σ, σ', σ.continuousExtension σ' 8 7 Dadj, Γ.scaledSystem.configScale.bilinearExtension σ σ' 8 8 7 Q, hσ, (hHS0.2.2.2.2.1 7).2 hsurj,
    (hell.2.2.2.isFiniteIndex_and_index_eq 7).1.finiteDimensional_ker, fun u _ x => ?_⟩
  rw [← hkey u]
  have hHSw := hHS.out _ σ _ σ' 1 (Dadj + Q u) hell.1 hell.2.1 (hellw u)
  have hbu := (hadd Dadj (Q u) 1 hbdd0 (hbddQ u)).1
  simp only [one_smul] at hbu
  constructor
  · intro hx
    obtain ⟨ψ, hψ, hψ0⟩ := hHSw.1 7 x 0 (by rw [map_zero]; exact hx)
    refine ⟨ψ, hψ, fun y => ?_⟩
    have := hform u ψ T.originChartIndex (x := y) (by simp [hU])
    simp only [hψ0, S.frame_eq_stereographicSphere, Submodule.coe_zero, Pi.zero_apply] at this
    rw [connection_radialComponent_eq_add]
    exact this.symm
  · rintro ⟨ψ, rfl, hψ⟩
    have h0 : (Dadj + Q u) ψ = 0 := by
      refine eq_zero_of_eq_zero_on_originChart hP hv S hB.positiveActionCocycle_isOrthogonalCocycle _ fun y => ?_
      have := hψ y
      rw [connection_radialComponent_eq_add] at this
      rw [hform u ψ T.originChartIndex (by simp [hU])]
      simp only [S.frame_eq_stereographicSphere]
      exact this
    rw [hext _ hbu ψ, h0, map_zero]

instance instFactCoupledOperatorFamilySurjectiveFiniteKernel
    [Fact ClutchedBundleFlatCorrespondence] [Fact ExistsCoordinateScale] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact LocalOperatorsExist]
    [Fact HasSmoothOperations] [Fact GaugeConnectionIdentities] [Fact FirstOrderSymmetricIsElliptic] [Fact IntegrationByPartsIdentities] [Fact HasEquivariantBundleMaps] [Fact EllipticRangeKernelDecomposition]
    [Fact HypoellipticConsequences] [Fact ContinuousExtensionProperties] [Fact CoordinateScaleBilinearBounds] [Fact BundleCocyclesOrthogonal] [Fact ChiralOperatorConformalCovariance] [Fact WeightedSectionCalculus]
    [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] : Fact CoupledOperatorFamilySurjectiveFiniteKernel := ⟨exists_chiralOperator_gaugeSystem⟩

end MonopoleEquations
