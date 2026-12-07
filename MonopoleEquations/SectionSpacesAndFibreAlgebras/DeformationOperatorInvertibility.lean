import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedDeformationOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {J : Set ℝ}

theorem exists_gaugeFixedScale_prodEquiv [Fact DeformationOperatorSplitting] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact SplittingExtendsToCompletedLevel] [Fact BundleCocyclesOrthogonal]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ) (u0 : B.configCocycle.smoothSections) :
    ∃ (σW : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
      (e : σW.CompletedLevel 7 ≃L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7)), IsEquivalentToCoordinateNorm σW ∧
      (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
        (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd)) ∧
      σW.IsBoundedLinear ℛ.scaledSystem.equationScale 7 7 pY ∧ σW.IsBoundedLinear ℛ.scaledSystem.infinitesimalScale 7 7 pL ∧
      ∀ x, e x = (σW.continuousExtension ℛ.scaledSystem.equationScale 7 7 pY x, σW.continuousExtension ℛ.scaledSystem.infinitesimalScale 7 7 pL x) := by
  have hGF := exists_deformationOperator_adjoint_splitting hP ℛ.scaledSystem ℛ.isGeometric t u0
  have hWv : B.gaugeFixedEquationCocycle.IsOrthogonalCocycle := hGF.1
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hCo := (Fact.out : ExistsCoordinateScale) X 𝒜 (GaugeFixedEquationFibre r s V) B.gaugeFixedEquationCocycle hWv
  have hg := hCo.1 (𝒟.metric t).frameGeometry
  refine hg.elim fun σW hco => ?_
  refine hGF.2.elim fun Tf h1 => h1.elim fun Ts h2 => h2.elim fun pL h3 => h3.elim fun pY h4 =>
    h4.elim fun iL h5 => h5.elim fun iY h => ?_
  have hD := (Fact.out : CoordinateScaleDifferentialBounds)
  have hbY : σW.IsBoundedLinear ℛ.scaledSystem.equationScale 7 7 pY :=
    (hD X 𝒜 (GaugeFixedEquationFibre r s V) B.gaugeFixedEquationCocycle hWv (EquationFibre r s V) B.equationCocycle hK.2.1 σW ℛ.scaledSystem.equationScale hco.1 ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm pY 7).2.1
      h.2.2.2.2.2.2.2.2.1
  have hbL : σW.IsBoundedLinear ℛ.scaledSystem.infinitesimalScale 7 7 pL :=
    (hD X 𝒜 (GaugeFixedEquationFibre r s V) B.gaugeFixedEquationCocycle hWv (InfinitesimalGaugeAlgebra r s) B.adjointCocycle hK.2.2.1 σW ℛ.scaledSystem.infinitesimalScale hco.1 ℛ.isGeometric.infinitesimalScale_isEquivalent pL 7).2.1
      h.2.2.2.2.2.2.2.1
  have hbiL : ℛ.scaledSystem.infinitesimalScale.IsBoundedLinear σW 7 7 iL :=
    (hD X 𝒜 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle hK.2.2.1 (GaugeFixedEquationFibre r s V) B.gaugeFixedEquationCocycle hWv ℛ.scaledSystem.infinitesimalScale σW ℛ.isGeometric.infinitesimalScale_isEquivalent hco.1 iL 7).2.1
      h.2.2.2.2.2.2.2.2.2.1
  have hbiY : ℛ.scaledSystem.equationScale.IsBoundedLinear σW 7 7 iY :=
    (hD X 𝒜 (EquationFibre r s V) B.equationCocycle hK.2.1 (GaugeFixedEquationFibre r s V) B.gaugeFixedEquationCocycle hWv ℛ.scaledSystem.equationScale σW ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm hco.1 iY 7).2.1
      h.2.2.2.2.2.2.2.2.2.2.1
  have hsp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLi := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYi := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEP := (Fact.out : SplittingExtendsToCompletedLevel) B.gaugeFixedEquationCocycle.smoothSections σW B.equationCocycle.smoothSections ℛ.scaledSystem.equationScale B.adjointCocycle.smoothSections ℛ.scaledSystem.infinitesimalScale 7 pY pL iY iL
    hbY hbL hbiY hbiL (fun w => by rw [add_comm]; exact hsp w) (fun y => (hYi y).1)
    (fun ξ => (hLi ξ).1) (fun ξ => (hLi ξ).2) (fun y => (hYi y).2)
  exact hEP.elim fun e he => ⟨σW, pL, pY, e, hco.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, hbY, hbL, he.1⟩

theorem exists_isDeformationOperator_regular_iff_isInvertible [Fact SmoothCompositionDifferentiable] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties] [Fact DeformationOperatorSplitting]
    [Fact DeformationOperatorProperties] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact HypoellipticConsequences] [Fact GeometricSystemCorrespondence]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
    (u : B.configCocycle.smoothSections) (σW : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (hco : IsEquivalentToCoordinateNorm σW) (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections)
    (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hpt : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
      (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd))
    (hbY : σW.IsBoundedLinear ℛ.scaledSystem.equationScale 7 7 pY) (hbL : σW.IsBoundedLinear ℛ.scaledSystem.infinitesimalScale 7 7 pL)
    (e : σW.CompletedLevel 7 ≃L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7))
    (he : ∀ x, e x = (σW.continuousExtension ℛ.scaledSystem.equationScale 7 7 pY x, σW.continuousExtension ℛ.scaledSystem.infinitesimalScale 7 7 pL x)) :
    ∃ TN : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections, (𝒟.metric t).IsDeformationOperator (𝒟.coupling t) (N t) (𝒟.configuration t u.1) TN ∧
      (ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) =
        (e : σW.CompletedLevel 7 →L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7)) ∘L ℛ.scaledSystem.configScale.continuousExtension σW (7 + 1) 7 TN ∧
      ((𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u.1) ↔ (ℛ.scaledSystem.configScale.continuousExtension σW (7 + 1) 7 TN).IsInvertible) := by
  have hcfg : (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1) :=
    ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).1 u
  have hRT := (Fact.out : DeformationOperatorProperties) X 𝒜 r s V P hP B (𝒟.metric t) (𝒟.coupling t) (N t) (isEquivariantPointwisePerturbation_const hN t)
    (𝒟.configuration t u.1) hcfg
  refine hRT.1.elim fun TN hTN => ?_
  have hD := (hRT.2.2.1 TN hTN).1
  have hCP := ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B (𝒟.metric t) hP).2.1
  have hEll := (((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 (𝒟.metric t).frameGeometry _ _ B.deformationPair hCP).2 TN hD).2.1 ℛ.scaledSystem.configScale σW
    ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm hco
  have hHS := (Fact.out : HypoellipticConsequences) B.configCocycle.smoothSections ℛ.scaledSystem.configScale B.gaugeFixedEquationCocycle.smoothSections σW 1 TN hEll.isAdmissible_left hEll.isAdmissible_right hEll.hasEllipticRegularity
  refine ⟨TN, hTN, perturbedSystem_deformationOperator_eq hP ℛ hN t u σW pL pY hpt hbY hbL e he TN hTN, ?_⟩
  refine Iff.trans ?_ (hHS.2.2.2.1 7).symm
  exact ⟨fun hr => hr.elim fun T hT => (hRT.2.1 T TN hT.1 hTN) ▸ hT.2, fun hb => ⟨TN, hTN, hb⟩⟩

end RealizationDegreeSign
end MonopoleEquations
