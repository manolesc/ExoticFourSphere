import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugateSection
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationSignProductSplitting
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {b : Fin s} {cc : V →L[ℝ] V}
  {𝒟 : DeformationPath B} {J : Set ℝ}

omit [FiniteDimensional ℝ V] in
theorem equationFibre_chargeConj_of_scalarSelfDualMap (w w' : OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) (h : w' = orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc w) :
    EquationFibre.chargeConj b cc (WithLp.toLp 2 (w.fst.snd, w.snd)) = WithLp.toLp 2 (w'.fst.snd, w'.snd) := by
  rw [h]; rfl
omit [FiniteDimensional ℝ V] in
theorem conjFactorDifferential_fst_fst_of_scalarSelfDualMap (w w' : OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) (h : w' = orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc w) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b w.fst.fst = w'.fst.fst := by
  rw [h]; rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem conj_projection_eq_projection {κ : TransitionCocycle 𝒜 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V)} {κL : TransitionCocycle 𝒜 (InfinitesimalGaugeAlgebra r s)}
    (pL : κ.smoothSections →ₗ[ℝ] κL.smoothSections) (hp : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst)
    (CL : κL.smoothSections →ₗ[ℝ] κL.smoothSections) (hL : ∀ u a x, (CL u).1 a x = InfinitesimalGaugeAlgebra.conjFactorDifferential b (u.1 a x)) (u v : κ.smoothSections)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc (u.1 a x)) : CL (pL u) = pL v :=
  smoothSections_ext fun a y hy => (hL _ a y).trans
    ((congrArg (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (hp u a y hy)).trans ((conjFactorDifferential_fst_fst_of_scalarSelfDualMap _ _ (h a y hy)).trans (hp v a y hy).symm))

set_option maxHeartbeats 800000 in
theorem relativeSign_conjugate_realization_eq_one (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) (hA : OrientationActionSignEqRelativeSign) (hI : IndexCalculus) (hE : ContinuousExtensionProperties) (hEP : SplittingExtendsToCompletedLevel)
    (hS : OrientationSignWellDefined) (hCX : ExistsCoordinateScale) (hD : CoordinateScaleDifferentialBounds) (hK : BundleCocyclesOrthogonal) (hGV : ScaledSystemValid) (hGF : DeformationOperatorSplitting)
    (hGD : GeometricSystemCorrespondence) (hVal : LevelCompletionExtendsSmoothData) (hFr : LevelCompletionFiniteIndex) (hCP : BundlePairAxioms) (hDR : ExistsOperatorsWithSymbols)
    (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ) (hpos : (𝒟.metric t).ConjPreservesOrientation b cc)
    (CX : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (hX : ∀ u a x, (CX u).1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc (u.1 a x))
    (CY : B.equationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections) (hY : ∀ u a x, (CY u).1 a x = EquationFibre.chargeConj b cc (u.1 a x))
    (CL : B.adjointCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (hL : ∀ u a x, (CL u).1 a x = InfinitesimalGaugeAlgebra.conjFactorDifferential b (u.1 a x))
    (α : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) ≃L[ℝ] ℛ.scaledSystem.configScale.CompletedLevel (7 + 1))
    (hα : ∀ u, α (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (CX u))
    (β : ℛ.scaledSystem.equationScale.CompletedLevel 7 ≃L[ℝ] ℛ.scaledSystem.equationScale.CompletedLevel 7) (hβ : ∀ u, β (ℛ.scaledSystem.equationScale.toCompletedLevel 7 u) = ℛ.scaledSystem.equationScale.toCompletedLevel 7 (CY u))
    (γ : ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7 ≃L[ℝ] ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7) (hγ : ∀ u, γ (ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7 u) = ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7 (CL u))
    (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) (hx : (t, x) ∈ ℛ.gaugeSystem.domain) :
    relativeSign (ℛ.referenceOperator t) (conjugate α ((β.prodCongr γ).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (ℛ.referenceOperator t)) = 1 := by
  have hV : ℛ.scaledSystem.IsAdmissible := hGV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  obtain ⟨-, -, -, -, -, hDF, hδ⟩ :=
    (hVal _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2.2.2.2 t 0
  have hfr := (hFr _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).1 t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) 0)
  obtain ⟨-, T, Ts, pL, pY, iL, iY, hT, -, -, hdef, hpLT, hpYT, -, hdpL, hdpY, hdiL, hdiY, -, hpw,
    hsplit, hpiL, hpiY⟩ := hGF X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t 0
  obtain ⟨-, vY, vL, -⟩ := hK X 𝒜 r s V P hP B
  have hrep := ((hDR X 𝒜 r s V P B (𝒟.metric t) hP).1 (𝒟.coupling t) _
    ((hGD X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).1 0)).2 T hdef
  have hori := ℛ.isOrientedIndexZero.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t x hx
  refine relativeSign_conjugate_eq_one_of_sign hC hR hA hI hE hEP hS hCX hD (𝒟.metric t).frameGeometry B.configCocycle ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle)
    B.equationCocycle B.adjointCocycle vY vL B.deformationPair.symbol B.deformationPair.adjointSymbol (hCP X 𝒜 r s V P B (𝒟.metric t) hP).2.1
    (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc) (orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc) hpos.1 7 (hpos.2 7)
    ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.scaledSystem.infinitesimalScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm ℛ.isGeometric.infinitesimalScale_isEquivalent T hT hrep pL pY iL iY hdpL hdpY hdiL hdiY
    hsplit hpiL hpiY α β γ (fun u v h => ?_) (fun u v h => ⟨?_, ?_⟩) (ℛ.gaugeSystem.deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) 0))
    (ℛ.gaugeSystem.deformationOperator t x) ?_ hfr.1 (hfr.2 x) (ℛ.referenceOperator t) hori.1 hori.2
  · exact (hα u).trans (congrArg _ (smoothSections_ext fun a y hy => (hX u a y).trans (h a y hy).symm))
  · exact (hβ _).trans (congrArg _ (smoothSections_ext fun a y hy => (hY _ a y).trans
      ((congrArg (EquationFibre.chargeConj b cc) (hpw u a y hy).2).trans ((equationFibre_chargeConj_of_scalarSelfDualMap _ _ (h a y hy)).trans (hpw v a y hy).2.symm))))
  · exact (hγ _).trans (congrArg (ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7) (conj_projection_eq_projection pL (fun w a y hy => (hpw w a y hy).1) CL hL u v h))
  · rw [hpLT, hpYT]
    exact congrArg₂ ContinuousLinearMap.prod hDF hδ

end RealStructureConjugation
end MonopoleEquations
