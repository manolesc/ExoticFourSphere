import MonopoleEquations.SectionSpacesAndFibreAlgebras.NegatedOperatorRegularity
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OperatorSymbolsAlongPath
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointCoefficients
open OperatorCoefficientsAlongPath

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def symbolCoeff (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] V) →L[ℝ] V :=
  -∑ i, P.adjointSymbol i ∘L ContinuousLinearMap.apply ℝ V (e.basisVector i x)

def zerothOrderCoeff (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : V →L[ℝ] V :=
  -∑ i, P.adjointSymbol i ∘L P.negativeSpinorConnection e A x i

def connectionActionCoeff (P : QuaternionicRepresentation r s V) : ConfigurationFibre r s V →L[ℝ] V →L[ℝ] V :=
  -∑ i, ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i) ∘L P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V

theorem chiralOperatorAdjoint_eq_firstOrderOp (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e A ψ x = firstOrderOp (symbolCoeff P e) (zerothOrderCoeff P e A) ψ x := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, symbolCoeff, zerothOrderCoeff, Frame.directionalDeriv, Finset.sum_add_distrib]
  abel

theorem couplingCoeff_apply (P : QuaternionicRepresentation r s V) (u : ConfigurationFibre r s V) (v : V) :
    connectionActionCoeff P u v = -∑ i, P.adjointSymbol i (P.infinitesimalAction (u.fst i) v) := by
  simp [connectionActionCoeff, piLpProj, orthogonalSumFst]

theorem neg_chiralOperatorAdjoint_eq_sum (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    -P.chiralOperatorAdjoint e A ψ x = ∑ i, P.adjointSymbol i (e.directionalDeriv i ψ x) + (-zerothOrderCoeff P e A x) (ψ x) := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, zerothOrderCoeff, Finset.sum_add_distrib]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : Set RealFourSpace} {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible) {Ap : ℝ → GaugePotential r s}
  (hA : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2) (univ ×ˢ U))
include he

theorem contDiffOn_firstOrderCoeff (P : QuaternionicRepresentation r s V) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => symbolCoeff P (e z.1) z.2) (univ ×ˢ U) := by
  unfold symbolCoeff
  exact (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i))).neg

include hU hinv hA in
theorem contDiffOn_zerothOrderCoeff (P : QuaternionicRepresentation r s V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => zerothOrderCoeff P (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  unfold zerothOrderCoeff
  exact (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_negativeSpinorConnection hU he hinv hA P i)).neg
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem isBoundedBilinear_of_pointwise (h : CoordinateScaleBilinearBounds) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (c : IsEquivalentToCoordinateNorm σ) (c' : IsEquivalentToCoordinateNorm σ')
    (c'' : IsEquivalentToCoordinateNorm σ'') (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (β : W →L[ℝ] W' →L[ℝ] W'')
    (hQ : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Q u v).1 a x = β (u.1 a x) (v.1 a x)) : σ.IsTameBilinear σ' σ'' Q :=
  h X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' c c' c'' Q ⟨fun _ _ => β, fun _ => contDiffOn_const, hQ⟩

theorem isBoundedLinear_of_pointwise (h : CoordinateScaleDifferentialBounds) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (c : IsEquivalentToCoordinateNorm σ) (c' : IsEquivalentToCoordinateNorm σ') (T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (β : W →L[ℝ] W')
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = β (u.1 a x)) (k : ℕ) : σ.IsBoundedLinear σ' k k T :=
  (h X 𝒜 W κ hκ W' κ' hκ' σ σ' c c' T k).2.1 ⟨fun _ _ => β, fun _ => contDiffOn_const, hT⟩

theorem smoothFirstOrderPath_of_contDiffOn (h1 : ContDiffFamilyDifferentialOperator) (h2 : CoordinateScaleDifferentialBounds) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (P : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')) (B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W'))
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hB : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hR : ∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) : σ.IsSmoothFirstOrderPath σ' P := by
  have hD : ∀ t, IsFirstOrderDiffOp (P t) := fun t =>
    ⟨A t, B t, fun a => contDiffOn_slice (hA a) t, fun a => contDiffOn_slice (hB a) t, hR t⟩
  exact fun k => ⟨fun t => (h2 X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' (P t) k).1 (hD t),
    (h1 X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' P A B hA hB hR k).1⟩
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {Θ : B.SectionThickening p.numWords}

theorem thickeningOperator_valid (h1 : ContDiffFamilyDifferentialOperator) (h2 : CoordinateScaleDifferentialBounds) (h3 : CoordinateScaleBilinearBounds) (hX : B.configCocycle.IsOrthogonalCocycle) (hMv : B.negativeActionCocycle.IsOrthogonalCocycle)
    (hPv : B.positiveActionCocycle.IsOrthogonalCocycle) {σX : InnerProductScale B.configCocycle.smoothSections} (cX : IsEquivalentToCoordinateNorm σX) (hT : 𝒟.IsGeometricThickening p Θ) :
    Θ.operator.IsAdmissible σX Θ.sectionScale Θ.targetScale := by
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (𝒜.chart a).open_target
  have he : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒟.metric z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric
  have hinv : ∀ a t, ∀ x ∈ 𝒜.chartTarget a, ((𝒟.metric t).frame a x).IsInvertible := fun a t => ((𝒟.metric t).frame_isSmoothOn a).isInvertible
  have hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒟.referencePotential z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.contDiffOn_referencePotential
  refine ⟨smoothFirstOrderPath_of_contDiffOn h1 h2 hMv hPv hT.isEquivalentToCoordinateNorm_sectionScale hT.isEquivalentToCoordinateNorm_positiveScale Θ.operator.baseOperator
    (fun t a x => symbolCoeff P ((𝒟.metric t).frame a) x) (fun t a x => zerothOrderCoeff P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_firstOrderCoeff (e := fun t => (𝒟.metric t).frame a) (he a) P)
    (fun a => contDiffOn_zerothOrderCoeff (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a) P)
    (fun t ψ a x hx => by rw [hT.baseOperator_apply t ψ a x hx]; exact chiralOperatorAdjoint_eq_firstOrderOp P _ _ _ x), ?_⟩
  exact isBoundedBilinear_of_pointwise h3 hX hMv hPv cX hT.isEquivalentToCoordinateNorm_sectionScale hT.isEquivalentToCoordinateNorm_positiveScale Θ.operator.coupling (connectionActionCoeff P) fun u ψ a x hx => by
    rw [hT.coupling_apply u ψ a x hx, couplingCoeff_apply]

theorem neg_thickeningOperator_hasSymbol (hT : 𝒟.IsGeometricThickening p Θ) (t : ℝ) : IsFirstOrderWithSymbol (𝒟.metric t).frameGeometry P.adjointSymbol (-Θ.operator.baseOperator t) := by
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (𝒜.chart a).open_target
  have he : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒟.metric z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric
  have hinv : ∀ a t, ∀ x ∈ 𝒜.chartTarget a, ((𝒟.metric t).frame a x).IsInvertible := fun a t => ((𝒟.metric t).frame_isSmoothOn a).isInvertible
  have hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒟.referencePotential z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.contDiffOn_referencePotential
  refine ⟨fun a x => -zerothOrderCoeff P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x, fun a => (contDiffOn_slice (contDiffOn_zerothOrderCoeff
    (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a) P) t).neg,
    fun ψ a x hx => ?_⟩
  rw [LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply, hT.baseOperator_apply t ψ a x hx]
  exact neg_chiralOperatorAdjoint_eq_sum P _ _ _ x

theorem thickeningOperator_hasEllipticRegularity (hCPV : BundlePairAxioms) (hCE : OperatorsWithSymbolExist) (hCL : OperatorsWithSymbolElliptic) (hE : ContinuousExtensionProperties) (hP : P.IsQuaternionicUnitary)
    (hT : 𝒟.IsGeometricThickening p Θ) (t : ℝ) : Θ.sectionScale.IsAdmissible ∧ Θ.targetScale.IsAdmissible ∧ InnerProductScale.HasEllipticRegularity Θ.sectionScale Θ.targetScale 1 (Θ.operator.baseOperator t) ∧
      InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) = -B.spinorPair.index (𝒟.metric t).frameGeometry := by
  have hcD := (hCPV X 𝒜 r s V P B (𝒟.metric t) hP).1
  have hadj := (hCE X 𝒜 (𝒟.metric t).frameGeometry V V B.spinorPair hcD).2.1
  have hL := hCL X 𝒜 (𝒟.metric t).frameGeometry V V B.spinorPair.adjoint hadj
  obtain ⟨hi, hell, -⟩ := hL.2 (-Θ.operator.baseOperator t) (neg_thickeningOperator_hasSymbol hT t)
  have hE' := hell Θ.sectionScale Θ.targetScale hT.isEquivalentToCoordinateNorm_sectionScale hT.isEquivalentToCoordinateNorm_positiveScale
  have hh' : InnerProductScale.HasEllipticRegularity Θ.sectionScale Θ.targetScale 1 (Θ.operator.baseOperator t) := hasEllipticRegularity_of_neg hE hE'.hasEllipticRegularity
  refine ⟨hE'.isAdmissible_left, hE'.isAdmissible_right, hh', ?_⟩
  have h1 : B.spinorPair.index (𝒟.metric t).frameGeometry = -B.spinorPair.adjoint.index (𝒟.metric t).frameGeometry := hL.1
  rw [← index_neg]
  refine Eq.trans hi ?_
  rw [h1, neg_neg]
end

end ChiralAdjointCoefficients
end MonopoleEquations
