import MonopoleEquations.RoundFourSphere.ChiralOperatorLinearity
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralOperator
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem familyIntegral_neg (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily ℝ) : G.integral (fun a x => -f a x) = -G.integral f := by
  simp only [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  exact integral_neg _

theorem isElliptic_and_hypoelliptic_chiralOperator [hE : Fact FirstOrderSymmetricIsElliptic] [hI : Fact IntegrationByPartsIdentities] [Fact HasSmoothOperations] [hH : Fact HasEquivariantBundleMaps]
    [hG : Fact GaugeConnectionIdentities] [Fact HasAssociatedBundleCocycles] (hU : ∀ a, 𝒜.chartTarget a = univ) (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (σ : InnerProductScale B.negativeActionCocycle.smoothSections) (σ' : InnerProductScale B.positiveActionCocycle.smoothSections)
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hl : ZerothInnerEqIntegral M.frameGeometry σ) (hl' : ZerothInnerEqIntegral M.frameGeometry σ')
    (Dadj : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections) (hDadj : ∀ u, 𝒜.EqOnTargets (Dadj u).1 fun a => P.chiralOperatorAdjoint (M.frame a) (A a) (u.1 a))
    (D : B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections) (hD : ∀ u, 𝒜.EqOnTargets (D u).1 fun a => P.chiralOperator (M.frame a) (A a) (u.1 a)) :
    σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' Dadj D ∧ InnerProductScale.HasEllipticRegularity σ σ' 1 Dadj := by
  have hB := liftedPrincipalBundle_adjointCocycle_operations B hP
  refine hE.out X 𝒜 V B.negativeActionCocycle hB.negativeActionCocycle_isOrthogonalCocycle V B.positiveActionCocycle hB.positiveActionCocycle_isOrthogonalCocycle M.frameGeometry σ σ' hσ hσ' hl hl' Dadj D
    (isAnticommutingSymbolOp_chiralOperatorAdjoint M hP hA Dadj hDadj) (isAnticommutingSymbolOp_chiralOperator M hP hA D hD) fun u v => ?_
  rw [hl', hl]
  have hibp := (hI.out M.frameGeometry B.positiveActionCocycle (fun a => P.positiveSpinorConnection (M.frame a) (A a)) hB.positiveActionCocycle_isOrthogonalCocycle
    ((compatibleMetric_smoothOperations M hP).positiveSpinorConnection_isMetricConnection hA)).2.2 B.negativeActionCocycle (fun a => P.negativeSpinorConnection (M.frame a) (A a)) P.symbol P.adjointSymbol hB.negativeActionCocycle_isOrthogonalCocycle
    ((compatibleMetric_smoothOperations M hP).negativeSpinorConnection_isMetricConnection hA) (hH.out M B.adjointCocycle hP hB.adjointCocycle_isOrthogonalCocycle).symbol_isConstantBundleMap (fun a => hG.out.hasParallelAnticommutingSymbol _ _ _ hP)
    v.1 u.1 v.2.1 u.2.1
  have e1 : (fun a x => ⟪(Dadj u).1 a x, v.1 a x⟫) = fun a x =>
      -⟪v.1 a x, covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (u.1 a) x⟫ := by
    funext a x
    rw [hDadj u a (by simp [hU])]
    simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, inner_neg_left, real_inner_comm]
  have e2 : (fun a x => ⟪u.1 a x, (D v).1 a x⟫) = fun a x =>
      ⟪covariantFirstOrderOperator (M.frame a) (P.positiveSpinorConnection (M.frame a) (A a)) P.symbol (v.1 a) x, u.1 a x⟫ := by
    funext a x
    rw [hD v a (by simp [hU])]
    simp only [QuaternionicRepresentation.chiralOperator, real_inner_comm]
  rw [e1, e2, familyIntegral_neg]
  exact hibp.symm

theorem isSmoothSection_negSumAdjointSymbolAction [hC : Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    {A a : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (ha : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection a) (u : B.negativeActionCocycle.smoothSections) :
    B.positiveActionCocycle.IsSmoothSection fun b x => negSumAdjointSymbolAction P (a b x) (u.1 b x) := by
  have hA' : M.IsConnection fun b x => A b x + a b x := (compatibleMetric_smoothOperations M hP).isConnection_add_of_isSmoothSection hA ha
  have e : (fun b x => negSumAdjointSymbolAction P (a b x) (u.1 b x)) = fun b x =>
      P.chiralOperatorAdjoint (M.frame b) (fun y => A b y + a b y) (u.1 b) x - P.chiralOperatorAdjoint (M.frame b) (A b) (u.1 b) x := by
    funext b x
    rw [chiralOperatorAdjoint_potential_add, add_sub_cancel_left]
  rw [e]
  exact (hC.out M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_sub ((compatibleMetric_smoothOperations M hP).isSmoothSection_chiralSpinorDeriv hA' u.2.1) ((compatibleMetric_smoothOperations M hP).isSmoothSection_chiralSpinorDeriv hA u.2.1)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {κ' : TransitionCocycle 𝒜 W'}
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''] {κ'' : TransitionCocycle 𝒜 W''}

theorem exists_isTameBilinear_of_pointwise [hM : Fact LocalOperatorsExist] [hC : Fact CoordinateScaleBilinearBounds] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    (Bc : W →L[ℝ] W' →L[ℝ] W'')
    (hsm : ∀ (u : κ.smoothSections) (v : κ'.smoothSections), κ''.IsSmoothSection (fun a x => Bc (u.1 a x) (v.1 a x))) :
    ∃ β : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, IsPointwiseBilinearRepresentedBy β (fun _ _ => Bc) ∧
      ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEquivalentToCoordinateNorm σ'' →
        σ.IsTameBilinear σ' σ'' β := by
  have hMk := hM.out X 𝒜 W' κ' hκ' W'' κ'' hκ''
  have key : ∀ u : κ.smoothSections, ∃ T : κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, ∀ v,
      𝒜.EqOnTargets (T v).1 (fun a x => Bc (u.1 a x) (v.1 a x)) := by
    intro u
    refine hMk.2.2.1 (fun v a x => Bc (u.1 a x) (v a x)) (hsm u) (fun v w a x _ => ?_)
      (fun c v a x _ => ?_)
    · simp [map_add]
    · simp [map_smul]
  choose T hT using key
  have huniq := (hM.out X 𝒜 W'' κ'' hκ'' W'' κ'' hκ'').1
  let β : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections :=
    { toFun := T
      map_add' := fun u u' => by
        refine LinearMap.ext fun v => huniq (T (u + u') v) ((T u + T u') v) fun a x hx => ?_
        rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hT u v a hx,
          hT u' v a hx, hT (u + u') v a hx]
        simp [map_add]
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => huniq (T (c • u) v) ((c • T u) v) fun a x hx => ?_
        rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
          hT u v a hx, hT (c • u) v a hx]
        simp [map_smul] }
  have hrep : IsPointwiseBilinearRepresentedBy β (fun _ _ => Bc) := fun u v a x hx => hT u v a hx
  refine ⟨β, hrep, fun σ σ' σ'' h h' h'' m j hm hj => ?_⟩
  exact hC.out X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' h h' h'' β
    ⟨fun _ _ => Bc, fun _ => contDiffOn_const, hrep⟩ m j hm hj
end

end ChiralOperator
end MonopoleEquations
