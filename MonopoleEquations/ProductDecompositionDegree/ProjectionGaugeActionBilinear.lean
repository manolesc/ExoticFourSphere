import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumMapBilinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

set_option maxHeartbeats 1600000 in
theorem bilin_projection_gaugeAction_self_eq [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) (hP : P.IsQuaternionicUnitary) {J : Set ℝ}
    {Γ : Type} [Group Γ] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) Γ)
    (val : Γ → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (π₁ : V →L[ℝ] V)
    (hπ : ∀ h v, π₁ (P.groupAction h v) = P.groupAction h (π₁ v)) (G : OrthonormalFrameMetric 𝒜)
    (ip₁ : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] ℝ) (hip : ExtendsScaledL2Inner G 𝒮.configScale (7 + 1) (7 + 1) 1 ip₁)
    (p : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1))
    (hp : ExtendsFibreMap 𝒮.configScale 𝒮.configScale (7 + 1) (7 + 1) (orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π₁) p)
    (t : ℝ) (γ : Γ) (y : 𝒮.configScale.CompletedLevel (7 + 1)) :
    ip₁ (p (𝒢.action t γ y)) (p (𝒢.action t γ y)) = ip₁ (p y) (p y) := by
  have hB1 := (hV.configRep_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).1
  have hB2 : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) := (hV.smoothFirstOrder_covariantDeriv (7 + 1)).1 t
  have hB3 := (hV.derivCoupling_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).2
  have hact := (hR.action_eq t γ y).trans (congrArg (· + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) (val γ)) (val γ)) (hR.configurationAction_eq γ y))
  refine (congrArg (fun z => ip₁ (p z) (p z)) hact).trans ?_
  refine invariant_affineAction_of_range_eq_closure (𝒮.algebraScale.toCompletedLevel (7 + 2)) (𝒮.configScale.toCompletedLevel (7 + 1)) (denseRange_toCompletedLevel _ _) 𝒮.gaugeGroup val hR.range_eq_closure
    (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep) (𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t))
    (𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling) (fun z => ip₁ (p z) (p z))
    ((ip₁.continuous.comp p.continuous).clm_apply p.continuous) ?_ γ y
  intro w hw u
  have e1 := extendBilinear_apply_toCompletedLevel 𝒮.algebraScale 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep hB1 w u
  have e2 := extend_apply_toCompletedLevel 𝒮.algebraScale 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) hB2 w
  have e3 := extendBilinear_apply_toCompletedLevel 𝒮.formScale 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling hB3 (𝒮.covDeriv t w) w
  have e4 := (congrArg₂ (· + ·) e1 ((congrArg (fun τ => 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling τ
    (𝒮.algebraScale.toCompletedLevel (7 + 2) w)) e2).trans e3)).trans (map_add (𝒮.configScale.toCompletedLevel (7 + 1)) _ _).symm
  exact (congrArg (fun z => ip₁ (p z) (p z)) e4).trans
    (bilin_self_eq_of_forall_inner_self_eq 𝒮.configScale G (7 + 1) ip₁ hip _ p hp (𝒮.gaugeAction t w u) u (inner_orthogonalSumMap_act_self_eq geo hP π₁ hπ t w hw u))

end
end PassiveActionComplexLinearity
end MonopoleEquations
