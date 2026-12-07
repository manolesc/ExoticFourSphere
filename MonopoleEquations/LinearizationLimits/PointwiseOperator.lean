import MonopoleEquations.LinearizationLimits.PointwiseContinuousMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothSection_linearMap_apply {L : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)} (hL : 𝒜.IsSmooth L)
    (heq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, L a x (deformationDomainTransition P (B.liftedTransition a b x) v) = deformationDomainTransition P (B.liftedTransition a b x) (L b (𝒜.transition a b x) v))
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) : B.positiveFieldCocycle.IsSmoothSection fun a x => L a x (u a x) := by
  refine ⟨fun a => (hL a).clm_apply (hu.1 a), fun a b x hx => ?_⟩
  show L a x (u a x) = B.positiveFieldCocycle a b x (L b _ (u b _))
  rw [hu.2 a b x hx, positiveFieldCocycle_eq_deformationDomainTransition, positiveFieldCocycle_eq_deformationDomainTransition, heq a b x hx]

theorem isSmoothSection_bilinearMap_apply (Q : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (heq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ u v, Q (deformationDomainTransition P (B.liftedTransition a b x) u) (deformationDomainTransition P (B.liftedTransition a b x) v) = deformationDomainTransition P (B.liftedTransition a b x) (Q u v))
    {u v : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) (hv : B.positiveFieldCocycle.IsSmoothSection v) :
    B.positiveFieldCocycle.IsSmoothSection fun a x => Q (u a x) (v a x) := by
  refine ⟨fun a => (contDiffOn_const.clm_apply (hu.1 a)).clm_apply (hv.1 a), fun a b x hx => ?_⟩
  show Q (u a x) (v a x) = B.positiveFieldCocycle a b x (Q (u b _) (v b _))
  rw [hu.2 a b x hx, hv.2 a b x hx, positiveFieldCocycle_eq_deformationDomainTransition, positiveFieldCocycle_eq_deformationDomainTransition, positiveFieldCocycle_eq_deformationDomainTransition, heq a b x hx]

theorem exists_forall_le_of_continuous [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (hA : AtlasPropertiesHold) {f : 𝒜.LocalFamily ℝ}
    (hf : 𝒜.IsContinuous f) : ∃ C, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image ((hA 𝒜).continuous_globalize hf)).bddAbove
  refine ⟨C, fun a x hx => ?_⟩
  rw [← (hA 𝒜).globalize_chart_symm hf.1 a x hx]
  exact hC ⟨_, Set.mem_univ _, rfl⟩

def pointwiseOperator (P : QuaternionicRepresentation r s V) : LinearBundleMap 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
  | .smulByFunction f => fun a x => f ((𝒜.chart a).symm x) • (1 : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
  | .imaginaryQuaternionMul ϖ => fun a x => selfDualQuaternionMultiplication P (ϖ a x)
  | .selfDualToScalar ϖ => fun a x => selfDualScalarAction (r := r) (s := s) (V := V) (ϖ a x)
  | .scalarToSelfDual ϖ => fun a x => selfDualGaugeComponentAction (r := r) (s := s) (V := V) (ϖ a x)
  | .couplingScale c => fun _ _ => couplingScalingMap (V := V) c
  | .blockProjection π => fun _ _ => blockMapCLM (r := r) (s := s) π

theorem pointwiseOperator_apply (o : LinearBundleMap 𝒜 r s V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (u : DeformationDomainFiber r s V) :
    pointwiseOperator P o a x u = o.apply P a x u := by
  cases o <;> first | rfl | simp [pointwiseOperator, LinearBundleMap.apply]

theorem selfDualTensorMap_one_one (w : SelfDualTensor ℝ) : selfDualTensorMap 1 (1 : ℝ →L[ℝ] ℝ) w = w := by
  ext i; simp [selfDualTensorMap_apply, conjImMatrix, imCoords, imaginaryUnits]
  fin_cases i <;> simp [Fin.sum_univ_three, quaternionMk]

end DeformationDomainOperators
end MonopoleEquations
