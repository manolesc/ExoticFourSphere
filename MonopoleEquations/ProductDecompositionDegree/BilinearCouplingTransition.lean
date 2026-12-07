import MonopoleEquations.ProductDecompositionDegree.MomentMapBilinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V W V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]

theorem neg_restrict_momentMapBilinear_cocycle_eq {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} {BQ : LiftedPrincipalBundle Q 𝒜} (σ : Fin s₁ → Fin s)
    (hres : IsRestriction σ B B₁) (hk : BQ.liftedTransition = B.liftedTransition)
    (hAd : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ)) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w,
      (ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s₁) (-InfinitesimalGaugeAlgebra.restrict σ) ∘L momentMapBilinear Q) (BQ.positiveActionCocycle a b x v)
        (BQ.positiveActionCocycle a b x w) =
      B₁.adjointCocycle a b x ((ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s₁) (-InfinitesimalGaugeAlgebra.restrict σ) ∘L momentMapBilinear Q) v w) := by
  intro a b x hx v w
  obtain ⟨h1, -, h3⟩ := components_unitary_of_mem_unitary (BQ.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, momentMapBilinear_apply,
    ContinuousLinearMap.neg_apply, map_neg]
  change -InfinitesimalGaugeAlgebra.restrict σ (Q.infinitesimalActionDual (Q.quaternionMul _ (Q.groupAction _ v)) (Q.quaternionMul _ (Q.groupAction _ w))) =
    -InfinitesimalGaugeAlgebra.adjointAction (B₁.liftedTransition a b x).2.2 (InfinitesimalGaugeAlgebra.restrict σ (Q.infinitesimalActionDual v w))
  rw [infinitesimalActionDual_equivariant hQ h3 h1, hAd _ h3, hres a b x, hk]; rfl

theorem neg_circleFactorCoord_momentMapBilinear_cocycle_eq {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) {BQ : LiftedPrincipalBundle Q 𝒜} (b₀ : Fin s)
    (hco : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w,
      (ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) ℝ (-InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ∘L momentMapBilinear Q) (BQ.positiveActionCocycle a b x v)
        (BQ.positiveActionCocycle a b x w) =
      TransitionCocycle.trivial 𝒜 ℝ a b x ((ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) ℝ (-InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ∘L momentMapBilinear Q) v w) := by
  intro a b x hx v w
  obtain ⟨h1, -, h3⟩ := components_unitary_of_mem_unitary (BQ.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, momentMapBilinear_apply,
    ContinuousLinearMap.neg_apply, map_neg]
  change -InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (Q.infinitesimalActionDual (Q.quaternionMul _ (Q.groupAction _ v)) (Q.quaternionMul _ (Q.groupAction _ w))) = -InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (Q.infinitesimalActionDual v w)
  rw [infinitesimalActionDual_equivariant hQ h3 h1, hco _ h3]

def symbolInfinitesimalPairing (Q : QuaternionicRepresentation r s W) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ConfigurationFibre r s V →L[ℝ] W →L[ℝ] W :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ W W W (Q.symbol i)) ∘L Q.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i ∘L
    orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V

theorem bilinearCoupling_apply (Q : QuaternionicRepresentation r s W) (u : ConfigurationFibre r s V) (v : W) :
    symbolInfinitesimalPairing Q V u v = ∑ i, Q.symbol i (Q.infinitesimalAction (u.fst i) v) := by
  simp [symbolInfinitesimalPairing]; rfl

theorem bilinearCoupling_transition_comm {P : QuaternionicRepresentation r s V} {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} {BQ : LiftedPrincipalBundle Q 𝒜}
    (MQ : CompatibleMetric BQ) (hk : BQ.liftedTransition = B.liftedTransition) (hγ : (BQ.positiveActionCocycle.cotangentTensor MQ.frameGeometry).IsConstantBundleMap BQ.negativeActionCocycle (principalSymbol Q.symbol)) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ u v, symbolInfinitesimalPairing Q V (B.configCocycle a b x u) (BQ.positiveActionCocycle a b x v) = BQ.negativeActionCocycle a b x (symbolInfinitesimalPairing Q V u v) := by
  intro a b x hx u v
  obtain ⟨h1, -, h3⟩ := components_unitary_of_mem_unitary (BQ.liftedTransition_mem_unitary a b x hx)
  have hR : ∀ (u : ConfigurationFibre r s V) (v : W), symbolInfinitesimalPairing Q V u v = principalSymbol Q.symbol (WithLp.toLp 2 fun i => Q.infinitesimalAction (u.fst i) v) := by
    intro u v; rw [bilinearCoupling_apply]; simp [principalSymbol]
  rw [hR, hR]
  have e := congrArg (fun L => L (WithLp.toLp 2 fun i => Q.infinitesimalAction (u.fst i) v)) (hγ a b x hx)
  simp only [ContinuousLinearMap.comp_apply] at e
  rw [e]; congr 1
  ext i
  rw [hk] at h3 h1
  change Q.infinitesimalAction ((B.configCocycle a b x u).fst i) (BQ.positiveActionCocycle a b x v) =
    pullbackTensorMap (SpinGaugeMonoid.frameChange (BQ.liftedTransition a b) x) (BQ.positiveActionCocycle a b x) (WithLp.toLp 2 fun i => Q.infinitesimalAction (u.fst i) v) i
  have hf : (B.configCocycle a b x u).fst = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2) u.fst := rfl
  rw [hf, hk]
  simp only [pullbackTensorMap, piLpCLM_apply,
    ContinuousLinearMap.comp_apply, piLpProj_apply, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change Q.infinitesimalAction _ (Q.quaternionMul _ (Q.groupAction _ v)) = Q.quaternionMul _ (Q.groupAction _ (Q.infinitesimalAction _ v))
  rw [QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hQ]; congr 1
  have := congrArg (fun L => L v) (hQ.groupAction_mul_infinitesimalAction h3 (u.fst j)); rw [hk]; exact this.symm
end
end MonopoleEquations.CompatibleDataExistence
