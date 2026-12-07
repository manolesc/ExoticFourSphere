import MonopoleEquations.ProductDecompositionDegree.LinearizationPairing
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations

section
variable {r s s₁ : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem components_mem_unitary_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    star k.1 * k.1 = 1 ∧ star k.2.1 * k.2.1 = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h1 := Unitary.star_mul_self_of_mem hk
  have h2 := Unitary.mul_star_self_of_mem hk
  exact ⟨congrArg Prod.fst h1, congrArg (fun z => z.2.1) h1,
    Unitary.mem_iff.2 ⟨congrArg (fun z => z.2.2) h1, congrArg (fun z => z.2.2) h2⟩⟩

def bilinearMomentMap (P : QuaternionicRepresentation r s W) : W →L[ℝ] W →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ α : GaugeAlgebraBasisIndex r s, ((ContinuousLinearMap.smulRightL ℝ W (InfinitesimalGaugeAlgebra r s)).flip (InfinitesimalGaugeAlgebra.basisVector α)) ∘L
    innerSL ℝ ∘L P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)

theorem bilinearMomentMap_eq_sum_basis (P : QuaternionicRepresentation r s W) (v w : W) :
    bilinearMomentMap P v w = ∑ β, ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v, w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
  simp [bilinearMomentMap, -Fintype.sum_sum_type] <;> rfl

theorem bilinearMomentMap_apply (P : QuaternionicRepresentation r s W) (v w : W) : bilinearMomentMap P v w = P.infinitesimalActionDual v w := by
  rw [bilinearMomentMap_eq_sum_basis]; ext α; rw [GaugeAlgebraCoordinates.sum_smul_basisVector_apply]; rfl

theorem inner_infinitesimalActionDual (P : QuaternionicRepresentation r s W) (v w : W) (η : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, η⟫ = ⟪P.infinitesimalAction η v, w⟫ := by
  rw [← bilinearMomentMap_apply, bilinearMomentMap_eq_sum_basis]
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector η]
  simp only [sum_inner, inner_smul_left, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [real_inner_comm η (InfinitesimalGaugeAlgebra.basisVector β), GaugeAlgebraCoordinates.inner_basisVector, conj_trivial, conj_trivial]; ring

theorem infinitesimalActionDual_equivariant {P : QuaternionicRepresentation r s W} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) {p : ℍ}
    (hp : star p * p = 1) (v w : W) :
    P.infinitesimalActionDual (P.quaternionMul p (P.groupAction g v)) (P.quaternionMul p (P.groupAction g w)) = InfinitesimalGaugeAlgebra.adjointAction g (P.infinitesimalActionDual v w) := by
  refine ext_inner_right ℝ fun η => ?_
  rw [inner_infinitesimalActionDual, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, inner_infinitesimalActionDual, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hP, hP.inner_quaternionMul_quaternionMul,
    (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).1 hp, one_pow, one_mul]
  have e1 : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) η) = η := by
    rw [← GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  have e2 : P.infinitesimalAction η (P.groupAction g v) = P.groupAction g (P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star g) η) v) := by
    have := congrArg (fun L => L v) (hP.groupAction_mul_infinitesimalAction hg (InfinitesimalGaugeAlgebra.adjointAction (star g) η))
    simp only [ContinuousLinearMap.mul_apply, e1] at this
    exact this.symm
  rw [e2, hP.inner_groupAction_groupAction hg]

def negRestrictBilinearMomentMap (Q : QuaternionicRepresentation r s W) (σ : Fin s₁ → Fin s) : W →L[ℝ] W →L[ℝ] InfinitesimalGaugeAlgebra r s₁ :=
  -((ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s₁) (InfinitesimalGaugeAlgebra.restrict σ)) ∘L bilinearMomentMap Q)
theorem negRestrictBilinearMomentMap_eq (Q : QuaternionicRepresentation r s W) (σ : Fin s₁ → Fin s) :
    (fun v w => negRestrictBilinearMomentMap Q σ v w) = fun u v => -InfinitesimalGaugeAlgebra.restrict σ (Q.infinitesimalActionDual u v) := by
  funext v w; simp [negRestrictBilinearMomentMap, bilinearMomentMap_apply]
def negCircleCoordBilinearMomentMap (Q : QuaternionicRepresentation r s W) (b₀ : Fin s) : W →L[ℝ] W →L[ℝ] ℝ :=
  -((ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) ℝ (InfinitesimalGaugeAlgebra.circleFactorCoord b₀)) ∘L bilinearMomentMap Q)
theorem negCircleCoordBilinearMomentMap_eq (Q : QuaternionicRepresentation r s W) (b₀ : Fin s) :
    (fun v w => negCircleCoordBilinearMomentMap Q b₀ v w) = fun u v => -InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (Q.infinitesimalActionDual u v) := by
  funext v w; simp [negCircleCoordBilinearMomentMap, bilinearMomentMap_apply]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {W V₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]

theorem negRestrictBilinearMomentMap_cocycle_comm {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) {P₁ : QuaternionicRepresentation r s₁ V₁} (BQ : LiftedPrincipalBundle Q 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜)
    (σ : Fin s₁ → Fin s) (hk : ∀ a b x, B₁.liftedTransition a b x = SpinGaugeMonoid.restrict σ (BQ.liftedTransition a b x))
    (hres : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ)) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, negRestrictBilinearMomentMap Q σ (BQ.positiveActionCocycle a b x v) (BQ.positiveActionCocycle a b x w) = B₁.adjointCocycle a b x (negRestrictBilinearMomentMap Q σ v w) := by
  intro a b x hx v w
  obtain ⟨hp, -, hg⟩ := components_mem_unitary_of_mem_unitary (BQ.liftedTransition_mem_unitary a b x hx)
  have e := congrFun (congrFun (negRestrictBilinearMomentMap_eq Q σ) (BQ.positiveActionCocycle a b x v)) (BQ.positiveActionCocycle a b x w)
  have e' := congrFun (congrFun (negRestrictBilinearMomentMap_eq Q σ) v) w
  rw [e, e']
  change -InfinitesimalGaugeAlgebra.restrict σ (Q.infinitesimalActionDual (Q.quaternionMul _ (Q.groupAction _ v)) (Q.quaternionMul _ (Q.groupAction _ w))) = InfinitesimalGaugeAlgebra.adjointAction (B₁.liftedTransition a b x).2.2 _
  rw [infinitesimalActionDual_equivariant hQ hg hp, hres _ hg, hk, map_neg]; rfl

theorem negCircleCoordBilinearMomentMap_cocycle_comm {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) (BQ : LiftedPrincipalBundle Q 𝒜) (b₀ : Fin s)
    (hco : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, negCircleCoordBilinearMomentMap Q b₀ (BQ.positiveActionCocycle a b x v) (BQ.positiveActionCocycle a b x w) =
      TransitionCocycle.trivial 𝒜 ℝ a b x (negCircleCoordBilinearMomentMap Q b₀ v w) := by
  intro a b x hx v w
  obtain ⟨hp, -, hg⟩ := components_mem_unitary_of_mem_unitary (BQ.liftedTransition_mem_unitary a b x hx)
  have e := congrFun (congrFun (negCircleCoordBilinearMomentMap_eq Q b₀) (BQ.positiveActionCocycle a b x v)) (BQ.positiveActionCocycle a b x w)
  have e' := congrFun (congrFun (negCircleCoordBilinearMomentMap_eq Q b₀) v) w
  rw [e, e']
  change -InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (Q.infinitesimalActionDual (Q.quaternionMul _ (Q.groupAction _ v)) (Q.quaternionMul _ (Q.groupAction _ w))) = (1 : ℝ →L[ℝ] ℝ) _
  rw [infinitesimalActionDual_equivariant hQ hg hp, hco _ hg, ContinuousLinearMap.one_apply]
end
end MonopoleEquations.LinearizedDeformationComplex
