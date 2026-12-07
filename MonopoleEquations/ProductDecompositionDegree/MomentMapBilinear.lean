import MonopoleEquations.ProductDecompositionDegree.CompatibleDataExtensions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

section
variable {r s s₁ : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem components_unitary_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    star k.1 * k.1 = 1 ∧ star k.2.1 * k.2.1 = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h1 := Unitary.star_mul_self_of_mem hk
  have h2 := Unitary.mul_star_self_of_mem hk
  exact ⟨congrArg Prod.fst h1, congrArg (fun z => z.2.1) h1,
    Unitary.mem_iff.2 ⟨congrArg (fun z => z.2.2) h1, congrArg (fun z => z.2.2) h2⟩⟩

def momentMapBilinear (P : QuaternionicRepresentation r s V) : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ α : GaugeAlgebraBasisIndex r s, ((ContinuousLinearMap.smulRightL ℝ V (InfinitesimalGaugeAlgebra r s)).flip (InfinitesimalGaugeAlgebra.basisVector α)) ∘L
    innerSL ℝ ∘L P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)

theorem momentMapBilinear_eq_sum_basisVector (P : QuaternionicRepresentation r s V) (v w : V) :
    momentMapBilinear P v w = ∑ β, ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v, w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
  simp [momentMapBilinear, -Fintype.sum_sum_type]; rfl

theorem momentMapBilinear_apply (P : QuaternionicRepresentation r s V) (v w : V) : momentMapBilinear P v w = P.infinitesimalActionDual v w := by
  rw [momentMapBilinear_eq_sum_basisVector]; ext α; rw [GaugeAlgebraCoordinates.sum_smul_basisVector_apply]; rfl

theorem inner_infinitesimalActionDual (P : QuaternionicRepresentation r s V) (v w : V) (η : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, η⟫ = ⟪P.infinitesimalAction η v, w⟫ := by
  rw [← momentMapBilinear_apply, momentMapBilinear_eq_sum_basisVector]
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector η]
  simp only [sum_inner, inner_smul_left, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [real_inner_comm η (InfinitesimalGaugeAlgebra.basisVector β), GaugeAlgebraCoordinates.inner_basisVector]; simp; ring

theorem infinitesimalActionDual_equivariant {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) {p : ℍ}
    (hp : star p * p = 1) (v w : V) :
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
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V W V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]

theorem isConstantBundleMap_infinitesimalAction_of_commute {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) (B : LiftedPrincipalBundle Q 𝒜) (ξ : InfinitesimalGaugeAlgebra r s)
    (hc : ∀ g, Q.groupAction g * Q.infinitesimalAction ξ = Q.infinitesimalAction ξ * Q.groupAction g) :
    B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (Q.infinitesimalAction ξ) ∧ B.negativeActionCocycle.IsConstantBundleMap B.negativeActionCocycle (Q.infinitesimalAction ξ) := by
  constructor
  · intro a b x _
    change (Q.quaternionMul _ * Q.groupAction _) * Q.infinitesimalAction ξ = Q.infinitesimalAction ξ * (Q.quaternionMul _ * Q.groupAction _)
    rw [mul_assoc, hc, ← mul_assoc, ← hQ.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]
  · intro a b x _
    change (Q.quaternionMul _ * Q.groupAction _) * Q.infinitesimalAction ξ = Q.infinitesimalAction ξ * (Q.quaternionMul _ * Q.groupAction _)
    rw [mul_assoc, hc, ← mul_assoc, ← hQ.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]

end
end MonopoleEquations.CompatibleDataExistence
