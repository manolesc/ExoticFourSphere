import MonopoleEquations.BundlePairOrientation.GaugeAlgebraMultiplication
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeMultiplicationIsomorphism

abbrev FactorCoordinateSpace (r s : ℕ) : Type := EuclideanSpace ℝ (GaugeFactor r s)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

abbrev adjointSumTrivialCocycle (B : LiftedPrincipalBundle P 𝒜) : TransitionCocycle 𝒜 (GaugeAlgebraWithRealParts r s) := B.adjointCocycle.orthogonalSum (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s))

theorem adjointSumTrivialCocycle_apply (a b : Fin 𝒜.numCharts) (x : RealFourSpace) :
    adjointSumTrivialCocycle B a b x = orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s) := rfl

theorem gaugePart_mul_star_eq_one {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) = 1 := by
  have h := (Unitary.mem_iff.1 (B.liftedTransition_mem_unitary a b x hx)).2
  exact congrArg (fun t : SpinGaugeMonoid r s => t.2.2) h

def leftMulFamily (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : 𝒜.LocalFamily (GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s) := fun a x => leftMulCLM (g a x)
def rightMulStarFamily (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : 𝒜.LocalFamily (GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s) := fun a x => rightMulCLM (star (g a x))
def negSumId : GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s := orthogonalSumMap (-1) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s)

theorem toAmbientAlgebra_negSumId (w : GaugeAlgebraWithRealParts r s) : toAmbientAlgebra (negSumId w) = star (toAmbientAlgebra w) := toAmbientAlgebra_orthogonalSumMap_neg_one w

theorem isBundleIsomorphism_leftMulFamily {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) : (adjointSumTrivialCocycle B).IsBundleIsomorphism (adjointSumTrivialCocycle B) (leftMulFamily g) := by
  refine ⟨⟨fun a => leftMulCLM.contDiff.comp_contDiffOn (hg.smooth a), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · ext1 w; apply toAmbientAlgebra_injective
    have hk := gaugePart_mul_star_eq_one (B := B) hx
    have hc := hg.mul_gaugePart_eq a b x hx
    show toAmbientAlgebra (leftMulCLM (g a x) (adjointSumTrivialCocycle B a b x w)) = toAmbientAlgebra (adjointSumTrivialCocycle B a b x (leftMulCLM (g b (𝒜.transition a b x)) w))
    rw [adjointSumTrivialCocycle_apply, toAmbientAlgebra_leftMulCLM, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_leftMulCLM]
    simp only [mul_assoc]
    rw [← mul_assoc (g a x), hc, mul_assoc]
  · have hu := Unitary.mem_iff.1 (hg.mem_unitary a x hx)
    exact isInvertible_leftMulCLM hu.2 hu.1

theorem isBundleIsomorphism_rightMulStarFamily {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) : (adjointSumTrivialCocycle B).IsBundleIsomorphism (adjointSumTrivialCocycle B) (rightMulStarFamily g) := by
  refine ⟨⟨fun a => (rightMulCLM.comp QuaternionStarNorm.starContinuousLinearMap).contDiff.comp_contDiffOn (hg.smooth a),
    fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · ext1 w; apply toAmbientAlgebra_injective
    have hk := gaugePart_mul_star_eq_one (B := B) hx
    have hc := hg.mul_gaugePart_eq a b x hx
    have hs : star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) * star (g a x) =
        star (g b (𝒜.transition a b x)) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) := by
      have := congrArg star hc
      simpa only [star_mul] using this
    show toAmbientAlgebra (rightMulCLM (star (g a x)) (adjointSumTrivialCocycle B a b x w)) =
      toAmbientAlgebra (adjointSumTrivialCocycle B a b x (rightMulCLM (star (g b (𝒜.transition a b x))) w))
    rw [adjointSumTrivialCocycle_apply, toAmbientAlgebra_rightMulCLM, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_rightMulCLM]
    simp only [mul_assoc]
    rw [hs]
  · have hu := Unitary.mem_iff.1 (hg.mem_unitary a x hx)
    exact isInvertible_rightMulCLM (by rw [star_star]; exact hu.1) (by rw [star_star]; exact hu.2)

theorem isBundleIsomorphism_negSumId : (adjointSumTrivialCocycle B).IsBundleIsomorphism (adjointSumTrivialCocycle B) (fun _ _ => (negSumId : GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s)) := by
  refine ⟨⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · ext1 w; apply toAmbientAlgebra_injective
    have hk := gaugePart_mul_star_eq_one (B := B) hx
    show toAmbientAlgebra (negSumId (adjointSumTrivialCocycle B a b x w)) = toAmbientAlgebra (adjointSumTrivialCocycle B a b x (negSumId w))
    rw [adjointSumTrivialCocycle_apply, toAmbientAlgebra_negSumId, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_orthogonalSumMap_adjointAction hk, toAmbientAlgebra_negSumId, star_mul, star_mul, star_star, mul_assoc]
  · exact isInvertible_of_leftInverse_of_rightInverse negSumId negSumId (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_negSumId, toAmbientAlgebra_negSumId, star_star]))
      (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_negSumId, toAmbientAlgebra_negSumId, star_star]))

theorem eqOnTargets_orthogonalSumMap_adjointAction_mul {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    𝒜.EqOnTargets (fun a x => orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s))
      (fun a x => leftMulFamily g a x * rightMulStarFamily g a x) := by
  intro a x hx
  ext1 w; apply toAmbientAlgebra_injective
  have hu := Unitary.mem_iff.1 (hg.mem_unitary a x hx)
  show toAmbientAlgebra (orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s) w) = toAmbientAlgebra (leftMulCLM (g a x) (rightMulCLM (star (g a x)) w))
  rw [toAmbientAlgebra_orthogonalSumMap_adjointAction hu.2, toAmbientAlgebra_leftMulCLM, toAmbientAlgebra_rightMulCLM, mul_assoc]

theorem rightMulStarFamily_comp_negSumId (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    rightMulStarFamily g a x ∘L negSumId = negSumId ∘L leftMulFamily g a x := by
  ext1 w; apply toAmbientAlgebra_injective
  show toAmbientAlgebra (rightMulCLM (star (g a x)) (negSumId w)) = toAmbientAlgebra (negSumId (leftMulCLM (g a x) w))
  rw [toAmbientAlgebra_rightMulCLM, toAmbientAlgebra_negSumId, toAmbientAlgebra_negSumId, toAmbientAlgebra_leftMulCLM, star_mul]

end GaugeMultiplicationIsomorphism
end MonopoleEquations
