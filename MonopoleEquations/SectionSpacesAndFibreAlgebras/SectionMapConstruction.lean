import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SectionMapExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}
theorem exists_sectionMap_of_linear [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {f : W → W'}
    (hL : ∃ L : W →L[ℝ] W', ∀ w, L w = f w)
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, κ' a b x (f v) = f (κ a b x v)) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = f (u.1 a x) := by
  obtain ⟨L, hL⟩ := hL
  obtain rfl : ⇑L = f := funext hL
  exact ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.2.1 L fun a b x hx =>
    ContinuousLinearMap.ext (h a b x hx)
theorem exists_sectionBilinearMap_of_bilinear [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle) {f : W → W' → W''}
    (hL : ∃ L : W →L[ℝ] W' →L[ℝ] W'', ∀ v w, L v w = f v w)
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, f (κ a b x v) (κ' a b x w) = κ'' a b x (f v w)) :
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, ∀ u v a, ∀ x ∈ 𝒜.chartTarget a,
      (Q u v).1 a x = f (u.1 a x) (v.1 a x) := by
  obtain ⟨L, hL⟩ := hL
  obtain rfl : (fun v w => L v w) = f := funext fun v => funext (hL v)
  exact ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.2.2 _ _ hκ'' L h
theorem exists_sectionMap_neg_firstOrderOperator [Fact LocalOperatorsExist] (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (Γ : Fin 𝒜.numCharts → Connection W)
    (γ : Fin 4 → W →L[ℝ] W') (f : 𝒜.LocalFamily W → 𝒜.LocalFamily W') (hs : ∀ u : κ.smoothSections, κ'.IsSmoothSection (f u.1))
    (hf : ∀ (u : κ.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a, f u.1 a x = -covariantFirstOrderOperator (G.frame a) (Γ a) γ (u.1 a) x) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = f u.1 a x := by
  refine ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.1 f hs (fun u v a x hx => ?_) fun c u a x hx => ?_
  · change f (u + v).1 a x = f u.1 a x + f v.1 a x
    rw [hf _ a x hx, hf _ a x hx, hf _ a x hx, covariantFirstOrderOperator, covariantFirstOrderOperator, covariantFirstOrderOperator, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← covariantDerivAlong_add ((G.frame_isSmoothOn a).differentiableAt (u.2.1.1 a) hx) ((G.frame_isSmoothOn a).differentiableAt (v.2.1.1 a) hx)]
    rfl
  · change f (c • u).1 a x = c • f u.1 a x
    rw [hf _ a x hx, hf _ a x hx, covariantFirstOrderOperator, covariantFirstOrderOperator, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← covariantDerivAlong_const_smul]
    rfl
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem negativePart_mk_and_positivePart_mk [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact ⟨(h g a p m).2.2.2, (h g a p m).2.2.1⟩
theorem negativePart_mul_and_positivePart_mul [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (w w' : FibreAlgebra r s V) :
    (w.mul w').negativePart = w.negativePart * w'.negativePart ∧ (w.mul w').positivePart = w.positivePart * w'.positivePart :=
  negativePart_mk_and_positivePart_mk hP _ _ _ _
theorem star_leftInverse_of_isometry [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (K : FibreAlgebra r s V) :
    ((∀ v, ‖K.negativePart v‖ = ‖v‖) → ∀ v, K.star.negativePart (K.negativePart v) = v) ∧
    ((∀ v, ‖K.positivePart v‖ = ‖v‖) → ∀ v, K.star.positivePart (K.positivePart v) = v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨-, -, hp, hm⟩ := h K
  refine ⟨fun hK v => ?_, fun hK v => ?_⟩
  · let L : V →ₗᵢ[ℝ] V := ⟨K.negativePart.toLinearMap, hK⟩
    exact ext_inner_right ℝ fun y => by rw [hm]; exact L.inner_map_map v y
  · let L : V →ₗᵢ[ℝ] V := ⟨K.positivePart.toLinearMap, hK⟩
    exact ext_inner_right ℝ fun y => by rw [hp]; exact L.inner_map_map v y
end SectionMapExistence
end MonopoleEquations
