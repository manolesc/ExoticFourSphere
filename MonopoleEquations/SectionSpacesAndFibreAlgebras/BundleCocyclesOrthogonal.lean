import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AmbientAlgebraCocycle
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalTransitionCocycles
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem adjoint_eq_apply_swap (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (T : W →L[ℝ] W) (hT : ∀ ξ ζ, ⟪T ξ, ζ⟫ = ⟪ξ, κ a b x ζ⟫) :
    T = κ b a (𝒜.transition a b x) := by
  ext1 ξ
  apply ext_inner_right ℝ
  intro ζ
  rw [hT]
  have h1 := (mul_transition_swap_eq_one hA hκ a b x hx).1
  have : ⟪κ b a (𝒜.transition a b x) ξ, ζ⟫ =
      ⟪κ a b x (κ b a (𝒜.transition a b x) ξ), κ a b x ζ⟫ :=
    (LinearIsometry.inner_map_map ⟨(κ a b x).toLinearMap, hκ.norm_apply_eq a b x hx⟩ _ _).symm
  rw [this]
  congr 1
  show ξ = (κ a b x * κ b a (𝒜.transition a b x)) ξ
  rw [h1]; rfl

end OrthogonalTransitionCocycles

open OrthogonalTransitionCocycles in
theorem bundleCocyclesOrthogonal_holds [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws]
    [Fact FieldEquationTransitionCovariance] [Fact FibreAlgebraOperationsContinuousLinear] : BundleCocyclesOrthogonal := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hB : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (Fact.out (p := HasAssociatedBundleCocycles)) B.adjointCocycle hP
  have hI : LocalIsometryNaturality := Fact.out
  have hT : LeftRightMulIsDoubleCover := Fact.out
  have hC : TransitionGroupoidLaws := Fact.out
  have hE : FieldEquationTransitionCovariance := Fact.out
  have hks := hB.exists_isIneffectiveCentral_liftedTransition_self
  have hA0 : B.fibreAlgebraSumCocycle.IsOrthogonalCocycle := isOrthogonalCocycle_orthogonalSum (isOrthogonalCocycle_orthogonalSum (isOrthogonalCocycle_ambientAlgebraCocycle hE hP B hks) (isOrthogonalCocycle_endomorphisms hA hB.adjointCocycle_isOrthogonalCocycle))
    (isOrthogonalCocycle_orthogonalSum (isOrthogonalCocycle_endomorphisms hA hB.positiveActionCocycle_isOrthogonalCocycle) (isOrthogonalCocycle_endomorphisms hA hB.negativeActionCocycle_isOrthogonalCocycle))
  have hκA : B.fibreAlgebraCocycle.IsOrthogonalCocycle := hA0
  refine ⟨isOrthogonalCocycle_orthogonalSum (isOrthogonalCocycle_cotangentTensorCocycle hI hT hC hE hP B hks hB.adjointCocycle_isOrthogonalCocycle) hB.positiveActionCocycle_isOrthogonalCocycle,
    isOrthogonalCocycle_orthogonalSum (hB.selfDualCocycle_isOrthogonalCocycle hB.adjointCocycle_isOrthogonalCocycle) hB.negativeActionCocycle_isOrthogonalCocycle, hB.adjointCocycle_isOrthogonalCocycle, hκA, isOrthogonalCocycle_cotangentTensorCocycle hI hT hC hE hP B hks hκA, ?_⟩
  intro a b x hx w
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, heta, hstar⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  set G := SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x
  set m : FibreAlgebra r s V := FibreAlgebra.mk G (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)
  have mg : m.gaugePart = G := (hmk _ _ _ _).1
  have mad : m.adjointPart = B.adjointCocycle a b x := (hmk _ _ _ _).2.1
  have mp : m.positivePart = B.positiveActionCocycle a b x := (hmk _ _ _ _).2.2.1
  have mm : m.negativePart = B.negativeActionCocycle a b x := (hmk _ _ _ _).2.2.2
  have sg : m.star.gaugePart = star G := by rw [(hstar m).1, mg]
  have sad : m.star.adjointPart = B.adjointCocycle b a (𝒜.transition a b x) :=
    adjoint_eq_apply_swap hA hB.adjointCocycle_isOrthogonalCocycle hx _ fun ξ ζ => by rw [(hstar m).2.1, mad]
  have sp : m.star.positivePart = B.positiveActionCocycle b a (𝒜.transition a b x) :=
    adjoint_eq_apply_swap hA hB.positiveActionCocycle_isOrthogonalCocycle hx _ fun ξ ζ => by rw [(hstar m).2.2.1, mp]
  have sm : m.star.negativePart = B.negativeActionCocycle b a (𝒜.transition a b x) :=
    adjoint_eq_apply_swap hA hB.negativeActionCocycle_isOrthogonalCocycle hx _ fun ξ ζ => by rw [(hstar m).2.2.2, mm]
  have e1 : (B.fibreAlgebraCocycle a b x w).gaugePart = G * w.gaugePart * star G := by
    show GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s (B.ambientAlgebraCocycle a b x w.toFibreAlgebraSum.fst.fst) = _
    rw [ambientAlgebraCocycle_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have e2 : (B.fibreAlgebraCocycle a b x w).adjointPart = B.adjointCocycle a b x * w.adjointPart * B.adjointCocycle b a (𝒜.transition a b x) := by
    show EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.conjugateBy (B.adjointCocycle a b x) (B.adjointCocycle b a (𝒜.transition a b x)) w.toFibreAlgebraSum.fst.snd) = _
    rw [conjugateBy_apply, endColumnSpace_toContinuousLinearMap_columns]; rfl
  have e3 : (B.fibreAlgebraCocycle a b x w).positivePart = B.positiveActionCocycle a b x * w.positivePart * B.positiveActionCocycle b a (𝒜.transition a b x) := by
    show EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.conjugateBy (B.positiveActionCocycle a b x) (B.positiveActionCocycle b a (𝒜.transition a b x)) w.toFibreAlgebraSum.snd.fst) = _
    rw [conjugateBy_apply, endColumnSpace_toContinuousLinearMap_columns]; rfl
  have e4 : (B.fibreAlgebraCocycle a b x w).negativePart = B.negativeActionCocycle a b x * w.negativePart * B.negativeActionCocycle b a (𝒜.transition a b x) := by
    show EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.conjugateBy (B.negativeActionCocycle a b x) (B.negativeActionCocycle b a (𝒜.transition a b x)) w.toFibreAlgebraSum.snd.snd) = _
    rw [conjugateBy_apply, endColumnSpace_toContinuousLinearMap_columns]; rfl
  have r1 : (m.mul w).gaugePart = G * w.gaugePart := by rw [FibreAlgebra.mul, (hmk _ _ _ _).1, mg]
  have r2 : (m.mul w).adjointPart = B.adjointCocycle a b x * w.adjointPart := by rw [FibreAlgebra.mul, (hmk _ _ _ _).2.1, mad]
  have r3 : (m.mul w).positivePart = B.positiveActionCocycle a b x * w.positivePart := by rw [FibreAlgebra.mul, (hmk _ _ _ _).2.2.1, mp]
  have r4 : (m.mul w).negativePart = B.negativeActionCocycle a b x * w.negativePart := by rw [FibreAlgebra.mul, (hmk _ _ _ _).2.2.2, mm]
  rw [← heta (B.fibreAlgebraCocycle a b x w), e1, e2, e3, e4]
  show _ = FibreAlgebra.mk _ _ _ _
  rw [r1, r2, r3, r4, sg, sad, sp, sm]

instance instFactKernelModelValid
    [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance]
    [Fact FibreAlgebraOperationsContinuousLinear] : Fact BundleCocyclesOrthogonal := ⟨bundleCocyclesOrthogonal_holds⟩

end MonopoleEquations
