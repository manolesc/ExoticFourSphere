import MonopoleEquations.BundlePairOrientation.QuaternionCentralUnit
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace AnticommutingSymbolPairs

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem liftedTransition_self_isIneffectiveCentral [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ∃ z, P.IsIneffectiveCentral z ∧ B.liftedTransition a a x = z := by
  have hA : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP
  obtain ⟨z, hz, hev⟩ := hA.exists_isIneffectiveCentral_liftedTransition_self a x hx
  exact ⟨z, hz, hev.self_of_nhds⟩

theorem exists_central_liftedTransition_mul (B : LiftedPrincipalBundle P 𝒜) (a b c : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) (i : Fin r) :
    ∃ z : SpinGaugeMonoid r s, P.IsIneffectiveCentral z ∧ (B.liftedTransition a b x).2.2.1 i * (B.liftedTransition b c (𝒜.transition a b x)).2.2.1 i =
      z.2.2.1 i * (B.liftedTransition a c x).2.2.1 i := by
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
  refine ⟨z, hz, ?_⟩
  have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2.1 i) hev.self_of_nhds
  simpa using this

theorem quaternionConjugationCocycle_isOrthogonalCocycle [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (i : Fin r) : (B.quaternionConjugationCocycle i).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_mulLeftRight_star (contDiffOn_quaternionComponent (B.contDiffOn_liftedTransition a b) i)
  norm_apply_eq a b x hx v := by
    have hu := quaternionComponent_unit_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx) i
    simp only [LiftedPrincipalBundle.quaternionConjugationCocycle, ContinuousLinearMap.mulLeftRight_apply, norm_mul, norm_star, hu.2.2]
    simp
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, he⟩ := liftedTransition_self_isIneffectiveCentral hP B a x hx
    show ContinuousLinearMap.mulLeftRight ℝ ℍ ((B.liftedTransition a a x).2.2.1 i) (star ((B.liftedTransition a a x).2.2.1 i)) = 1
    rw [he]
    exact mulLeftRight_star_central_eq_one (central_unit_of_isIneffectiveCentral hz i).1 (central_unit_of_isIneffectiveCentral hz i).2
  mul_comp_eq a b c x hx := by
    obtain ⟨z, hz, he⟩ := exists_central_liftedTransition_mul B a b c x hx i
    exact mulLeftRight_star_mul_of_mul_eq_central_mul (central_unit_of_isIneffectiveCentral hz i).1 (central_unit_of_isIneffectiveCentral hz i).2 he

theorem quaternionConjugationCocycle_isUnitConjugation [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (i : Fin r) : (B.quaternionConjugationCocycle i).IsUnitConjugation :=
  ⟨quaternionConjugationCocycle_isOrthogonalCocycle hP B i, fun a b x hx => ⟨(B.liftedTransition a b x).2.2.1 i, (quaternionComponent_unit_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx) i).2.2,
    fun y => ContinuousLinearMap.mulLeftRight_apply _ _ _ _ _⟩⟩

theorem selfDualAdjointCocycle_isOrthogonalCocycle [Fact HasAssociatedBundleCocycles] [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (i : Fin r) :
    (B.selfDualAdjointCocycle i).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_selfDualTensorMap (contDiffOn_quaternionComponent (B.contDiffOn_liftedTransition a b) i) contDiffOn_const
  norm_apply_eq a b x hx v := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := ℝ) (W' := ℝ) (W'' := ℝ) ((B.liftedTransition a b x).2.2.1 i) 1
    (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).2.2.2 (quaternionComponent_unit_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx) i).2.2 (fun _ => rfl) v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, he⟩ := liftedTransition_self_isIneffectiveCentral hP B a x hx
    show selfDualTensorMap ((B.liftedTransition a a x).2.2.1 i) (1 : ℝ →L[ℝ] ℝ) = 1
    rw [he, ← mul_one (z.2.2.1 i), selfDualTensorMap_central_mul (central_unit_of_isIneffectiveCentral hz i).1 (central_unit_of_isIneffectiveCentral hz i).2]
    exact ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := ℝ) (W' := ℝ) (W'' := ℝ) 1 1
      (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).2.1
  mul_comp_eq a b c x hx := by
    obtain ⟨z, hz, he⟩ := exists_central_liftedTransition_mul B a b c x hx i
    show selfDualTensorMap ((B.liftedTransition a b x).2.2.1 i) (1 : ℝ →L[ℝ] ℝ) * selfDualTensorMap ((B.liftedTransition b c (𝒜.transition a b x)).2.2.1 i) 1 =
      selfDualTensorMap ((B.liftedTransition a c x).2.2.1 i) 1
    rw [ContinuousLinearMap.mul_def, ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := ℝ) (W' := ℝ) (W'' := ℝ)
      ((B.liftedTransition a b x).2.2.1 i) ((B.liftedTransition b c (𝒜.transition a b x)).2.2.1 i) (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).1, he,
      selfDualTensorMap_central_mul (central_unit_of_isIneffectiveCentral hz i).1 (central_unit_of_isIneffectiveCentral hz i).2]
    rw [← ContinuousLinearMap.mul_def, one_mul]

end AnticommutingSymbolPairs
end MonopoleEquations
