import MonopoleEquations.BundlePairOrientation.LiftedTransitionCocycle
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace AnticommutingSymbolPairs

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem spinorPair_isAnticommutingSymbol [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus] [Fact GaugeConnectionIdentities] (hP : P.IsQuaternionicUnitary)
    (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) : B.spinorPair.IsAnticommutingSymbol M.frameGeometry := by
  have hA : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP
  have hT : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hH : M.HasConstantBundleMaps (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasEquivariantBundleMaps)) M (TransitionCocycle.trivial 𝒜 ℝ) hP hT
  have hD := (Fact.out (p := GaugeConnectionIdentities)).hasParallelAnticommutingSymbol Frame.flat ∅ (0 : GaugePotential r s) hP
  exact ⟨hA.positiveActionCocycle_isOrthogonalCocycle, hA.negativeActionCocycle_isOrthogonalCocycle, hD.inner_apply_eq_inner_adjoint, hD.adjoint_comp_add_adjoint_comp, hD.comp_adjoint_add_comp_adjoint, hH.symbol_isConstantBundleMap⟩

theorem codiffSelfDualPair_isAnticommutingSymbol [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus] [Fact CodiffSelfDualIdentities] (hP : P.IsQuaternionicUnitary)
    (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) : (B.codiffSelfDualPair κ).IsAnticommutingSymbol M.frameGeometry := by
  have hA : B.HasOrthogonalAssociatedCocycles κ := (Fact.out (p := HasAssociatedBundleCocycles)) κ hP
  have hC : TransitionCocycle.SmoothSectionCalculus M.frameGeometry κ (B.selfDualCocycle κ) := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry κ (B.selfDualCocycle κ)
  have hH : M.HasConstantBundleMaps κ := (Fact.out (p := HasEquivariantBundleMaps)) M κ hP hκ
  have hD := (Fact.out (p := CodiffSelfDualIdentities)).selfDual_hasParallelAnticommutingSymbol Frame.flat ∅ (0 : Connection W)
  exact ⟨hC.cotangentTensor_isOrthogonalCocycle hκ, hC.orthogonalSum_isOrthogonalCocycle hκ (hA.selfDualCocycle_isOrthogonalCocycle hκ), hD.inner_apply_eq_inner_adjoint, hD.adjoint_comp_add_adjoint_comp, hD.comp_adjoint_add_comp_adjoint, hH.codiffSelfDualSymbol_isConstantBundleMap⟩

theorem spinorPair_isIso_of_commute (B : LiftedPrincipalBundle P 𝒜) (L : 𝒜.LocalFamily (V →L[ℝ] V)) (h1 : B.positiveActionCocycle.IsBundleIsomorphism B.positiveActionCocycle L)
    (h2 : B.negativeActionCocycle.IsBundleMorphism B.negativeActionCocycle L) (h3 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ p, L a x * P.quaternionMul p = P.quaternionMul p * L a x) :
    B.spinorPair.IsIso B.spinorPair L L where
  isBundleMap_source := h1.1
  isBundleMap_target := h2
  isInvertible_apply a x hx := ⟨h1.2 a x hx, h1.2 a x hx⟩
  comp_symbol_eq_symbol_comp a x hx i := by
    show L a x ∘L P.quaternionMul (star (quaternionBasis i)) = P.quaternionMul (star (quaternionBasis i)) ∘L L a x
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    exact h3 a x hx _

theorem gauge_mul_liftedTransition_comm (B : LiftedPrincipalBundle P 𝒜) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b) : g a x * (B.liftedTransition a b x).2.2 = (B.liftedTransition a b x).2.2 * g b (𝒜.transition a b x) :=
  hg.mul_gaugePart_eq a b x hx

theorem isBundleIsomorphism_positiveActionCocycle_groupAction (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    B.positiveActionCocycle.IsBundleIsomorphism B.positiveActionCocycle (fun a x => P.groupAction (g a x)) := by
  refine ⟨⟨fun a => hP.contDiff_groupAction.comp_contDiffOn (hg.smooth a), fun a b x hx => ?_⟩,
    fun a x hx => isInvertible_of_mul_eq_one (hP.groupAction_mul_star_self (hg.mem_unitary a x hx)) (hP.groupAction_star_mul_self (hg.mem_unitary a x hx))⟩
  show P.groupAction (g a x) ∘L (P.quaternionMul (B.liftedTransition a b x).1 * P.groupAction (B.liftedTransition a b x).2.2) =
    (P.quaternionMul (B.liftedTransition a b x).1 * P.groupAction (B.liftedTransition a b x).2.2) ∘L P.groupAction (g b (𝒜.transition a b x))
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc, hP.groupAction_commute_quaternionMul,
    mul_assoc, ← hP.groupAction_mul, gauge_mul_liftedTransition_comm B hg a b x hx, hP.groupAction_mul, mul_assoc]

theorem isBundleIsomorphism_negativeActionCocycle_groupAction (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    B.negativeActionCocycle.IsBundleIsomorphism B.negativeActionCocycle (fun a x => P.groupAction (g a x)) := by
  refine ⟨⟨fun a => hP.contDiff_groupAction.comp_contDiffOn (hg.smooth a), fun a b x hx => ?_⟩,
    fun a x hx => isInvertible_of_mul_eq_one (hP.groupAction_mul_star_self (hg.mem_unitary a x hx)) (hP.groupAction_star_mul_self (hg.mem_unitary a x hx))⟩
  show P.groupAction (g a x) ∘L (P.quaternionMul (B.liftedTransition a b x).2.1 * P.groupAction (B.liftedTransition a b x).2.2) =
    (P.quaternionMul (B.liftedTransition a b x).2.1 * P.groupAction (B.liftedTransition a b x).2.2) ∘L P.groupAction (g b (𝒜.transition a b x))
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc, hP.groupAction_commute_quaternionMul,
    mul_assoc, ← hP.groupAction_mul, gauge_mul_liftedTransition_comm B hg a b x hx, hP.groupAction_mul, mul_assoc]

theorem isBundleIsomorphism_adjointCocycle_adjointAction (B : LiftedPrincipalBundle P 𝒜) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    B.adjointCocycle.IsBundleIsomorphism B.adjointCocycle (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) := by
  refine ⟨⟨fun a => InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn (hg.smooth a), fun a b x hx => ?_⟩,
    fun a x hx => isInvertible_of_mul_eq_one (g := InfinitesimalGaugeAlgebra.adjointAction (star (g a x))) ?_ ?_⟩
  · show InfinitesimalGaugeAlgebra.adjointAction (g a x) ∘L InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2 = InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2 ∘L InfinitesimalGaugeAlgebra.adjointAction (g b (𝒜.transition a b x))
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
      gauge_mul_liftedTransition_comm B hg a b x hx, InfinitesimalGaugeAlgebra.adjointAction_mul]
  · rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem (hg.mem_unitary a x hx), InfinitesimalGaugeAlgebra.adjointAction_one]
  · rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.star_mul_self_of_mem (hg.mem_unitary a x hx), InfinitesimalGaugeAlgebra.adjointAction_one]

theorem isUnitSection_of_isGaugeTransformation (B : LiftedPrincipalBundle P 𝒜) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (i : Fin r) :
    (B.quaternionConjugationCocycle i).IsUnitSection fun a x => (g a x).1 i := by
  refine ⟨⟨fun a => ((contDiff_apply ℝ ℍ i).comp contDiff_fst).comp_contDiffOn (hg.smooth a),
    fun a b x hx => ?_⟩, fun a x hx => ((mem_unitary_iff _).1 (hg.mem_unitary a x hx)).1 i⟩
  have hc := congrArg (fun t : GaugeAmbientAlgebra r s => t.1 i) (gauge_mul_liftedTransition_comm B hg a b x hx)
  simp only [Prod.fst_mul, Pi.mul_apply] at hc
  have hu := (quaternionComponent_unit_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx) i).2.1
  show (g a x).1 i = (B.liftedTransition a b x).2.2.1 i * (g b (𝒜.transition a b x)).1 i * star ((B.liftedTransition a b x).2.2.1 i)
  rw [← hc, mul_assoc, hu, mul_one]

theorem isGaugeTransformation_mulSingle (B : LiftedPrincipalBundle P 𝒜) (i : Fin r) (p : 𝒜.LocalFamily ℍ) (hp : (B.quaternionConjugationCocycle i).IsUnitSection p) :
    B.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.mulSingle i (p a x) where
  smooth a := contDiffOn_mulSingle (hp.1.1 a) i
  mem_unitary a x hx := mulSingle_mem_unitary (hp.2 a x hx) i
  mul_gaugePart_eq a b x hx := by
    show GaugeAmbientAlgebra.mulSingle i (p a x) * (B.liftedTransition a b x).2.2 = (B.liftedTransition a b x).2.2 * GaugeAmbientAlgebra.mulSingle i (p b (𝒜.transition a b x))
    refine mulSingle_mul_comm_of_conj i ?_ (quaternionComponent_unit_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx) i).1
    exact hp.1.2 a b x hx

end AnticommutingSymbolPairs

open AnticommutingSymbolPairs in
theorem bundlePairAxioms_of_gaugeIdentities [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus] [Fact GaugeConnectionIdentities] [Fact CodiffSelfDualIdentities]
    [Fact FieldEquationTransitionCovariance] [Fact IndexSignAdditive] [Fact OperatorsWithSymbolExist] : BundlePairAxioms := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP
  have hD := spinorPair_isAnticommutingSymbol hP B M
  have hδ : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W), κ.IsOrthogonalCocycle → (B.codiffSelfDualPair κ).IsAnticommutingSymbol M.frameGeometry ∧ (B.codiffSelfDualPair κ).adjoint.IsAnticommutingSymbol M.frameGeometry :=
    fun W _ _ _ κ hκ => ⟨codiffSelfDualPair_isAnticommutingSymbol hP B M κ hκ,
      ((Fact.out (p := OperatorsWithSymbolExist)) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ) (codiffSelfDualPair_isAnticommutingSymbol hP B M κ hκ)).2.1⟩
  have hBA : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP
  have hAd : B.adjointCocycle.IsOrthogonalCocycle := hBA.adjointCocycle_isOrthogonalCocycle
  refine ⟨hD, ?_, hδ, fun i => ⟨quaternionConjugationCocycle_isUnitConjugation hP B i, selfDualAdjointCocycle_isOrthogonalCocycle hP B i⟩,
    fun L h1 h2 h3 => spinorPair_isIso_of_commute B L h1 h2 h3,
    fun g hg => ⟨isBundleIsomorphism_positiveActionCocycle_groupAction hP B hg, isBundleIsomorphism_negativeActionCocycle_groupAction hP B hg, isBundleIsomorphism_adjointCocycle_adjointAction B hg, fun i => isUnitSection_of_isGaugeTransformation B hg i⟩,
    fun i p hp => isGaugeTransformation_mulSingle B i p hp⟩
  exact ((Fact.out (p := IndexSignAdditive)) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) (hδ _ B.adjointCocycle hAd).1 _ _ B.spinorPair hD).1

instance instFactBundlePairAxioms
    [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus] [Fact GaugeConnectionIdentities] [Fact CodiffSelfDualIdentities]
    [Fact FieldEquationTransitionCovariance] [Fact IndexSignAdditive] [Fact OperatorsWithSymbolExist] : Fact BundlePairAxioms := ⟨bundlePairAxioms_of_gaugeIdentities⟩

end MonopoleEquations
