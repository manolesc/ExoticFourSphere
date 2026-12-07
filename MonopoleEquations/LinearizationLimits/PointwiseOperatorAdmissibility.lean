import MonopoleEquations.LinearizationLimits.PointwiseOperator
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem norm_liftedTransition_fst_eq_one_and_mem_unitary (hT : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    ‖(B.liftedTransition a b x).1‖ = 1 ∧ (B.liftedTransition a b x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  ⟨(hT.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.1, (hT.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.1⟩

theorem pointwiseOperator_comm_liftedTransition (hA : AtlasPropertiesHold) (hT : FieldEquationTransitionCovariance) (hK : ConjImMatrixKernelSign) (hP : P.IsQuaternionicUnitary) (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B)
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (v : DeformationDomainFiber r s V) :
    pointwiseOperator P o a x (deformationDomainTransition P (B.liftedTransition a b x) v) = deformationDomainTransition P (B.liftedTransition a b x) (pointwiseOperator P o b (𝒜.transition a b x) v) := by
  obtain ⟨hk1, hk2⟩ := norm_liftedTransition_fst_eq_one_and_mem_unitary hT hP a b x hx
  cases o with
  | smulByFunction f =>
    have e : f ((𝒜.chart a).symm x) = f ((𝒜.chart b).symm (𝒜.transition a b x)) := (hA 𝒜).isCompatible_localize f a b x hx
    simp only [pointwiseOperator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, e, smul_deformationDomainTransition]
  | imaginaryQuaternionMul ϖ =>
    have e : ϖ a x = selfDualTensorMap (B.liftedTransition a b x).1 1 (ϖ b (𝒜.transition a b x)) := ho.2 a b x hx
    show imaginaryQuaternionMulSpinor P (ϖ a x) _ = _
    rw [e, imaginaryQuaternionMulSpinor_deformationDomainTransition hP hk1]; rfl
  | selfDualToScalar ϖ =>
    have e : ϖ a x = selfDualTensorMap (B.liftedTransition a b x).1 1 (ϖ b (𝒜.transition a b x)) := ho.2 a b x hx
    show contractSelfDualToScalar (ϖ a x) _ = _
    rw [e, contractSelfDualToScalar_deformationDomainTransition hK hk1]; rfl
  | scalarToSelfDual ϖ =>
    have e : ϖ a x = selfDualTensorMap (B.liftedTransition a b x).1 1 (ϖ b (𝒜.transition a b x)) := ho.2 a b x hx
    show smulScalarToSelfDual (ϖ a x) _ = _
    rw [e, smulScalarToSelfDual_deformationDomainTransition]; rfl
  | couplingScale c => exact couplingScaleScalar_deformationDomainTransition c v
  | blockProjection π => exact matterProjection_deformationDomainTransition ho v

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ((1, 1, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  constructor
  · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    exact Unitary.star_mul_self_of_mem hg
  · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    exact Unitary.mul_star_self_of_mem hg

theorem pointwiseOperator_comm_constantGauge (hK : ConjImMatrixKernelSign) (hP : P.IsQuaternionicUnitary) (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (v : DeformationDomainFiber r s V) :
    pointwiseOperator P o a x (deformationDomainTransition P (1, 1, g) v) = deformationDomainTransition P (1, 1, g) (pointwiseOperator P o a x v) := by
  have hk1 : ‖((1, 1, g) : SpinGaugeMonoid r s).1‖ = 1 := norm_one
  cases o with
  | smulByFunction f => simp only [pointwiseOperator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_deformationDomainTransition]
  | imaginaryQuaternionMul ϖ =>
    show imaginaryQuaternionMulSpinor P (ϖ a x) _ = _
    have := imaginaryQuaternionMulSpinor_deformationDomainTransition (P := P) (k := ((1, 1, g) : SpinGaugeMonoid r s)) hP hk1 (ϖ a x) v
    rw [selfDualTensorMap_one_one] at this; exact this
  | selfDualToScalar ϖ =>
    show contractSelfDualToScalar (ϖ a x) _ = _
    have := contractSelfDualToScalar_deformationDomainTransition (P := P) (k := ((1, 1, g) : SpinGaugeMonoid r s)) hK hk1 (ϖ a x) v
    rw [selfDualTensorMap_one_one] at this; exact this
  | scalarToSelfDual ϖ =>
    show smulScalarToSelfDual (ϖ a x) _ = _
    have := smulScalarToSelfDual_deformationDomainTransition (P := P) (k := ((1, 1, g) : SpinGaugeMonoid r s)) (ϖ a x) v
    rw [selfDualTensorMap_one_one] at this; exact this
  | couplingScale c => exact couplingScaleScalar_deformationDomainTransition c v
  | blockProjection π => exact matterProjection_deformationDomainTransition ho v

theorem isSmooth_pointwiseOperator (hA : AtlasPropertiesHold) (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) : 𝒜.IsSmooth (pointwiseOperator P o) := by
  intro a
  cases o with
  | smulByFunction f => exact ((hA 𝒜).isSmooth_localize ho a).smul contDiffOn_const
  | imaginaryQuaternionMul ϖ => exact (selfDualQuaternionMultiplication P).contDiff.comp_contDiffOn (ho.1 a)
  | selfDualToScalar ϖ => exact (selfDualScalarAction (r := r) (s := s) (V := V)).contDiff.comp_contDiffOn (ho.1 a)
  | scalarToSelfDual ϖ => exact (selfDualGaugeComponentAction (r := r) (s := s) (V := V)).contDiff.comp_contDiffOn (ho.1 a)
  | couplingScale c => exact contDiffOn_const
  | blockProjection π => exact contDiffOn_const

theorem exists_norm_le_of_isSmoothSection (hA : AtlasPropertiesHold) (hC : HasSmoothSectionCalculus) (hB : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) (G : OrthonormalFrameMetric 𝒜) {ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ)}
    (hϖ : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ) : ∃ C, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖ϖ a x‖ ≤ C := by
  have hv : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle :=
    (hB (TransitionCocycle.trivial 𝒜 ℝ) hP).selfDualCocycle_isOrthogonalCocycle (hC G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  exact exists_forall_le_of_continuous hA ((hC G (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq hv hϖ).1

theorem isNormBoundedBy_apply_of_norm_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Λ : W →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    {ϖ : 𝒜.LocalFamily W} {C : ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖ϖ a x‖ ≤ C) :
    𝒜.IsNormBoundedBy (fun a x => Λ (ϖ a x)) (‖Λ‖ * C) := fun a x hx =>
  (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h a x hx) (norm_nonneg _))

theorem exists_isNormBoundedBy_pointwiseOperator (hA : AtlasPropertiesHold) (hC : HasSmoothSectionCalculus) (hB : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) (G : OrthonormalFrameMetric 𝒜) (o : LinearBundleMap 𝒜 r s V)
    (ho : o.IsAdmissible B) : ∃ C, 𝒜.IsNormBoundedBy (pointwiseOperator P o) C := by
  cases o with
  | smulByFunction f =>
    obtain ⟨C, hC'⟩ := isCompact_univ.exists_bound_of_continuousOn ho.continuous.continuousOn
    refine ⟨C * ‖(1 : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖, fun a x _ => ?_⟩
    simp only [pointwiseOperator]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC' _ (Set.mem_univ _)) (norm_nonneg _)
  | imaginaryQuaternionMul ϖ =>
    obtain ⟨C, h⟩ := exists_norm_le_of_isSmoothSection hA hC hB hP G ho
    exact ⟨_, isNormBoundedBy_apply_of_norm_le (selfDualQuaternionMultiplication P) h⟩
  | selfDualToScalar ϖ =>
    obtain ⟨C, h⟩ := exists_norm_le_of_isSmoothSection hA hC hB hP G ho
    exact ⟨_, isNormBoundedBy_apply_of_norm_le (selfDualScalarAction (r := r) (s := s) (V := V)) h⟩
  | scalarToSelfDual ϖ =>
    obtain ⟨C, h⟩ := exists_norm_le_of_isSmoothSection hA hC hB hP G ho
    exact ⟨_, isNormBoundedBy_apply_of_norm_le (selfDualGaugeComponentAction (r := r) (s := s) (V := V)) h⟩
  | couplingScale c => exact ⟨‖couplingScalingMap (V := V) c‖, fun a x _ => le_refl _⟩
  | blockProjection π => exact ⟨‖blockMapCLM (r := r) (s := s) π‖, fun a x _ => le_refl _⟩

theorem linearBundleMap_isAdmissible_of_hasSameSpinTransitions (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) {B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : o.IsAdmissible B' := by
  have key : ∀ {ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ)}, (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ →
      (B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ := fun {ϖ} hϖ =>
    ⟨hϖ.1, fun a b x hx => by
      have e : B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ) a b x = B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ) a b x := by
        simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]
      rw [e]; exact hϖ.2 a b x hx⟩
  cases o with
  | smulByFunction f => exact ho
  | imaginaryQuaternionMul ϖ => exact key ho
  | selfDualToScalar ϖ => exact key ho
  | scalarToSelfDual ϖ => exact key ho
  | couplingScale c => exact ho
  | blockProjection π => exact ho

theorem operatorWord_isAdmissible_of_hasSameSpinTransitions (w : OperatorWord 𝒜 r s V) (hw : w.IsAdmissible B) {B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : w.IsAdmissible B' := by
  induction w with
  | field => trivial
  | constant b => trivial
  | applyMap o w ih => exact ⟨linearBundleMap_isAdmissible_of_hasSameSpinTransitions o hw.1 h, ih hw.2⟩
  | momentMap w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩
  | action w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩

theorem mem_subwords_self (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

theorem isAdmissible_and_subwords_closed_of_mem_subwords (w : OperatorWord 𝒜 r s V) (hw : w.IsAdmissible B) :
    ∀ w' ∈ w.subwords, w'.IsAdmissible B ∧ ∀ w'' ∈ w'.subwords, w'' ∈ w.subwords := by
  induction w with
  | field => intro w' hw'; simp [OperatorWord.subwords] at hw'; subst hw'; exact ⟨trivial, fun _ h => h⟩
  | constant b => intro w' hw'; simp [OperatorWord.subwords] at hw'; subst hw'; exact ⟨trivial, fun _ h => h⟩
  | applyMap o w ih =>
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons] at hw'
    rcases hw' with rfl | hw'
    · exact ⟨hw, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := ih hw.2 w' hw'
      exact ⟨h1, fun w'' h => List.mem_cons_of_mem _ (h2 w'' h)⟩
  | momentMap w₁ w₂ ih₁ ih₂ =>
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hw'
    rcases hw' with rfl | hw' | hw'
    · exact ⟨hw, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := ih₁ hw.1 w' hw'
      exact ⟨h1, fun w'' h => List.mem_cons_of_mem _ (List.mem_append_left _ (h2 w'' h))⟩
    · obtain ⟨h1, h2⟩ := ih₂ hw.2 w' hw'
      exact ⟨h1, fun w'' h => List.mem_cons_of_mem _ (List.mem_append_right _ (h2 w'' h))⟩
  | action w₁ w₂ ih₁ ih₂ =>
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hw'
    rcases hw' with rfl | hw' | hw'
    · exact ⟨hw, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := ih₁ hw.1 w' hw'
      exact ⟨h1, fun w'' h => List.mem_cons_of_mem _ (List.mem_append_left _ (h2 w'' h))⟩
    · obtain ⟨h1, h2⟩ := ih₂ hw.2 w' hw'
      exact ⟨h1, fun w'' h => List.mem_cons_of_mem _ (List.mem_append_right _ (h2 w'' h))⟩

end DeformationDomainOperators
end MonopoleEquations
