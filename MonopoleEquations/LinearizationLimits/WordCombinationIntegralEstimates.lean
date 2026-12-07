import MonopoleEquations.LinearizationLimits.WordCombinationIntegralInequalities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationIntegralEstimates

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem self_mem_subwords (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

theorem linearBundleMap_isAdmissible_of_hasSameSpinTransitions {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B₁ B₂) (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B₁) : o.IsAdmissible B₂ := by
  cases o with
  | smulByFunction f => exact ho
  | imaginaryQuaternionMul ϖ | selfDualToScalar ϖ | scalarToSelfDual ϖ =>
    exact ⟨ho.1, fun a b x hx => by rw [ho.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩
  | couplingScale c => trivial
  | blockProjection π => exact ho

theorem operatorWord_isAdmissible_of_hasSameSpinTransitions {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B₁ B₂) (w : OperatorWord 𝒜 r s V) (hw : w.IsAdmissible B₁) : w.IsAdmissible B₂ := by
  induction w with
  | field => trivial
  | constant b => trivial
  | applyMap o w ih => exact ⟨linearBundleMap_isAdmissible_of_hasSameSpinTransitions h o hw.1, ih hw.2⟩
  | momentMap w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩
  | action w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem firstOrderOperator_zero {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => 0) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem deformationOperator_orthogonalSumMk_zero (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e A (fun y => orthogonalSumMk (Φ y) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) x = orthogonalSumMk (P.chiralOperator e A Φ x) 0 := by
  show orthogonalSumMk (P.chiralOperator e A Φ x) (QuaternionicRepresentation.codiffSelfDualAdjoint e A (fun _ => 0) x) = _
  simp only [QuaternionicRepresentation.codiffSelfDualAdjoint, Pi.neg_apply, firstOrderOperator_zero, neg_zero]

theorem adjointChiralCodiffOperator_orthogonalSumMk_zero (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun y => orthogonalSumMk (ψ y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) x = orthogonalSumMk (P.chiralOperatorAdjoint e A ψ x) 0 := by
  show orthogonalSumMk (P.chiralOperatorAdjoint e A ψ x) (codiffSelfDualOperator e (adjointConnection A) (fun _ => 0) x) = _
  simp only [codiffSelfDualOperator, firstOrderOperator_zero]

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem exists_isNormBoundedBy_wordCombination [Fact WordValuesUniformlyBounded] (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    {p : ThickeningChoice 𝒜 r s V} {b : ℝ} (hp : p.IsAdmissible B) (hBig : IsLargeShift M b p.shift) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c → 𝒜.IsNormBoundedBy c.matterField b →
      𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b → ∀ γ, 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric M t) c γ) (C * ‖γ‖) := by
  have H : ∀ i, ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c → 𝒜.IsNormBoundedBy c.matterField b →
      𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b → 𝒜.IsNormBoundedBy ((B'.metric M t).wordValue p.shift c (p.word i)) C := fun i => by
    obtain ⟨C, hC⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B M hP hM b p.shift hBig (p.word i) (hp.2.1 i)
    exact ⟨C, fun t ht B' c hc h1 h2 => (hC t ht B' c hc h1 h2 (p.word i) (self_mem_subwords _)).1⟩
  choose C hC using H
  refine ⟨∑ i, max (C i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _,
    fun t ht B' c hc h1 h2 γ a x hx => ?_⟩
  calc ‖p.wordCombination (B'.metric M t) c γ a x‖ = ‖∑ i, γ i • (B'.metric M t).wordValue p.shift c (p.word i) a x‖ := rfl
    _ ≤ ‖γ‖ * ∑ i, ‖(B'.metric M t).wordValue p.shift c (p.word i) a x‖ := norm_sum_smul_le_norm_mul_sum_norm γ _
    _ ≤ ‖γ‖ * ∑ i, max (C i) 0 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (hC i t ht B' c hc h1 h2 a x hx).trans (le_max_left _ _)) (norm_nonneg _)
    _ = (∑ i, max (C i) 0) * ‖γ‖ := by ring

theorem exists_integral_one_le [Fact CurvatureVolumeBounded] (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) :
    ∃ C, 0 < C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, (M t).frameGeometry.integral (fun _ _ => 1) ≤ C := by
  obtain ⟨C, hC, h⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hM
  exact ⟨C, hC, fun t ht => (h t ht).2.1⟩

theorem exists_l4Norm_chiralOperator_le [Fact WordValuesUniformlyBounded] [Fact CurvatureVolumeBounded] [Fact L4CovariantDerivBound] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) {p : ThickeningChoice 𝒜 r s V} {b κ : ℝ}
    (hp : p.IsAdmissible B) (hBig : IsLargeShift M b p.shift) : ∃ C, ∀ B' z τ, LinearizationBounds M p b κ B' z τ →
      (M z.time).integralNormPowFour (fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ C := by
  obtain ⟨C1, hC1, hU⟩ := exists_isNormBoundedBy_wordCombination M hP hM hp hBig
  obtain ⟨Cg, hCg, hV⟩ := exists_integral_one_le M hP hM
  obtain ⟨C4, hC4⟩ := (Fact.out : L4CovariantDerivBound) r s V X P 𝒜 B M hP hM (max κ (max b (C1 ^ 2 * Cg)))
  refine ⟨C4, fun B' z τ hL => ?_⟩
  have hc := hL.isConfiguration
  have DG := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric M z.time) hP
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) (M z.time).frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle
  let u : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => orthogonalSumMk (z.configuration.matterField a x) 0
  have hu : B'.1.positiveFieldCocycle.IsSmoothSection u :=
    (DG.2.2.2.2.1 u).2 ⟨hc.1.isSmoothSection, ((Fact.out (p := HasSmoothSectionCalculus)) (M z.time).frameGeometry B'.1.adjointCocycle B'.1.adjointCocycle).isSmoothSection_zero,
      ((Fact.out (p := HasSmoothSectionCalculus)) (M z.time).frameGeometry (B'.1.selfDualCocycle B'.1.adjointCocycle) B'.1.adjointCocycle).isSmoothSection_zero⟩
  have hDp : ∀ a x, (M z.time).localDeformationOperator z.configuration.potential u a x =
      orthogonalSumMk (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) x) 0 := fun a x => deformationOperator_orthogonalSumMk_zero P _ _ _ _
  have hDm : ∀ a x, (M z.time).localDeformationAdjoint z.configuration.potential ((M z.time).localDeformationOperator z.configuration.potential u) a x =
      orthogonalSumMk (P.chiralOperatorAdjoint ((M z.time).frame a) (z.configuration.potential a) (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) x) 0 := fun a x => by
    have e : (M z.time).localDeformationOperator z.configuration.potential u a = fun y => orthogonalSumMk (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) y) 0 :=
      funext (hDp a)
    show P.adjointChiralCodiffOperator ((M z.time).frame a) (z.configuration.potential a) ((M z.time).localDeformationOperator z.configuration.potential u a) x = _
    rw [e, adjointChiralCodiffOperator_orthogonalSumMk_zero]
  have hOps := DG.2.2.2.2.2.2.2.2 z.configuration.potential hc.1.isConnection
  have hsmDm : B'.1.positiveFieldCocycle.IsSmoothSection ((M z.time).localDeformationAdjoint z.configuration.potential ((M z.time).localDeformationOperator z.configuration.potential u)) :=
    hOps.2.2.2.1 _ (hOps.2.2.1 u hu)
  have hcf := (CA.isSmooth_norm_sq DG.1 hsmDm).2.1
  have hbd : (M z.time).l2NormSq ((M z.time).localDeformationAdjoint z.configuration.potential ((M z.time).localDeformationOperator z.configuration.potential u)) ≤ max κ (max b (C1 ^ 2 * Cg)) := by
    have h1 := integral_le_const_mul_integral_one (M z.time).frameGeometry (K := C1 ^ 2) hcf fun a x hx => by
      show ‖(M z.time).localDeformationAdjoint z.configuration.potential ((M z.time).localDeformationOperator z.configuration.potential u) a x‖ ^ 2 ≤ C1 ^ 2
      rw [hDm, norm_orthogonalSumMk_zero, hL.adjoint_chiralOperator_eq_wordCombination a x hx]
      have h2 := (norm_fst_le_norm _).trans
        (hU z.time hL.time_mem_Icc B' z.configuration hc hL.isNormBoundedBy_and_curvature_le.1 hL.isNormBoundedBy_and_curvature_le.2.1 z.spinorParameter a x hx)
      have h3 : C1 * ‖z.spinorParameter‖ ≤ C1 := mul_le_of_le_one_right hC1 hL.norm_parameters_le.1
      exact pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2
    have h4 := hV z.time hL.time_mem_Icc
    have h5 : C1 ^ 2 * (M z.time).frameGeometry.integral (fun _ _ => 1) ≤ C1 ^ 2 * Cg :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : C1 ^ 2 * Cg ≤ max κ (max b (C1 ^ 2 * Cg)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact h1.trans (h5.trans h6)
  have hB : 𝒜.IsNormBoundedBy u (max κ (max b (C1 ^ 2 * Cg))) := fun a x hx => by
    show ‖orthogonalSumMk (z.configuration.matterField a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))‖ ≤ _
    rw [norm_orthogonalSumMk_zero]
    exact (hL.isNormBoundedBy_and_curvature_le.1 a x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨-, h4⟩ := hC4 z.time hL.time_mem_Icc B' z.configuration.potential hc.1.isConnection (hL.isNormBoundedBy_and_curvature_le.2.2.trans (le_max_left _ _)) u hu hB hbd
  have e : (M z.time).integralNormPowFour (fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) =
      (M z.time).integralNormPowFour ((M z.time).localDeformationOperator z.configuration.potential u) := by
    unfold CompatibleMetric.integralNormPowFour
    congr 1
    funext a x
    rw [hDp, norm_orthogonalSumMk_zero]
  rw [e]
  exact h4

end

end WordCombinationIntegralEstimates
end MonopoleEquations
