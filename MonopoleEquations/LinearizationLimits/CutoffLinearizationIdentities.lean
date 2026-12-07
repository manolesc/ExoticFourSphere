import MonopoleEquations.LinearizationLimits.BlockCombinationSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem differentiableAt_directSum_fst {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).fst) x :=
  (orthogonalSumFst W W').differentiableAt.comp x h
theorem differentiableAt_directSum_snd {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).snd) x :=
  (orthogonalSumSnd W W').differentiableAt.comp x h

theorem norm_directSum_fst_le (u : OrthogonalSum W W') : ‖u.fst‖ ≤ ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u.snd‖])
theorem norm_directSum_snd_le (u : OrthogonalSum W W') : ‖u.snd‖ ≤ ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u.fst‖])
theorem norm_orthogonalSumMk_le (a : W) (b : W') : ‖(orthogonalSumMk a b : OrthogonalSum W W')‖ ≤ ‖a‖ + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [orthogonalSumMk_fst, orthogonalSumMk_snd]
  nlinarith [norm_nonneg a, norm_nonneg b]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜}

theorem symmMomentTerm_smul (τ : GaugeFactor r s → ℝ) (L : V →L[ℝ] V) (Φ v : V) (k : ℝ) :
    symmScaledMomentMap P τ L Φ (k • v) = k • symmScaledMomentMap P τ L Φ v := by
  simp only [symmScaledMomentMap, map_smul, scaledMomentMap_smul_left, scaledMomentMap_smul_right, smul_add]

theorem equationPrincipal_cutoff_smul (E : BlockWeightedExtension V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (ξ1 : 𝒜.LocalFamily V) (f : 𝒜.LocalFamily ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hf : DifferentiableAt ℝ (f a) x)
    (hu : DifferentiableAt ℝ (u a) x) :
    equationLinearizationLocal E M c τ (fun a x => f a x • u a x) (fun a x => f a x • ξ1 a x) a x =
      f a x • equationLinearizationLocal E M c τ u ξ1 a x +
        orthogonalSumMk ((∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ((M.frame a).directionalDeriv i (f a) x • (u a x).fst)).snd)
          (∑ i, P.symbol i ((M.frame a).directionalDeriv i (f a) x • (u a x).snd)) := by
  have e1 : (fun y => (f a y • u a y).fst) = fun y => f a y • (u a y).fst := by
    funext y; rfl
  have e2 : (fun y => (f a y • u a y).snd) = fun y => f a y • (u a y).snd := by
    funext y; rfl
  simp only [equationLinearizationLocal, deformationOperator_zero_fst_snd, deformationOperator_zero_snd, e1, e2, codiffSelfDualOperator, QuaternionicRepresentation.chiralOperator]
  rw [firstOrderOperator_smul _ _ _ hf (differentiableAt_directSum_fst hu), firstOrderOperator_smul _ _ _ hf (differentiableAt_directSum_snd hu)]
  have e3 : (f a x • u a x).snd = f a x • (u a x).snd := rfl
  have e4 : ∀ i, (f a x • u a x).fst i = f a x • (u a x).fst i := fun i => rfl
  simp only [e3, e4, symmMomentTerm_smul, map_smul, ContinuousLinearMap.smul_apply, ← Finset.smul_sum, orthogonalSumMk_smul,
    orthogonalSumMk_add]
  congr 1
  · have : ∀ (w w' : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))), (w + w').snd = w.snd + w'.snd := fun _ _ => rfl
    have h2 : ∀ (k : ℝ) (w : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))), (k • w).snd = k • w.snd := fun _ _ => rfl
    rw [this, h2, smul_sub]; abel
  · rw [smul_sub, smul_add]; abel

theorem spinorLinearizationPrincipal_cutoff_smul_sub (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (f : 𝒜.LocalFamily ℝ)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hf : DifferentiableAt ℝ (f a) x) (hξ : DifferentiableAt ℝ (ξ.1 a) x) :
    spinorLinearizationPrincipal p M c ((fun a x => f a x • ξ.1 a x), ξ.2) a x - spinorLinearizationPrincipal p M c ξ a x =
      (f a x - 1) • P.chiralOperatorAdjoint (M.frame a) (c.potential a) (ξ.1 a) x - ∑ i, P.adjointSymbol i ((M.frame a).directionalDeriv i (f a) x • ξ.1 a x) := by
  simp only [spinorLinearizationPrincipal, QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
  rw [firstOrderOperator_smul _ _ _ hf hξ]
  simp only [neg_add, smul_neg, sub_smul, one_smul]
  abel
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]

theorem isSmoothSection_blockProjection (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) : B.positiveActionCocycle.IsSmoothSection fun a x => E.blockProjection β (Φ a x) := by
  have h := isSmoothSection_blockCombination M hE (Pi.single β 1) hΦ
  simpa only [← blockProjection_eq_sum_single_smul β] using h

theorem continuous_inner_blockProjection_snd (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {Φ : 𝒜.LocalFamily V} (hΦ : B.positiveActionCocycle.IsSmoothSection Φ)
    {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) (β : Fin E.numBlocks) :
    𝒜.IsContinuous fun a x => ⟪E.blockProjection β (Φ a x), E.blockProjection β (u a x).snd⟫ :=
  (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmooth_inner (associatedCocycles_valid hP M).1 (isSmoothSection_blockProjection M hE β hΦ)
    (isSmoothSection_blockProjection M hE β (isSmoothSection_components_of_configCocycle hP M hu).2)).1

theorem blockSqNormsDeriv_sub (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {c : Configuration 𝒜 r s V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField) {u1 u2 : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu1 : B.configCocycle.IsSmoothSection u1) (hu2 : B.configCocycle.IsSmoothSection u2) :
    E.blockSqNormsDeriv M c u1 - E.blockSqNormsDeriv M c u2 = E.blockSqNormsDeriv M c (u1 - u2) := by
  funext β
  simp only [BlockWeightedExtension.blockSqNormsDeriv, Pi.sub_apply, CompatibleMetric.l2Inner]
  rw [← mul_sub, ← ((@Fact.out IntegralPropertiesHold _) M.frameGeometry).integral_sub (continuous_inner_blockProjection_snd hP M hE hΦ hu1 β)
    (continuous_inner_blockProjection_snd hP M hE hΦ hu2 β)]
  congr 2
  funext a x
  rw [← inner_sub_right, ← map_sub]
  rfl

theorem weightDeriv_sub (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {c : Configuration 𝒜 r s V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField) {u1 u2 : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu1 : B.configCocycle.IsSmoothSection u1) (hu2 : B.configCocycle.IsSmoothSection u2) :
    E.weightDeriv M c u1 - E.weightDeriv M c u2 = E.weightDeriv M c (u1 - u2) := by
  simp only [BlockWeightedExtension.weightDeriv, ← blockSqNormsDeriv_sub hP M hE hΦ hu1 hu2, map_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem equationWeightTerm_sub (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (u1 u2 : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (γ2 : StandardInnerSpace p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    equationLinearizationWeightWord p M c τ u1 γ2 a x - equationLinearizationWeightWord p M c τ u2 γ2 a x =
      orthogonalSumMk (P.scaledMomentMap τ ((p.extension.weightDeriv M c u1 - p.extension.weightDeriv M c u2) (c.matterField a x)) (c.matterField a x)) 0 := by
  simp only [equationLinearizationWeightWord, orthogonalSumMk_sub, ContinuousLinearMap.sub_apply, scaledMomentMap_sub_left, sub_zero]
  congr 1
  abel
end

end LinearizationConvergence
end MonopoleEquations
