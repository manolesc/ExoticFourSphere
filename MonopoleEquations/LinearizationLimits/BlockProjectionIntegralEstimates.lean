import MonopoleEquations.LinearizationLimits.WordCombinationIntegralEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationIntegralEstimates

theorem sq_norm_pi_le_of_forall_sq_le {n : ℕ} (f : Fin n → ℝ) {K : ℝ} (h : ∀ β, f β ^ 2 ≤ K) (hK : 0 ≤ K) : ‖f‖ ^ 2 ≤ K := by
  have h1 : ‖f‖ ≤ Real.sqrt K := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg K)).2 fun β => by
    rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (h β)
  calc ‖f‖ ^ 2 ≤ Real.sqrt K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = K := Real.sq_sqrt hK

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem blockProjection_isConstantBundleMap {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) (β : Fin E.numBlocks) :
    B₁.positiveActionCocycle.IsConstantBundleMap B₁.positiveActionCocycle (E.blockProjection β) := by
  intro a b x _
  have h := hE.blocks.isEquivariantProjection β
  show P.positiveAction (B₁.liftedTransition a b x) * E.blockProjection β = E.blockProjection β * P.positiveAction (B₁.liftedTransition a b x)
  simp only [QuaternionicRepresentation.positiveAction]
  rw [mul_assoc, ← h.2.2.2, ← mul_assoc, ← h.2.2.1, mul_assoc]

theorem sq_norm_blockProjection_apply_le [Fact BlockWeightedExtensionIdentities] (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) (v : V) :
    ‖E.blockProjection β v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [((Fact.out (p := BlockWeightedExtensionIdentities)) r s V P 0 hP E hE).2.1 v]
  exact Finset.single_le_sum (f := fun β => ‖E.blockProjection β v‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ β)

theorem positiveActionCocycle_valid [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (B₁ : LiftedPrincipalBundle P 𝒜) : B₁.positiveActionCocycle.IsOrthogonalCocycle := by
  have h := @Fact.out HasAssociatedBundleCocycles _
  exact (h (B := B₁) (TransitionCocycle.trivial 𝒜 ℝ) hP).positiveActionCocycle_isOrthogonalCocycle

theorem isSmoothSection_blockProjection_comp [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) {φ : 𝒜.LocalFamily V}
    (hφ : B₁.positiveActionCocycle.IsSmoothSection φ) (β : Fin E.numBlocks) : B₁.positiveActionCocycle.IsSmoothSection (fun a x => E.blockProjection β (φ a x)) :=
  ((Fact.out (p := HasSmoothSectionCalculus)) G B₁.positiveActionCocycle B₁.positiveActionCocycle).isSmoothSection_map (blockProjection_isConstantBundleMap hE B₁ β) hφ

theorem integral_sq_norm_blockProjection_le [Fact BlockWeightedExtensionIdentities] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) (G : OrthonormalFrameMetric 𝒜) {φ : 𝒜.LocalFamily V} (hφ : B₁.positiveActionCocycle.IsSmoothSection φ)
    (β : Fin E.numBlocks) : (G.integral fun a x => ‖E.blockProjection β (φ a x)‖ ^ 2) ≤ G.integral fun a x => ‖φ a x‖ ^ 2 := by
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) G B₁.positiveActionCocycle B₁.positiveActionCocycle
  have hv := positiveActionCocycle_valid hP B₁
  exact (integralPropertiesHold_of_fact G).integral_mono (CA.isSmooth_norm_sq hv (isSmoothSection_blockProjection_comp G hE B₁ hφ β)).2.1 (CA.isSmooth_norm_sq hv hφ).2.1
    fun a x _ => sq_norm_blockProjection_apply_le hP hE β _

theorem integral_sq_norm_blockProjection_le_mul_integral_one [Fact BlockWeightedExtensionIdentities] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) (G : OrthonormalFrameMetric 𝒜) {φ : 𝒜.LocalFamily V} (hφ : B₁.positiveActionCocycle.IsSmoothSection φ)
    {b : ℝ} (hb : 𝒜.IsNormBoundedBy φ b) (β : Fin E.numBlocks) :
    (G.integral fun a x => ‖E.blockProjection β (φ a x)‖ ^ 2) ≤ b ^ 2 * G.integral (fun _ _ => 1) := by
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) G B₁.positiveActionCocycle B₁.positiveActionCocycle
  have hv := positiveActionCocycle_valid hP B₁
  exact integral_le_const_mul_integral_one G (CA.isSmooth_norm_sq hv (isSmoothSection_blockProjection_comp G hE B₁ hφ β)).2.1 fun a x hx =>
    (sq_norm_blockProjection_apply_le hP hE β _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb a x hx) 2)

theorem norm_blockSqNorms_le [Fact BlockWeightedExtensionIdentities] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) (M₁ : CompatibleMetric B₁) {c : Configuration 𝒜 r s V}
    (hc : B₁.positiveActionCocycle.IsSmoothSection c.matterField) {b : ℝ} (hb : 𝒜.IsNormBoundedBy c.matterField b) :
    ‖E.blockSqNorms M₁ c‖ ≤ b ^ 2 * M₁.frameGeometry.integral (fun _ _ => 1) := by
  have hvol : 0 ≤ M₁.frameGeometry.integral (fun _ _ => (1 : ℝ)) :=
    (integralPropertiesHold_of_fact M₁.frameGeometry).integral_nonneg fun _ _ _ => zero_le_one
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun β => ?_
  show ‖(M₁.frameGeometry.integral fun a x => ‖E.blockProjection β (c.matterField a x)‖ ^ 2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_sq_norm_nonneg M₁.frameGeometry _)]
  exact integral_sq_norm_blockProjection_le_mul_integral_one hP hE B₁ M₁.frameGeometry hc hb β

theorem sq_norm_blockSqNormsDeriv_le [Fact BlockWeightedExtensionIdentities] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (B₁ : LiftedPrincipalBundle P 𝒜) (M₁ : CompatibleMetric B₁) {c : Configuration 𝒜 r s V}
    (hc : B₁.positiveActionCocycle.IsSmoothSection c.matterField) {b : ℝ} (hb : 𝒜.IsNormBoundedBy c.matterField b) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : B₁.positiveActionCocycle.IsSmoothSection fun a x => (u a x).snd) :
    ‖E.blockSqNormsDeriv M₁ c u‖ ^ 2 ≤ 4 * (b ^ 2 * M₁.frameGeometry.integral (fun _ _ => 1)) * M₁.l2NormSq (fun a x => (u a x).snd) := by
  have hvol : 0 ≤ M₁.frameGeometry.integral (fun _ _ => (1 : ℝ)) :=
    (integralPropertiesHold_of_fact M₁.frameGeometry).integral_nonneg fun _ _ _ => zero_le_one
  have hn2 : 0 ≤ M₁.l2NormSq (fun a x => (u a x).snd) := integral_sq_norm_nonneg M₁.frameGeometry _
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) M₁.frameGeometry B₁.positiveActionCocycle B₁.positiveActionCocycle
  have hv := positiveActionCocycle_valid hP B₁
  refine sq_norm_pi_le_of_forall_sq_le _ (fun β => ?_) (by positivity)
  have s1 := isSmoothSection_blockProjection_comp M₁.frameGeometry hE B₁ hc β
  have s2 := isSmoothSection_blockProjection_comp M₁.frameGeometry hE B₁ hu β
  have h1 := sq_integral_inner_le_mul M₁.frameGeometry (CA.isSmooth_inner hv s1 s2).1 (CA.isSmooth_norm_sq hv s1).1 (CA.isSmooth_norm_sq hv s2).1
  have h2 := integral_sq_norm_blockProjection_le_mul_integral_one hP hE B₁ M₁.frameGeometry hc hb β
  have h3 := integral_sq_norm_blockProjection_le hP hE B₁ M₁.frameGeometry hu β
  have h0 := integral_sq_norm_nonneg M₁.frameGeometry (fun a x => E.blockProjection β (c.matterField a x))
  have h0' := integral_sq_norm_nonneg M₁.frameGeometry (fun a x => E.blockProjection β (u a x).snd)
  show (2 * M₁.frameGeometry.integral (fun a x => ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u a x).snd⟫)) ^ 2 ≤ _
  have h4 : (M₁.frameGeometry.integral fun a x => ‖E.blockProjection β (c.matterField a x)‖ ^ 2) *
      (M₁.frameGeometry.integral fun a x => ‖E.blockProjection β (u a x).snd‖ ^ 2) ≤
      (b ^ 2 * M₁.frameGeometry.integral (fun _ _ => 1)) * M₁.l2NormSq (fun a x => (u a x).snd) :=
    mul_le_mul h2 h3 h0' (by positivity)
  nlinarith

theorem exists_norm_weight_and_fderiv_blockWeight_le {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ n : Fin E.numBlocks → ℝ, ‖n‖ ≤ R →
    ‖E.weightOperator n‖ ≤ K ∧ ‖fderiv ℝ E.blockWeight n‖ ≤ K := by
  have hc1 : Continuous E.weightOperator := by
    unfold BlockWeightedExtension.weightOperator
    exact continuous_finsetSum _ fun β _ =>
      ((continuous_apply β).comp hE.contDiff_weight_constraint.1.continuous).smul continuous_const
  have hc2 : Continuous (fderiv ℝ E.blockWeight) := hE.contDiff_weight_constraint.1.continuous_fderiv (by simp)
  obtain ⟨K1, hK1⟩ :=
    (isCompact_closedBall (0 : Fin E.numBlocks → ℝ) R).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨K2, hK2⟩ :=
    (isCompact_closedBall (0 : Fin E.numBlocks → ℝ) R).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun n hn => ?_⟩
  have hn' : n ∈ closedBall (0 : Fin E.numBlocks → ℝ) R := by simpa using hn
  exact ⟨(hK1 n hn').trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hK2 n hn').trans ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem norm_weightDeriv_le (E : BlockWeightedExtension V) {B₁ : LiftedPrincipalBundle P 𝒜} (M₁ : CompatibleMetric B₁) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    ‖E.weightDeriv M₁ c u‖ ≤ ‖fderiv ℝ E.blockWeight (E.blockSqNorms M₁ c)‖ * ‖E.blockSqNormsDeriv M₁ c u‖ * ∑ β, ‖E.blockProjection β‖ := by
  unfold BlockWeightedExtension.weightDeriv
  calc _ ≤ ∑ β, ‖fderiv ℝ E.blockWeight (E.blockSqNorms M₁ c) (E.blockSqNormsDeriv M₁ c u) β • E.blockProjection β‖ := norm_sum_le _ _
    _ ≤ ∑ β, ‖fderiv ℝ E.blockWeight (E.blockSqNorms M₁ c)‖ * ‖E.blockSqNormsDeriv M₁ c u‖ * ‖E.blockProjection β‖ :=
        Finset.sum_le_sum fun β _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm _ β).trans (ContinuousLinearMap.le_opNorm _ _)) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end

end WordCombinationIntegralEstimates
end MonopoleEquations
