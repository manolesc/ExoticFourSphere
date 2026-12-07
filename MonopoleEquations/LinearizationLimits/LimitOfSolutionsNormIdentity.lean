import MonopoleEquations.LinearizationLimits.LimitOfSolutionsMatterFieldBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem isNormBoundedBy_wordCombination_fst {B0 : LiftedPrincipalBundle P 𝒜} (p : ThickeningChoice 𝒜 r s V) (M0 : CompatibleMetric B0) (c : Configuration 𝒜 r s V) {γ : StandardInnerSpace p.numWords}
    (hγ : ‖γ‖ ≤ 1) {κ : ℝ} (hv : ∀ i, 𝒜.IsNormBoundedBy (M0.wordValue p.shift c (p.word i)) κ) :
    𝒜.IsNormBoundedBy (fun a x => (p.wordCombination M0 c γ a x).fst) (p.numWords * κ) := by
  intro a x hx
  refine le_trans (WithLp.norm_fst_le (x := p.wordCombination M0 c γ a x)) ?_
  simp only [ThickeningChoice.wordCombination]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i, ‖γ i • M0.wordValue p.shift c (p.word i) a x‖ ≤ κ := fun i => by
    rw [norm_smul]
    calc ‖γ i‖ * ‖M0.wordValue p.shift c (p.word i) a x‖ ≤ 1 * κ :=
          mul_le_mul ((PiLp.norm_apply_le γ i).trans hγ) (hv i a x hx) (norm_nonneg _) zero_le_one
      _ = κ := one_mul κ
  calc ∑ i, ‖γ i • M0.wordValue p.shift c (p.word i) a x‖ ≤ ∑ _i : Fin p.numWords, κ := Finset.sum_le_sum fun i _ => this i
    _ = p.numWords * κ := by simp

theorem tendsto_apply_of_tendsto {N : ℕ} {ι : Type} {l : Filter ι} {γ : ι → StandardInnerSpace N} {γ' : StandardInnerSpace N}
    (h : Tendsto γ l (𝓝 γ')) (i : Fin N) : Tendsto (fun n => γ n i) l (𝓝 (γ' i)) :=
  ((EuclideanSpace.proj i : StandardInnerSpace N →L[ℝ] ℝ).continuous.tendsto _).comp h

theorem tendstoSectionsModGauge_wordCombination_fst [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (p : ThickeningChoice 𝒜 r s V) {M : ℝ → CompatibleMetric B}
    {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite}
    {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hval : ∀ i, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i))
      ((B'.metric M t').wordValue p.shift c' (p.word i)))
    {γ : ι → StandardInnerSpace p.numWords} {γ' : StandardInnerSpace p.numWords} (hγ : Tendsto γ l (𝓝 γ')) (hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a)) :
    TendstoSectionsModGauge (l : Filter ι) S g (fun g v => P.groupAction g v)
      (fun n a x => (p.wordCombination ((Bn n).metric M (tn n)) (cn n) (γ n) a x).fst)
      (fun a x => (p.wordCombination (B'.metric M t') c' γ' a x).fst) := by
  intro a
  have h := TendstoSmoothLocally.sum Finset.univ (hU a) fun i _ =>
    TendstoSmoothLocally.smul (tendstoSmoothLocally_const_of_tendsto (hU a) (tendsto_apply_of_tendsto hγ i)) (TendstoSmoothLocally.continuousLinearMap (orthogonalSumFst _ _) (hval i a))
  refine h.congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · simp only [ThickeningChoice.wordCombination]
    show ∑ i, γ n i • orthogonalSumFst _ _ (P.positiveGaugeAction _ _) = P.groupAction _ (orthogonalSumFst _ _ (∑ i, _))
    simp only [map_sum, map_smul]
    rfl
  · simp only [ThickeningChoice.wordCombination]
    show ∑ i, γ' i • orthogonalSumFst _ _ _ = orthogonalSumFst _ _ (∑ i, _)
    simp only [map_sum, map_smul]

theorem normSq_eq_integral_norm_operator_sq_add [Fact IntegralPropertiesHold] {B0 : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} (M0 : ℝ → CompatibleMetric B0) (z : StabilizedConfiguration 𝒜 r s V p.numWords) :
    z.normSq M0 = (M0 z.time).frameGeometry.integral (fun a x => ‖P.chiralOperator ((M0 z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖ ^ 2) +
      ‖z.spinorParameter‖ ^ 2 + ‖z.curvatureParameter‖ ^ 2 := by
  simp only [StabilizedConfiguration.normSq, ThickeningChoice.spinorParameterInner, StabilizedConfiguration.stabilizedSection, real_inner_self_eq_norm_sq]
  congr 2
  exact (integralPropertiesHold _).integral_congr fun a x hx => by simp only [indicatorTarget_of_mem hx]

theorem normSq_eq_inner_wordCombination_of_isSolution [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜}
    {p : ThickeningChoice 𝒜 r s V} (M0 : ℝ → CompatibleMetric B0) (τ : ℝ → GaugeFactor r s → ℝ) (η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (hz : z.IsSolution M0 τ η) :
    z.normSq M0 = (M0 z.time).l2Inner z.configuration.matterField (fun a x => (p.wordCombination (M0 z.time) z.configuration z.spinorParameter a x).fst) + ‖z.spinorParameter‖ ^ 2 +
      ‖z.curvatureParameter‖ ^ 2 := by
  have hD : DeformationOperatorGlobalProperties := Fact.out
  have hG := hD r s V X P 𝒜 B0 (M0 z.time) hP
  have hsm := (hasSmoothOperations_of_fact (M0 z.time) 1 hP).isSmoothSection_chiralOperator hz.isSmoothConfiguration.isConnection hz.isSmoothConfiguration.isSmoothSection
  let u : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => orthogonalSumMk (z.configuration.matterField a x) 0
  let χ : 𝒜.LocalFamily (DeformationTargetFiber r s V) := fun a x => orthogonalSumMk (P.chiralOperator ((M0 z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) x) 0
  have hu : B0.positiveFieldCocycle.IsSmoothSection u := (hG.2.2.2.2.1 u).2 ⟨hz.isSmoothConfiguration.isSmoothSection, (hasSmoothSectionCalculus (M0 z.time).frameGeometry B0.adjointCocycle B0.adjointCocycle).isSmoothSection_zero,
    (hasSmoothSectionCalculus (M0 z.time).frameGeometry (B0.selfDualCocycle B0.adjointCocycle) (B0.selfDualCocycle B0.adjointCocycle)).isSmoothSection_zero⟩
  have hχ : B0.negativeFieldCocycle.IsSmoothSection χ := (hG.2.2.2.2.2.1 χ).2 ⟨hsm, (hasSmoothSectionCalculus (M0 z.time).frameGeometry B0.cotangentAdjointCocycle B0.cotangentAdjointCocycle).isSmoothSection_zero⟩
  have key := (hG.2.2.2.2.2.2.2.2 z.configuration.potential hz.isSmoothConfiguration.isConnection).2.2.2.2 u χ hu hχ
  have e1 : (M0 z.time).l2Inner ((M0 z.time).localDeformationOperator z.configuration.potential u) χ =
      (M0 z.time).frameGeometry.integral (fun a x => ‖P.chiralOperator ((M0 z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖ ^ 2) :=
    (integralPropertiesHold _).integral_congr fun a x _ => by
      simp [CompatibleMetric.localDeformationOperator, QuaternionicRepresentation.unperturbedDeformationOperator, u, χ, orthogonalSumMk, real_inner_self_eq_norm_sq]
  have e2 : (M0 z.time).l2Inner u ((M0 z.time).localDeformationAdjoint z.configuration.potential χ) =
      (M0 z.time).l2Inner z.configuration.matterField (fun a x => (p.wordCombination (M0 z.time) z.configuration z.spinorParameter a x).fst) :=
    (integralPropertiesHold _).integral_congr fun a x hx => by
      have := hz.chiralOperatorAdjoint_chiralOperator_eq a x hx
      simp [CompatibleMetric.localDeformationAdjoint, QuaternionicRepresentation.adjointChiralCodiffOperator, u, χ, orthogonalSumMk] at this ⊢
      rw [this]
  rw [normSq_eq_integral_norm_operator_sq_add, ← e1, key, e2]

end LimitOfSolutions
end MonopoleEquations
