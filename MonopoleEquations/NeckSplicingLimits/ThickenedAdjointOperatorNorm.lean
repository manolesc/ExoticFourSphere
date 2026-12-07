import MonopoleEquations.NeckSplicingLimits.ThickenedBlockInner
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedAdjointPairing
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

lemma inner_thickenedAdjointOperator_sub_apply (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (ϖ ϖ₀ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    ⟪p.thickenedAdjointOperator M c ϖ a x - p.thickenedAdjointOperator M c ϖ₀ a x, u a x⟫ = ⟪u a x, M.localDeformationAdjoint c.potential ϖ.1 a x⟫ - ⟪u a x, M.localDeformationAdjoint c.potential ϖ₀.1 a x⟫ -
      ∑ i, (ϖ - ϖ₀).2.1 i * ⟪(u a x).fst, (M.wordValue p.shift c (p.word i) a x).fst⟫ -
      ∑ i, (ϖ - ϖ₀).2.2 i * ⟪(u a x).snd, (M.wordValue p.shift c (p.word i) a x).snd⟫ := by
  unfold ThickeningChoice.thickenedAdjointOperator ThickeningChoice.wordCombination
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_orthogonalSumMk_left, inner_orthogonalSumMk_left]
  simp only [fst_sum, snd_sum, WithLp.smul_fst, WithLp.smul_snd, sum_inner, real_inner_smul_left]
  simp only [real_inner_comm (u a x), real_inner_comm (u a x).fst, real_inner_comm (u a x).snd]
  simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  unfold CompatibleMetric.localDeformationAdjoint
  ring

theorem l2Inner_thickenedAdjointOperator_eq_l2NormSq_add_sq [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact WordValuesAreSections] (hv : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (hp : p.IsAdmissible B) (hc : M.IsSmoothConfigurationSection c)
    (ϖ ϖ₀ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hϖ : ϖ.1 ∈ B.negativeFieldCocycle.smoothSections) (hϖ₀ : ϖ₀ ∈ p.thickenedAdjointKernel M c)
    (hu : u ∈ B.positiveFieldCocycle.smoothSections) (hD : 𝒜.EqOnTargets (ϖ - ϖ₀).1 (M.localDeformationOperator c.potential u))
    (h1 : ∀ i, (ϖ - ϖ₀).2.1 i = -p.spinorWordProjection M c u i) (h2 : ∀ i, (ϖ - ϖ₀).2.2 i = -p.formWordProjection M c u i) :
    M.l2Inner (p.thickenedAdjointOperator M c ϖ) u = M.l2NormSq (M.localDeformationOperator c.potential u) + ∑ i, (p.spinorWordProjection M c u i ^ 2 + p.formWordProjection M c u i ^ 2) := by
  have hG := integralPropertiesHold M.frameGeometry
  have hDG := deformationOperatorGlobalProperties_of_fact r s V X P 𝒜 B M hv
  have hVS := wordValuesAreSections_of_fact r s V X P 𝒜 B M hv
  have hWp : B.positiveFieldCocycle.IsOrthogonalCocycle := hDG.1
  have horth : B.negativeFieldCocycle.IsOrthogonalCocycle := hDG.2.1
  have hBA := hasAssociatedBundleCocycles_of_fact (B := B) B.adjointCocycle hv
  have hP : B.positiveActionCocycle.IsOrthogonalCocycle := hBA.positiveActionCocycle_isOrthogonalCocycle
  have hQ : (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).IsOrthogonalCocycle := isOrthogonalCocycle_orthogonalSum M.frameGeometry hBA.adjointCocycle_isOrthogonalCocycle (hBA.selfDualCocycle_isOrthogonalCocycle hBA.adjointCocycle_isOrthogonalCocycle)
  have hops := hDG.2.2.2.2.2.2.2.2 c.potential hc.1.isConnection
  have hu1 : B.positiveFieldCocycle.IsSmoothSection u := hu.1
  have hw : B.negativeFieldCocycle.IsSmoothSection ϖ.1 := hϖ.1
  have hw0 : B.negativeFieldCocycle.IsSmoothSection ϖ₀.1 := hϖ₀.1.1
  have hval : ∀ i, B.positiveFieldCocycle.IsSmoothSection (M.wordValue p.shift c (p.word i)) := fun i =>
    ((hVS p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).1.1
  have hf1 : 𝒜.IsContinuous fun a x => ⟪u a x, M.localDeformationAdjoint c.potential ϖ.1 a x⟫ := isContinuous_inner_of_isSmoothSection M.frameGeometry hWp hu1 (hops.2.2.2.1 _ hw)
  have hf2 : 𝒜.IsContinuous fun a x => ⟪u a x, M.localDeformationAdjoint c.potential ϖ₀.1 a x⟫ := isContinuous_inner_of_isSmoothSection M.frameGeometry hWp hu1 (hops.2.2.2.1 _ hw0)
  have hg1 : ∀ i, 𝒜.IsContinuous fun a x => ⟪(u a x).fst, (M.wordValue p.shift c (p.word i) a x).fst⟫ := fun i =>
    isContinuous_inner_of_isSmoothSection M.frameGeometry hP (isSmoothSection_fst_of_orthogonalSum M.frameGeometry hu1) (isSmoothSection_fst_of_orthogonalSum M.frameGeometry (hval i))
  have hg2 : ∀ i, 𝒜.IsContinuous fun a x => ⟪(u a x).snd, (M.wordValue p.shift c (p.word i) a x).snd⟫ := fun i =>
    isContinuous_inner_of_isSmoothSection M.frameGeometry hQ (isSmoothSection_snd M.frameGeometry hu1) (isSmoothSection_snd M.frameGeometry (hval i))
  have hh1 := isContinuous_sum Finset.univ fun i (_ : i ∈ Finset.univ) => isContinuous_const_mul ((ϖ - ϖ₀).2.1 i) (hg1 i)
  have hh2 := isContinuous_sum Finset.univ fun i (_ : i ∈ Finset.univ) => isContinuous_const_mul ((ϖ - ϖ₀).2.2 i) (hg2 i)
  have eA : M.l2Inner (p.thickenedAdjointOperator M c ϖ) u = M.frameGeometry.integral fun a x => ⟪u a x, M.localDeformationAdjoint c.potential ϖ.1 a x⟫ -
      ⟪u a x, M.localDeformationAdjoint c.potential ϖ₀.1 a x⟫ - ∑ i, (ϖ - ϖ₀).2.1 i * ⟪(u a x).fst, (M.wordValue p.shift c (p.word i) a x).fst⟫ -
      ∑ i, (ϖ - ϖ₀).2.2 i * ⟪(u a x).snd, (M.wordValue p.shift c (p.word i) a x).snd⟫ := by
    unfold CompatibleMetric.l2Inner
    apply hG.integral_congr
    intro a x hx
    dsimp only
    rw [← inner_thickenedAdjointOperator_sub_apply, hϖ₀.2 a x hx, sub_zero]
  have eD : M.frameGeometry.integral (fun a x => ⟪u a x, M.localDeformationAdjoint c.potential ϖ.1 a x⟫) -
      M.frameGeometry.integral (fun a x => ⟪u a x, M.localDeformationAdjoint c.potential ϖ₀.1 a x⟫) = M.l2NormSq (M.localDeformationOperator c.potential u) := by
    have a1 := hops.2.2.2.2 u ϖ.1 hu1 hw
    have a2 := hops.2.2.2.2 u ϖ₀.1 hu1 hw0
    unfold CompatibleMetric.l2Inner at a1 a2
    rw [← a1, ← a2, ← hG.integral_sub (isContinuous_inner_of_isSmoothSection M.frameGeometry horth (hops.2.2.1 u hu1) hw)
      (isContinuous_inner_of_isSmoothSection M.frameGeometry horth (hops.2.2.1 u hu1) hw0)]
    unfold CompatibleMetric.l2NormSq
    apply hG.integral_congr
    intro a x hx
    dsimp only
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
    exact congrArg _ (hD a hx)
  rw [eA, hG.integral_sub (isContinuous_sub (isContinuous_sub hf1 hf2) hh1) hh2, hG.integral_sub (isContinuous_sub hf1 hf2) hh1,
    hG.integral_sub hf1 hf2, eD, integral_sum_const_mul M.frameGeometry _ _ hg1, integral_sum_const_mul M.frameGeometry _ _ hg2]
  have q1 : ∀ i, M.frameGeometry.integral (fun a x => ⟪(u a x).fst, (M.wordValue p.shift c (p.word i) a x).fst⟫) = p.spinorWordProjection M c u i :=
    fun i => rfl
  have q2 : ∀ i, M.frameGeometry.integral (fun a x => ⟪(u a x).snd, (M.wordValue p.shift c (p.word i) a x).snd⟫) = p.formWordProjection M c u i :=
    fun i => rfl
  simp only [q1, q2, h1, h2, neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, sq]
  ring

end ThickenedAdjointPairing
end MonopoleEquations
