import MonopoleEquations.LinearizationLimits.LocalDeformationAdjointCutoffEstimate
import MonopoleEquations.LinearizationLimits.MixedWordCombination
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem metric_l2Inner (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) : (B'.metric M t).l2Inner u v = (M t).l2Inner u v := by
  unfold CompatibleMetric.l2Inner OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem metric_l2NormSq (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : (B'.metric M t).l2NormSq u = (M t).l2NormSq u := by
  unfold CompatibleMetric.l2NormSq OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem metric_localDeformationOperator (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :
    (B'.metric M t).localDeformationOperator A u = (M t).localDeformationOperator A u := rfl
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem metric_localDeformationAdjoint (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) :
    (B'.metric M t).localDeformationAdjoint A u = (M t).localDeformationAdjoint A u := rfl

theorem tendsto_l2Inner_localDeformationAdjoint_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact CurvatureVolumeBounded] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B}
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Filter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
    {cn : ι → Configuration 𝒜 r s V} (χn : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (Cb : ℝ)
    (h : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsConnection (cn n).potential ∧
      (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (Bn n).1.negativeFieldCocycle.IsSmoothSection (χn n) ∧ 𝒜.IsNormBoundedBy (χn n) Cb)
    (hD : Tendsto (fun n => (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (u n))) l (𝓝 0)) :
    Tendsto (fun n => (M (tn n)).l2Inner (u n) ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n))) l (𝓝 0) := by
  obtain ⟨Cg, hCg, hG⟩ := (@Fact.out CurvatureVolumeBounded _) r s V X P 𝒜 B M hP hM
  have h1 : Tendsto (fun n => √((M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (u n))) * √(Cb ^ 2 * Cg)) l
      (𝓝 0) := by simpa using (hD.sqrt).mul_const (√(Cb ^ 2 * Cg))
  refine squeeze_zero_norm' (h.mono fun n hn => ?_) h1
  obtain ⟨ht, hA, hu, hχ, hb⟩ := hn
  have hDG := ((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP)
  have hDA := hDG.2.2.2.2.2.2.2.2 _ hA
  have hadj := hDA.2.2.2.2 (u n) (χn n) hu hχ
  rw [metric_l2Inner, metric_l2Inner, metric_localDeformationOperator, metric_localDeformationAdjoint] at hadj
  rw [Real.norm_eq_abs, ← hadj]
  have hDp : (Bn n).1.negativeFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationOperator (cn n).potential (u n)) := by
    have := hDA.2.2.1 _ hu; rwa [metric_localDeformationOperator] at this
  refine (abs_l2Inner_le (M (tn n)) hDG.2.1 hDp hχ).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine Real.sqrt_le_sqrt ((l2NormSq_le_sq_mul_integral_one (M (tn n)) hDG.2.1 hχ hb).trans ?_)
  exact mul_le_mul_of_nonneg_left (hG _ ht).2.1 (sq_nonneg _)

theorem tendsto_l2Inner_mixedWordCombination_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B}
    {ι : Type} {l : Filter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {N : ℕ} (v : ι → Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (γ γ' : StandardInnerSpace N) (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (h : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ ∀ i, (Bn n).1.positiveFieldCocycle.IsSmoothSection (v n i))
    (hi : ∀ i, Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).fst) (fun a x => (v n i a x).fst))
        l (𝓝 0) ∧
      Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).snd) (fun a x => (v n i a x).snd)) l (𝓝 0)) :
    Tendsto (fun n => (M (tn n)).l2Inner (u n) (mixedWordCombination (v n) γ γ')) l (𝓝 0) := by
  have lim := (tendsto_finset_sum Finset.univ fun i _ => ((hi i).1.const_mul (γ i))).add
    (tendsto_finset_sum Finset.univ fun i _ => ((hi i).2.const_mul (γ' i)))
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at lim
  exact lim.congr' (h.mono fun n hn => (l2Inner_mixedWordCombination hP ((Bn n).metric M (tn n)) (M (tn n)) γ γ' hn.1 hn.2).symm)

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem isNormBoundedBy_mixedWordCombination {N : ℕ} {v : Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)} (γ γ' : StandardInnerSpace N) {b : ℝ} (h : ∀ i, 𝒜.IsNormBoundedBy (v i) b) :
    𝒜.IsNormBoundedBy (mixedWordCombination v γ γ') (‖(fstProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ * ((∑ i, ‖γ i‖) * b) +
      ‖(sndProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ * ((∑ i, ‖γ' i‖) * b)) := by
  intro a x hx
  have hs : ∀ c : StandardInnerSpace N, ‖∑ i, c i • v i a x‖ ≤ (∑ i, ‖c i‖) * b := fun c => by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h i a x hx) (norm_nonneg _)
  simp only [mixedWordCombination, orthogonalSumMk_fst_snd_eq_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hs γ) (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hs γ') (norm_nonneg _))

theorem l2Inner_eq_sub_add_add [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    {u σ D E : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hσ : κ.IsSmoothSection σ) (hD : κ.IsSmoothSection D) (hE : κ.IsSmoothSection E) :
    M0.l2Inner u σ = M0.l2Inner u (σ - (D + E)) + M0.l2Inner u D + M0.l2Inner u E := by
  have hC := (@Fact.out HasSmoothSectionCalculus _) M0.frameGeometry κ κ
  have h1 := (hC.isSmooth_inner hκ hu (hC.isSmoothSection_sub hσ (hC.isSmoothSection_add hD hE))).1
  have h2 := (hC.isSmooth_inner hκ hu hD).1
  have h3 := (hC.isSmooth_inner hκ hu hE).1
  unfold CompatibleMetric.l2Inner
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [← (orthonormalFrameMetric_hasIntegralProperties _).integral_add h1 h2, ← (orthonormalFrameMetric_hasIntegralProperties _).integral_add (isContinuous_add h1 h2) h3]
  congr 1; funext a x
  simp only [Pi.sub_apply, Pi.add_apply, inner_sub_right, inner_add_right]
  ring

end CutoffAdjointEstimates
end MonopoleEquations
