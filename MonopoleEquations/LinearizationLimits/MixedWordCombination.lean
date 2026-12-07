import MonopoleEquations.LinearizationLimits.CutoffAdjointIntegralBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
def mixedWordCombination {N : ℕ} (v : Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (γ γ' : StandardInnerSpace N) : 𝒜.LocalFamily (DeformationDomainFiber r s V) :=
  fun a x => orthogonalSumMk (∑ i, γ i • v i a x).fst (∑ i, γ' i • v i a x).snd
def fstProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd (orthogonalSumFst _ _) 0
def sndProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd 0 (orthogonalSumSnd _ _)
end

omit [FiniteDimensional ℝ V] in
theorem orthogonalSumMk_fst_snd_eq_add (w w' : DeformationDomainFiber r s V) : orthogonalSumMk w.fst w'.snd = fstProjection w + sndProjection w' := by
  apply WithLp.ofLp_injective
  simp [fstProjection, sndProjection, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, orthogonalSumMk]

omit [FiniteDimensional ℝ V] in
theorem fst_sum_smul {N : ℕ} (c : StandardInnerSpace N) (A : Fin N → DeformationDomainFiber r s V) :
    (∑ i, c i • A i).fst = ∑ i, c i • (A i).fst := by
  change orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (∑ i, c i • A i) = _
  simp only [map_sum, map_smul]; rfl

omit [FiniteDimensional ℝ V] in
theorem snd_sum_smul {N : ℕ} (c : StandardInnerSpace N) (A : Fin N → DeformationDomainFiber r s V) :
    (∑ i, c i • A i).snd = ∑ i, c i • (A i).snd := by
  change orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (∑ i, c i • A i) = _
  simp only [map_sum, map_smul]; rfl

omit [FiniteDimensional ℝ V] in
theorem inner_mixedWordCombination {N : ℕ} (v : Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (γ γ' : StandardInnerSpace N) (w : DeformationDomainFiber r s V) (a : Fin 𝒜.numCharts)
    (x : RealFourSpace) : ⟪w, mixedWordCombination v γ γ' a x⟫ =
      ∑ i, γ i * ⟪w.fst, (v i a x).fst⟫ + ∑ i, γ' i * ⟪w.snd, (v i a x).snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp only [mixedWordCombination, orthogonalSumMk, fst_sum_smul, snd_sum_smul, inner_sum, inner_smul_right]
  rfl

theorem positiveGaugeAction_eq_domainFiberAction [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) (h : GaugeAmbientAlgebra r s)
    (w : DeformationDomainFiber r s V) : P.positiveGaugeAction h w = P.domainFiberTangentAction (1, 1, h) w := by
  have hT := ((@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B0 M0 hP).2.2.1.1
  rw [← hT]; rfl

theorem positiveGaugeAction_sum_smul [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) (h : GaugeAmbientAlgebra r s) {N : ℕ}
    (c : StandardInnerSpace N) (A : Fin N → DeformationDomainFiber r s V) : P.positiveGaugeAction h (∑ i, c i • A i) = ∑ i, c i • P.positiveGaugeAction h (A i) := by
  simp only [positiveGaugeAction_eq_domainFiberAction hP M0, map_sum, map_smul]

omit [FiniteDimensional ℝ V] in
theorem positiveGaugeAction_orthogonalSumMk (h : GaugeAmbientAlgebra r s) (A B : DeformationDomainFiber r s V) :
    P.positiveGaugeAction h (orthogonalSumMk A.fst B.snd) = orthogonalSumMk (P.positiveGaugeAction h A).fst (P.positiveGaugeAction h B).snd := rfl

theorem tendstoSectionsModGauge_mixedWordCombination [Fact AtlasPropertiesHold] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary)
    {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {ι : Type} {l : Ultrafilter ι} {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {N : ℕ} {v : ι → Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {v' : Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (γ γ' : StandardInnerSpace N) (h : ∀ i, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => v n i) (v' i)) :
    TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => mixedWordCombination (v n) γ γ') (mixedWordCombination v' γ γ') := by
  intro a
  have hU : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := (finiteAtlas_isAdmissible 𝒜).isOpen_chartImage _ S.finite_toSet.isClosed.isOpen_compl a
  have h1 := TendstoSmoothLocally.sum Finset.univ hU
    (fun i _ => (h i a).continuousLinearMap (γ i • ContinuousLinearMap.id ℝ (DeformationDomainFiber r s V)))
  have h2 := TendstoSmoothLocally.sum Finset.univ hU
    (fun i _ => (h i a).continuousLinearMap (γ' i • ContinuousLinearMap.id ℝ (DeformationDomainFiber r s V)))
  refine ((h1.continuousLinearMap fstProjection).add (h2.continuousLinearMap sndProjection)).congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · simp only [mixedWordCombination]
    rw [positiveGaugeAction_orthogonalSumMk, orthogonalSumMk_fst_snd_eq_add, positiveGaugeAction_sum_smul hP M0, positiveGaugeAction_sum_smul hP M0]
    simp
  · simp [mixedWordCombination, orthogonalSumMk_fst_snd_eq_add]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_sum {κ : Type} (t : Finset κ) {f : κ → 𝒜.LocalFamily ℝ} (h : ∀ i ∈ t, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun a x => ∑ i ∈ t, f i a x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (h i hi).1 a b x hx,
    fun a => continuousOn_finset_sum t fun i hi => (h i hi).2 a⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem components_isSmoothSection_of_isSmoothSection [Fact HasSmoothSectionCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [MeasurableSpace X] [BorelSpace X]
    (hP : P.IsQuaternionicUnitary) {B'' : LiftedPrincipalBundle P 𝒜} (Mt : CompatibleMetric B'') {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B''.positiveFieldCocycle.IsSmoothSection u) :
    B''.positiveActionCocycle.IsOrthogonalCocycle ∧ (B''.adjointCocycle.orthogonalSum (B''.selfDualCocycle B''.adjointCocycle)).IsOrthogonalCocycle ∧ B''.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
      (B''.adjointCocycle.orthogonalSum (B''.selfDualCocycle B''.adjointCocycle)).IsSmoothSection (fun a x => (u a x).snd) := by
  have hT := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B'' Mt hP
  have hPv : B''.positiveActionCocycle.IsOrthogonalCocycle := by rw [← hT.2.1.2.2.2.1]; exact hT.2.2.2 _ _ hT.1.2.2.2.1
  have hAd : B''.adjointCocycle.IsOrthogonalCocycle := by rw [← hT.2.1.1]; exact hT.2.2.2 _ _ hT.1.1
  have hSD : (B''.selfDualCocycle B''.adjointCocycle).IsOrthogonalCocycle := by rw [← hT.2.1.2.1]; exact hT.2.2.2 _ _ hT.1.2.1
  have hCA := (@Fact.out HasSmoothSectionCalculus _) Mt.frameGeometry B''.adjointCocycle (B''.selfDualCocycle B''.adjointCocycle)
  have hD := ((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B'' Mt hP).2.2.2.2.1 u |>.1 hu
  exact ⟨hPv, hCA.orthogonalSum_isOrthogonalCocycle hAd hSD, hD.1, hCA.isSmoothSection_pair hD.2.1 hD.2.2⟩

theorem l2Inner_mixedWordCombination [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B'' : LiftedPrincipalBundle P 𝒜}
    (Mt : CompatibleMetric B'') {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {N : ℕ} {v : Fin N → 𝒜.LocalFamily (DeformationDomainFiber r s V)} (γ γ' : StandardInnerSpace N)
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B''.positiveFieldCocycle.IsSmoothSection u) (hv : ∀ i, B''.positiveFieldCocycle.IsSmoothSection (v i)) :
    M0.l2Inner u (mixedWordCombination v γ γ') = ∑ i, γ i * M0.l2Inner (fun a x => (u a x).fst) (fun a x => (v i a x).fst) +
      ∑ i, γ' i * M0.l2Inner (fun a x => (u a x).snd) (fun a x => (v i a x).snd) := by
  obtain ⟨hPv, hsv, hu1, hu2⟩ := components_isSmoothSection_of_isSmoothSection hP Mt hu
  have hCP := (@Fact.out HasSmoothSectionCalculus _) M0.frameGeometry B''.positiveActionCocycle B''.positiveActionCocycle
  have hCS := (@Fact.out HasSmoothSectionCalculus _) M0.frameGeometry (B''.adjointCocycle.orthogonalSum (B''.selfDualCocycle B''.adjointCocycle))
    (B''.adjointCocycle.orthogonalSum (B''.selfDualCocycle B''.adjointCocycle))
  have hf : ∀ i ∈ Finset.univ, 𝒜.IsContinuous (fun a x => γ i * ⟪(u a x).fst, (v i a x).fst⟫) := fun i _ =>
    isContinuous_mul (isContinuous_const _) (hCP.isSmooth_inner hPv hu1 (components_isSmoothSection_of_isSmoothSection hP Mt (hv i)).2.2.1).1
  have hs : ∀ i ∈ Finset.univ, 𝒜.IsContinuous (fun a x => γ' i * ⟪(u a x).snd, (v i a x).snd⟫) := fun i _ =>
    isContinuous_mul (isContinuous_const _) (hCS.isSmooth_inner hsv hu2 (components_isSmoothSection_of_isSmoothSection hP Mt (hv i)).2.2.2).1
  unfold CompatibleMetric.l2Inner
  simp only [inner_mixedWordCombination]
  rw [(orthonormalFrameMetric_hasIntegralProperties _).integral_add (isContinuous_sum _ hf) (isContinuous_sum _ hs), (orthonormalFrameMetric_hasIntegralProperties _).integral_finset_sum _ hf, (orthonormalFrameMetric_hasIntegralProperties _).integral_finset_sum _ hs]
  simp only [(orthonormalFrameMetric_hasIntegralProperties _).integral_const_mul]

end CutoffAdjointEstimates
end MonopoleEquations
