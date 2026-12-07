import MonopoleEquations.LinearizationLimits.CutoffLinearizationEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
  [Fact WordValuesAreSections] [Fact ConvergentSectionsCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]

theorem gaugeAction_standardActions_eq (hP : P.IsQuaternionicUnitary) (M0 : CompatibleMetric B) :
    (gaugeAction P.positiveAction = fun g v => P.groupAction g v) ∧ (gaugeAction P.negativeAction = fun g v => P.groupAction g v) ∧
    (gaugeAction selfDualTensorAction = fun (g : GaugeAmbientAlgebra r s) w => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w) ∧
    (gaugeAction P.configurationFibreAction = fun g u => orthogonalSumMk (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd)) ∧
    (gaugeAction P.equationFibreAction = fun g u => orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd)) ∧
    (gaugeAction P.gaugeSumNegativeAction = fun g u => orthogonalSumMk (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction g u.fst.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst.snd)) (P.groupAction g u.snd)) ∧
    gaugeAction P.domainFiberTangentAction = P.positiveGaugeAction ∧ gaugeAction P.targetFiberTangentAction = P.negativeGaugeAction := by
  obtain ⟨-, -, ⟨eWp, eWminus, eP, eM, -, eSD, -, eX, eY, eZ⟩, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B M0 hP
  exact ⟨eP, eM, eSD, eX, eY, eZ, eWp, eWminus⟩

theorem transitionCocycle_standardActions_eq (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) :
    B0.associatedCocycle P.positiveAction = B0.positiveActionCocycle ∧ B0.associatedCocycle P.negativeAction = B0.negativeActionCocycle ∧ B0.associatedCocycle selfDualTensorAction = B0.selfDualCocycle B0.adjointCocycle ∧ B0.associatedCocycle P.configurationFibreAction = B0.configCocycle ∧
    B0.associatedCocycle P.equationFibreAction = B0.equationCocycle ∧ B0.associatedCocycle P.gaugeSumNegativeAction = (B0.adjointCocycle.orthogonalSum (B0.selfDualCocycle B0.adjointCocycle)).orthogonalSum B0.negativeActionCocycle ∧ B0.associatedCocycle P.domainFiberTangentAction = B0.positiveFieldCocycle ∧
    B0.associatedCocycle P.targetFiberTangentAction = B0.negativeFieldCocycle := by
  obtain ⟨-, ⟨-, eSD, -, eP, eM, eWp, eWminus, eX, eY, eZ⟩, -, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B0 M0 hP
  exact ⟨eP, eM, eSD, eX, eY, eZ, eWp, eWminus⟩

theorem isCompatibleRep_standardActions (hP : P.IsQuaternionicUnitary) (M0 : CompatibleMetric B) : IsQuotientOrthogonalRep P (selfDualTensorAction (r := r) (s := s)) ∧ IsQuotientOrthogonalRep P P.positiveAction ∧
    IsQuotientOrthogonalRep P P.negativeAction ∧ IsQuotientOrthogonalRep P P.configurationFibreAction ∧ IsQuotientOrthogonalRep P P.equationFibreAction ∧ IsQuotientOrthogonalRep P P.gaugeSumNegativeAction ∧ IsQuotientOrthogonalRep P P.domainFiberTangentAction ∧ IsQuotientOrthogonalRep P P.targetFiberTangentAction := by
  obtain ⟨⟨-, hSD, -, hP', hM', hWp, hWminus, hX, hY, hZ⟩, -, -, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B M0 hP
  exact ⟨hSD, hP', hM', hX, hY, hZ, hWp, hWminus⟩

theorem norm_blockProjection_le {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) [Fact BlockWeightedExtensionIdentities] (hP : P.IsQuaternionicUnitary) (β : Fin E.numBlocks) (v : V) :
    ‖E.blockProjection β v‖ ≤ ‖v‖ := by
  have h := ((@Fact.out BlockWeightedExtensionIdentities _) r s V P 0 hP E hE).2.1 v
  have : ‖E.blockProjection β v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun β => ‖E.blockProjection β v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem groupAction_blockProjection_comm {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) (g : GaugeAmbientAlgebra r s) (v : V) :
    P.groupAction g (E.blockProjection β v) = E.blockProjection β (P.groupAction g v) := by
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, (hE.blocks.isEquivariantProjection β).2.2.2 g]

section
variable [Fact BlockWeightedExtensionIdentities] {ι : Type} {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSectionsModGauge_zero (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (ρ : GaugeAmbientAlgebra r s → W → W) (hρ : ∀ g, ρ g 0 = 0) :
    TendstoSectionsModGauge (l : Filter ι) S g ρ (fun _ _ _ => (0 : W)) (fun _ _ => 0) := fun a =>
  (TendstoSmoothLocally.const (h.2.2.1.tendsto_matterField a).isOpen (0 : W)).congr_of_forall_eq (fun n x => (hρ _).symm) (fun _ => rfl)

theorem tendstoSectionsModGauge_blockProjection_matterField (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n a x => E.blockProjection β ((cn n).matterField a x)) (fun a x => E.blockProjection β (c'.matterField a x)) := by
  rw [(gaugeAction_standardActions_eq h.1 (M t')).1]
  intro a
  exact ((h.2.2.1.tendsto_matterField a).continuousLinearMap (E.blockProjection β)).congr_of_forall_eq (fun n x => (groupAction_blockProjection_comm hE β _ _).symm) (fun x => rfl)

theorem tendstoSectionsModGauge_blockProjection_snd (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks)
    {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n a x => E.blockProjection β ((u n a x).snd)) (fun a x => E.blockProjection β (u' a x).snd) := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  rw [e.1]
  rw [e.2.2.2.1] at hu
  intro a
  exact ((hu a).continuousLinearMap (E.blockProjection β ∘L orthogonalSumSnd _ _)).congr_of_forall_eq (fun n x => (groupAction_blockProjection_comm hE β _ _).symm) (fun x => rfl)

theorem tendsto_blockSqNorms (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {b : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) (hΦ' : B'.1.positiveActionCocycle.IsSmoothSection c'.matterField) :
    Tendsto (fun n => E.blockSqNorms ((Bn n).metric M (tn n)) (cn n)) (l : Filter ι) (𝓝 (E.blockSqNorms (B'.metric M t') c')) := by
  have hP := h.1
  rw [tendsto_pi_nhds]
  intro β
  obtain ⟨-, hoP, -⟩ := isCompatibleRep_standardActions hP (M t')
  have hC := (@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have key := tendsto_l2NormSq_sub_of_tendstoSectionsModGauge h hoP (u := fun n a x => E.blockProjection β ((cn n).matterField a x)) (v := fun _ _ _ => (0 : V))
    (u' := fun a x => E.blockProjection β (c'.matterField a x)) (v' := fun _ _ => 0) (C := max b 0)
    (h.2.2.2.mono fun n hn => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]; exact isSmoothSection_blockProjection ((Bn n).metric M (tn n)) hE β hn.2.isSmoothSection)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).1]; exact isSmoothSection_blockProjection (B'.metric M t') hE β hΦ')
    (tendstoSectionsModGauge_blockProjection_matterField h hE β)
    (Eventually.of_forall fun n => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]
      exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry (Bn n).1.positiveActionCocycle (Bn n).1.positiveActionCocycle).isSmoothSection_zero)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).1]; exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle).isSmoothSection_zero)
    (tendstoSectionsModGauge_zero h _ fun g => by rw [(gaugeAction_standardActions_eq hP (M t')).1]; exact map_zero _)
    (hb.mono fun n hn => ⟨fun a x hx => (norm_blockProjection_le hE hP β _).trans ((hn a x hx).trans (le_max_left _ _)),
      fun a x _ => by simp⟩)
  convert key using 2
  · simp only [BlockWeightedExtension.blockSqNorms, LiftedPrincipalBundle.EquivalentOffFinite.metric, integral_ofSameSpinTransitions, CompatibleMetric.l2NormSq, Pi.sub_apply, sub_zero]
  · simp only [BlockWeightedExtension.blockSqNorms, LiftedPrincipalBundle.EquivalentOffFinite.metric, integral_ofSameSpinTransitions, CompatibleMetric.l2NormSq, Pi.sub_apply, sub_zero]

theorem tendsto_blockSqNormsDeriv (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {b : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) (hΦ' : B'.1.positiveActionCocycle.IsSmoothSection c'.matterField)
    {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (u n)) (hu' : B'.1.configCocycle.IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') {K : ℝ} (hK : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) K) :
    Tendsto (fun n => E.blockSqNormsDeriv ((Bn n).metric M (tn n)) (cn n) (u n)) (l : Filter ι)
      (𝓝 (E.blockSqNormsDeriv (B'.metric M t') c' u')) := by
  have hP := h.1
  rw [tendsto_pi_nhds]
  intro β
  obtain ⟨-, hoP, -⟩ := isCompatibleRep_standardActions hP (M t')
  have key := tendsto_l2Inner_of_tendstoSectionsModGauge h hoP (u := fun n a x => E.blockProjection β ((cn n).matterField a x)) (v := fun n a x => E.blockProjection β ((u n a x).snd))
    (u' := fun a x => E.blockProjection β (c'.matterField a x)) (v' := fun a x => E.blockProjection β (u' a x).snd) (C := max b K)
    (h.2.2.2.mono fun n hn => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]; exact isSmoothSection_blockProjection ((Bn n).metric M (tn n)) hE β hn.2.isSmoothSection)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).1]; exact isSmoothSection_blockProjection (B'.metric M t') hE β hΦ')
    (tendstoSectionsModGauge_blockProjection_matterField h hE β)
    (hu.mono fun n hn => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]
      exact isSmoothSection_blockProjection ((Bn n).metric M (tn n)) hE β (isSmoothSection_components_of_configCocycle hP ((Bn n).metric M (tn n)) hn).2)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).1]; exact isSmoothSection_blockProjection (B'.metric M t') hE β (isSmoothSection_components_of_configCocycle hP (B'.metric M t') hu').2)
    (tendstoSectionsModGauge_blockProjection_snd h hE β hc)
    ((hb.and hK).mono fun n hn => ⟨fun a x hx => (norm_blockProjection_le hE hP β _).trans ((hn.1 a x hx).trans
      (le_max_left _ _)), fun a x hx => (norm_blockProjection_le hE hP β _).trans ((norm_directSum_snd_le _).trans
      ((hn.2 a x hx).trans (le_max_right _ _)))⟩)
  convert key.const_mul 2 using 2
  · simp only [BlockWeightedExtension.blockSqNormsDeriv, LiftedPrincipalBundle.EquivalentOffFinite.metric, l2Inner_ofSameSpinTransitions]
  · simp only [BlockWeightedExtension.blockSqNormsDeriv, LiftedPrincipalBundle.EquivalentOffFinite.metric, l2Inner_ofSameSpinTransitions]
end

def blockProjectionCombination (E : BlockWeightedExtension V) (k : Fin E.numBlocks → ℝ) : V →L[ℝ] V := ∑ β, k β • E.blockProjection β

theorem tendsto_blockProjectionCombination {ι : Type} {l : Filter ι} (E : BlockWeightedExtension V) {k : ι → Fin E.numBlocks → ℝ} {k' : Fin E.numBlocks → ℝ}
    (hk : Tendsto k l (𝓝 k')) : Tendsto (fun n => blockProjectionCombination E (k n)) l (𝓝 (blockProjectionCombination E k')) :=
  tendsto_finset_sum _ fun β _ => (((continuous_apply β).tendsto _).comp hk).smul_const (E.blockProjection β)

theorem weight_eq_blockProjectionCombination_blockWeight (E : BlockWeightedExtension V) (ν : Fin E.numBlocks → ℝ) : E.weightOperator ν = blockProjectionCombination E (E.blockWeight ν) := rfl

theorem weightDeriv_eq_blockProjectionCombination_fderiv (E : BlockWeightedExtension V) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    E.weightDeriv M0 c u = blockProjectionCombination E (fun β => fderiv ℝ E.blockWeight (E.blockSqNorms M0 c) (E.blockSqNormsDeriv M0 c u) β) := rfl

theorem tendsto_blockWeight {ι : Type} {l : Filter ι} {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {ν : ι → Fin E.numBlocks → ℝ}
    {ν' : Fin E.numBlocks → ℝ} (hν : Tendsto ν l (𝓝 ν')) : Tendsto (fun n => E.blockWeight (ν n)) l (𝓝 (E.blockWeight ν')) :=
  (hE.contDiff_weight_constraint.1.continuous.tendsto _).comp hν

theorem tendsto_fderiv_blockWeight {ι : Type} {l : Filter ι} {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {ν d : ι → Fin E.numBlocks → ℝ}
    {ν' d' : Fin E.numBlocks → ℝ} (hν : Tendsto ν l (𝓝 ν')) (hd : Tendsto d l (𝓝 d')) :
    Tendsto (fun n => fun β => fderiv ℝ E.blockWeight (ν n) (d n) β) l (𝓝 fun β => fderiv ℝ E.blockWeight ν' d' β) := by
  have hF : Tendsto (fun n => fderiv ℝ E.blockWeight (ν n)) l (𝓝 (fderiv ℝ E.blockWeight ν')) :=
    ((hE.contDiff_weight_constraint.1.continuous_fderiv (by simp)).tendsto _).comp hν
  exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hF.prodMk_nhds hd)

end LinearizationConvergence
end MonopoleEquations
