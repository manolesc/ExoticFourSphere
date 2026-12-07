import MonopoleEquations.LinearizationLimits.BlockProjectionConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} [Fact BlockWeightedExtensionIdentities]

theorem scaledMomentMap_blockProjectionCombination_comm (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) (τ : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap τ (blockProjectionCombination E k v) w = P.scaledMomentMap τ v (blockProjectionCombination E k w) :=
  (((@Fact.out BlockWeightedExtensionIdentities _) r s V P 0 hP E hE).2.2.2.1 k τ v w).1

theorem symmMomentTerm_eq_half_sub (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) (τ : GaugeFactor r s → ℝ) (Φ v : V) :
    symmScaledMomentMap P τ (blockProjectionCombination E k) Φ v = (1 / 2 : ℝ) • (P.scaledMomentMap τ (v + blockProjectionCombination E k Φ) (v + blockProjectionCombination E k Φ) -
      P.scaledMomentMap τ (v - blockProjectionCombination E k Φ) (v - blockProjectionCombination E k Φ)) := by
  rw [scaledMomentMap_polarization, smul_smul, symmScaledMomentMap, scaledMomentMap_blockProjectionCombination_comm hP hE]
  norm_num

theorem scaledMomentMap_blockProjectionCombination_eq_quarter_sub (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) (τ : GaugeFactor r s → ℝ) (Φ : V) :
    P.scaledMomentMap τ (blockProjectionCombination E k Φ) Φ = (1 / 4 : ℝ) • (P.scaledMomentMap τ (Φ + blockProjectionCombination E k Φ) (Φ + blockProjectionCombination E k Φ) -
      P.scaledMomentMap τ (Φ - blockProjectionCombination E k Φ) (Φ - blockProjectionCombination E k Φ)) := by
  rw [scaledMomentMap_polarization, smul_smul]
  have h := scaledMomentMap_blockProjectionCombination_comm hP hE k τ Φ Φ
  rw [← h, ← two_smul ℝ (P.scaledMomentMap τ (blockProjectionCombination E k Φ) Φ), smul_smul]
  norm_num

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
  [Fact WordValuesAreSections] [Fact ConvergentSectionsCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact BlockWeightedExtensionIdentities] [Fact OperatorsTendstoModGauge]
  {ι : Type} {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSectionsModGauge_matterField (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (cn n).matterField) c'.matterField := by
  rw [(gaugeAction_standardActions_eq h.1 (M t')).1]; exact h.2.2.1.tendsto_matterField

theorem tendstoSmoothLocally_deformationOperator_components (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (u n)) (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') :
    (∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (P.deformationOperator 0 ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (u n a) x).fst.snd)
      (fun x => (P.deformationOperator 0 ((M t').frame a) (c'.potential a) (c'.matterField a) (u' a) x).fst.snd)) ∧
    ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => P.groupAction (g n a x) (P.deformationOperator 0 ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (u n a) x).snd)
      (fun x => (P.deformationOperator 0 ((M t').frame a) (c'.potential a) (c'.matterField a) (u' a) x).snd) := by
  have hO := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2
  have hD := (hO.2.2.2.2 (fun _ => 0) 0 (fun n => (cn n).matterField) c'.matterField u u' tendsto_const_nhds
    (tendstoSectionsModGauge_matterField h)).2 (hu.mono fun n hn => hn.1) hc
  rw [(gaugeAction_standardActions_eq h.1 (M t')).2.2.2.2.2.1] at hD
  exact ⟨fun a => ((hD a).continuousLinearMap (orthogonalSumSnd _ _ ∘L orthogonalSumFst _ _)).congr_of_forall_eq (fun n x => rfl) (fun x => rfl),
    fun a => ((hD a).continuousLinearMap (orthogonalSumSnd _ _)).congr_of_forall_eq (fun n x => rfl) (fun x => rfl)⟩

theorem tendstoSectionsModGauge_add_smul_blockProjection (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {k : ι → Fin E.numBlocks → ℝ}
    {k' : Fin E.numBlocks → ℝ} (hk : Tendsto k (l : Filter ι) (𝓝 k')) {v : ι → 𝒜.LocalFamily V} {v' : 𝒜.LocalFamily V}
    (hv : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) v v') (sg : ℝ) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n a x => v n a x + sg • blockProjectionCombination E (k n) ((cn n).matterField a x))
      (fun a x => v' a x + sg • blockProjectionCombination E k' (c'.matterField a x)) := by
  have e := (gaugeAction_standardActions_eq h.1 (M t')).1
  rw [e] at hv ⊢
  intro a
  have h2 := tendstoSmoothLocally_const_smul sg (tendstoSmoothLocally_apply_of_tendsto (tendsto_blockProjectionCombination E hk) (h.2.2.1.tendsto_matterField a))
  refine ((hv a).add h2).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  dsimp only
  rw [map_add, map_smul]
  congr 2
  exact (groupAction_blockCombination_apply_comm hE (k n) _ _).symm

theorem tendstoSectionsModGauge_snd (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n a x => (u n a x).snd) (fun a x => (u' a x).snd) := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  rw [e.2.2.2.1] at hc
  rw [e.1]
  exact fun a => ((hc a).continuousLinearMap (orthogonalSumSnd _ _)).congr_of_forall_eq (fun n x => rfl) (fun x => rfl)

theorem tendstoSmoothLocally_scaledMomentMap_self (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {Ψ : ι → 𝒜.LocalFamily V} {Ψ' : 𝒜.LocalFamily V}
    (hΨ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) Ψ Ψ') (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (P.scaledMomentMap (τ n) (Ψ n a x) (Ψ n a x)))
      (fun x => P.scaledMomentMap τ' (Ψ' a x) (Ψ' a x)) := by
  have hO := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2
  have hQ := (hO.2.2.2.2 τ τ' Ψ Ψ' (fun _ => 0) 0 hτ hΨ).1
  rw [(gaugeAction_standardActions_eq h.1 (M t')).2.2.1] at hQ
  exact hQ a

theorem tendstoSmoothLocally_momentCrossTerm (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {k : ι → Fin E.numBlocks → ℝ}
    {k' : Fin E.numBlocks → ℝ} (hk : Tendsto k (l : Filter ι) (𝓝 k')) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {v : ι → 𝒜.LocalFamily V} {v' : 𝒜.LocalFamily V}
    (hv : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) v v') (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (symmScaledMomentMap P (τ n) (blockProjectionCombination E (k n)) ((cn n).matterField a x) (v n a x)))
      (fun x => symmScaledMomentMap P τ' (blockProjectionCombination E k') (c'.matterField a x) (v' a x)) := by
  have hp := tendstoSmoothLocally_scaledMomentMap_self h hτ (tendstoSectionsModGauge_add_smul_blockProjection h hE hk hv 1) a
  have hm := tendstoSmoothLocally_scaledMomentMap_self h hτ (tendstoSectionsModGauge_add_smul_blockProjection h hE hk hv (-1)) a
  refine (tendstoSmoothLocally_const_smul (1 / 2 : ℝ) (hp.sub hm)).congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · rw [symmMomentTerm_eq_half_sub h.1 hE, map_smul, map_sub]; simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]
  · rw [symmMomentTerm_eq_half_sub h.1 hE]; simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]

theorem tendstoSmoothLocally_scaledMomentMap_blockProjection (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {k : ι → Fin E.numBlocks → ℝ}
    {k' : Fin E.numBlocks → ℝ} (hk : Tendsto k (l : Filter ι) (𝓝 k')) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (P.scaledMomentMap (τ n) (blockProjectionCombination E (k n) ((cn n).matterField a x)) ((cn n).matterField a x)))
      (fun x => P.scaledMomentMap τ' (blockProjectionCombination E k' (c'.matterField a x)) (c'.matterField a x)) := by
  have hp := tendstoSmoothLocally_scaledMomentMap_self h hτ (tendstoSectionsModGauge_add_smul_blockProjection h hE hk (tendstoSectionsModGauge_matterField h) 1) a
  have hm := tendstoSmoothLocally_scaledMomentMap_self h hτ (tendstoSectionsModGauge_add_smul_blockProjection h hE hk (tendstoSectionsModGauge_matterField h) (-1)) a
  refine (tendstoSmoothLocally_const_smul (1 / 4 : ℝ) (hp.sub hm)).congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · rw [scaledMomentMap_blockProjectionCombination_eq_quarter_sub h.1 hE, map_smul, map_sub]; simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]
  · rw [scaledMomentMap_blockProjectionCombination_eq_quarter_sub h.1 hE]; simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]
end

end LinearizationConvergence
end MonopoleEquations
