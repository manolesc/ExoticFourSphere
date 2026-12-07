import MonopoleEquations.LinearizationLimits.MomentMapConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
  [Fact WordValuesAreSections] [Fact ConvergentSectionsCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact BlockWeightedExtensionIdentities] [Fact OperatorsTendstoModGauge] [Fact WordValueTendstoModGauge]
  {ι : Type} {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSmoothLocally_wordValue_components (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {b : ℝ}
    (hBig : IsLargeShift M b p.shift) (hcfg : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧
      𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) (hΦ' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections) (γ2 : StandardInnerSpace p.numWords) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (p.wordCombination ((Bn n).metric M (tn n)) (cn n) γ2 a x).snd.snd)
      (fun x => (p.wordCombination (B'.metric M t') c' γ2 a x).snd.snd) ∧
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => P.groupAction (g n a x) (p.wordCombination ((Bn n).metric M (tn n)) (cn n) γ2 a x).fst)
      (fun x => (p.wordCombination (B'.metric M t') c' γ2 a x).fst) := by
  have hV : ∀ i, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => P.positiveGaugeAction (g n a x) (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x))
      ((B'.metric M t').wordValue p.shift c' (p.word i) a) := fun i =>
    (@Fact.out WordValueTendstoModGauge _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2 b p.shift hBig hcfg
      hΦ' (p.word i) (hp.2.1 i) a
  have hO : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := (h.2.2.1.tendsto_matterField a).isOpen
  have e1 : ∀ w : DeformationDomainFiber r s V, w.snd.snd = (orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _) w := fun w => rfl
  have e2 : ∀ w : DeformationDomainFiber r s V, w.fst = orthogonalSumFst _ _ w := fun w => rfl
  constructor
  · refine (TendstoSmoothLocally.sum Finset.univ hO fun i _ => tendstoSmoothLocally_const_smul (γ2 i) ((hV i).continuousLinearMap (orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _))).congr_of_forall_eq
      (fun n x => ?_) (fun x => ?_)
    · simp only [ThickeningChoice.wordCombination, e1, map_sum, map_smul]
      rfl
    · simp only [ThickeningChoice.wordCombination, e1, map_sum, map_smul]
  · refine (TendstoSmoothLocally.sum Finset.univ hO fun i _ => tendstoSmoothLocally_const_smul (γ2 i) ((hV i).continuousLinearMap (orthogonalSumFst _ _))).congr_of_forall_eq
      (fun n x => ?_) (fun x => ?_)
    · simp only [ThickeningChoice.wordCombination, e2, map_sum, map_smul]
      rfl
    · simp only [ThickeningChoice.wordCombination, e2, map_sum, map_smul]

theorem tendstoSectionsModGauge_equationLinearizationLocal (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {b : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) (hΦ' : B'.1.positiveActionCocycle.IsSmoothSection c'.matterField) {τ : ι → GaugeFactor r s → ℝ}
    {τ' : GaugeFactor r s → ℝ} (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)}
    {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (u n))
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') {ξ : ι → 𝒜.LocalFamily V} {ξ' : 𝒜.LocalFamily V}
    (hξ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.negativeAction) ξ ξ') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) (fun n => equationLinearizationLocal E ((Bn n).metric M (tn n)) (cn n) (τ n) (u n) (ξ n))
      (equationLinearizationLocal E (B'.metric M t') c' τ' u' ξ') := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  rw [e.2.2.2.2.1]
  rw [e.2.1] at hξ
  intro a
  obtain ⟨d1, d2⟩ := tendstoSmoothLocally_deformationOperator_components h hu hc
  have hk := tendsto_blockWeight hE (tendsto_blockSqNorms h hE hb hΦ')
  have ht1 := tendstoSmoothLocally_momentCrossTerm h hE hk hτ (tendstoSectionsModGauge_snd h hc) a
  refine (tendstoSmoothLocally_orthogonalSumMk ((d1 a).sub ht1) ((d2 a).sub (hξ a))).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  simp only [equationLinearizationLocal, orthogonalSumMk_fst, orthogonalSumMk_snd, map_sub]
  rfl

theorem tendstoSectionsModGauge_equationThickeningTerm (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hE : p.extension.IsAdmissible P)
    {b : ℝ} (hBig : IsLargeShift M b p.shift) (hcfg : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧
      𝒜.IsNormBoundedBy (cn n).matterField b ∧ 𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) (hΦ' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections)
    {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ} (hτ : Tendsto τ (l : Filter ι) (𝓝 τ'))
    {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (u n))
    (hu' : B'.1.configCocycle.IsSmoothSection u') (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') {K : ℝ}
    (hK : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) K) (γ2 : StandardInnerSpace p.numWords) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) (fun n => equationLinearizationWeightWord p ((Bn n).metric M (tn n)) (cn n) (τ n) (u n) γ2)
      (equationLinearizationWeightWord p (B'.metric M t') c' τ' u' γ2) := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  rw [e.2.2.2.2.1]
  intro a
  have hb := hcfg.mono fun n hn => hn.2.1
  have hk := tendsto_fderiv_blockWeight hE (tendsto_blockSqNorms h hE hb hΦ'.1) (tendsto_blockSqNormsDeriv h hE hb hΦ'.1 hu hu' hc hK)
  have ht2 := tendstoSmoothLocally_scaledMomentMap_blockProjection h hE hk hτ a
  have hU := (tendstoSmoothLocally_wordValue_components h hp hBig hcfg hΦ' γ2 a).1
  have h0 : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => P.groupAction (g n a x) (0 : V)) (fun _ => 0) :=
    (TendstoSmoothLocally.const (h.2.2.1.tendsto_matterField a).isOpen (0 : V)).congr_of_forall_eq (fun n x => (map_zero _).symm) (fun x => rfl)
  refine (tendstoSmoothLocally_orthogonalSumMk (ht2.add hU) h0).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  simp only [equationLinearizationWeightWord, orthogonalSumMk_fst, orthogonalSumMk_snd, map_add, map_zero]
  rfl

theorem tendstoSectionsModGauge_sub (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} {f k : ι → 𝒜.LocalFamily (EquationFibre r s V)}
    {f' k' : 𝒜.LocalFamily (EquationFibre r s V)} (hf : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) f f')
    (hk : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) k k') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) (fun n a x => f n a x - k n a x) (fun a x => f' a x - k' a x) := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  rw [e.2.2.2.2.1] at hf hk ⊢
  intro a
  refine ((hf a).sub (hk a)).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  have e1 : (f n a x - k n a x).fst = (f n a x).fst - (k n a x).fst := rfl
  have e2 : (f n a x - k n a x).snd = (f n a x).snd - (k n a x).snd := rfl
  simp only [e1, e2, map_sub, orthogonalSumMk_sub]

theorem tendstoSectionsModGauge_spinorLinearizationPrincipal (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B)
    {b : ℝ} (hBig : IsLargeShift M b p.shift) (hcfg : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧
      𝒜.IsNormBoundedBy (cn n).matterField b ∧ 𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) (hΦ' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections)
    {ξ : ι → 𝒜.LocalFamily V} {ξ' : 𝒜.LocalFamily V} (hξs : ∀ᶠ n in (l : Filter ι), (Bn n).1.negativeActionCocycle.IsSmoothSection (ξ n))
    (hξ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.negativeAction) ξ ξ') (γ : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => spinorLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (ξ n, γ))
      (spinorLinearizationPrincipal p (B'.metric M t') c' (ξ', γ)) := by
  have e := gaugeAction_standardActions_eq h.1 (M t')
  have hO := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2
  have hξ2 : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) ξ ξ' := by rw [e.1]; rw [e.2.1] at hξ; exact hξ
  have hD := (hO.2.2.2.1 ξ ξ' (hξs.mono fun n hn => hn.1) hξ2).2
  rw [e.1] at hD ⊢
  intro a
  have hU := (tendstoSmoothLocally_wordValue_components h hp hBig hcfg hΦ' γ.1 a).2
  refine ((hD a).sub hU).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  dsimp only [spinorLinearizationPrincipal]
  rw [map_sub]
  rfl

end LinearizationConvergence
end MonopoleEquations
