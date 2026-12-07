import MonopoleEquations.LinearizationLimits.SpinorLinearizationLimitBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LinearizationConvergence in
theorem linearization_limit_estimate_holds [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact WordValueTendstoModGauge]
    [Fact WordValuesAreSections] [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact StandardRepresentationsCompatible] [Fact BlockWeightedExtensionIdentities] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus] : LinearizationTestSectionsConverge := by
  unfold LinearizationTestSectionsConverge ForallTendstoModGauge ForallSmoothMetricPath
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev p b κ γ γF τ τ' hp hpx
    hBig hΦ' hLB hγ hγF hτ hDΦ hD' u' hu' ξ' hξ' y' hy' hyv h' hh' hhv hY hH yn hn hyn hhn ε hε
  have h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g := ⟨hP, hM, hR, hev⟩
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  set M' := B'.metric M t'
  obtain ⟨hoSD, hoP, hoM, hoX, -, -, -, -⟩ := isCompatibleRep_standardActions hP (M t')
  have hc' : M'.IsSmoothConfigurationSection c' := ⟨hR.limit_isConfiguration, hΦ'⟩
  have hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b := hLB.mono fun n hn => hn.isNormBoundedBy_and_curvature_le.1
  have hΦb : 𝒜.IsNormBoundedBy c'.matterField b := isNormBoundedBy_of_tendstoSectionsModGauge h hoP (u := fun n => (cn n).matterField)
    (hev.mono fun n hn => by rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]; exact hn.2.isSmoothSection)
    (by rw [(transitionCocycle_standardActions_eq hP M').1]; exact hR.limit_isConfiguration.isSmoothSection) (tendstoSectionsModGauge_matterField h) hb
  have hFc := ((@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev).1
  have hFb : 𝒜.IsNormBoundedBy ((M t').localSelfDualCurvature c'.potential) b := isNormBoundedBy_of_tendstoSectionsModGauge h hoSD (u := fun n => (M (tn n)).localSelfDualCurvature (cn n).potential)
    (hev.mono fun n hn => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.1]
      exact ((@Fact.out HasSmoothOperations _) ((Bn n).metric M (tn n)) (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_selfDualFieldStrength hn.2.isConnection)
    (by rw [(transitionCocycle_standardActions_eq hP M').2.2.1]; exact ((@Fact.out HasSmoothOperations _) M' (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_selfDualFieldStrength hR.limit_isConfiguration.isConnection)
    hFc (hLB.mono fun n hn => hn.isNormBoundedBy_and_curvature_le.2.1)
  have hLB' : LinearizationBounds M p b (max (max κ ‖τ'‖) ((M t').l2NormSq ((M t').localCurvature c'.potential))) B' ⟨t', c', 0, 0⟩ τ' := by
    refine ⟨isClosed_Icc.mem_of_tendsto hR.tendsto_time (hev.mono fun n hn => hn.1), hc', ⟨hΦb, hFb, le_max_right _ _⟩,
      ⟨by simp, by simp, (le_max_right _ _).trans (le_max_left _ _)⟩, fun a x hx => ?_⟩
    have hev0 : P.chiralOperator ((M t').frame a) (c'.potential a) (c'.matterField a) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((hA.isOpen_chartTarget a).mem_nhds hx) fun y hy => hD' a y hy
    simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_eq_zero_of_eventuallyEq_zero _ _ _ hev0, neg_zero]
    simp [ThickeningChoice.wordCombination]
  obtain ⟨KY, hKY⟩ := exists_l2NormSq_equationLinearization_cutoff_sub_le hP hM hp hpx hBig hLB' hu' hξ' hy'.1 hY
  obtain ⟨KH, hKH⟩ := exists_l2NormSq_spinorLinearizationPrincipal_cutoff_sub_le hP hp hc' hD' u' hξ' hh'.1 hH
  have hden : 0 < 16 * (|KY| + |KH| + 1) := by positivity
  set ε₀ := ε / (16 * (|KY| + |KH| + 1))
  have hε₀ : 0 < ε₀ := div_pos hε hden
  have hεε : (|KY| + |KH| + 1) * ε₀ = ε / 16 := by
    simp only [ε₀]; field_simp
  have hKY' : KY * ε₀ < ε / 4 := by
    have : KY * ε₀ ≤ (|KY| + |KH| + 1) * ε₀ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self KY, abs_nonneg KH]) hε₀.le
    linarith
  have hKH' : KH * ε₀ < ε / 4 := by
    have : KH * ε₀ ≤ (|KY| + |KH| + 1) * ε₀ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self KH, abs_nonneg KY]) hε₀.le
    linarith
  obtain ⟨β, hβ, hβ01, ⟨O, hO, hSO, hβ0⟩, h1, h2⟩ := (@Fact.out PointsHaveZeroCapacity _) r s V X P 𝒜 B (M t') hP S ε₀ hε₀
  have hvanX : 𝒜.VanishesNear S (fun a x => 𝒜.localize β a x • u' a x) :=
    ⟨O, hO, hSO, fun a x hx => by simp [FiniteAtlas.localize, hβ0 _ hx.2]⟩
  have hvanM : 𝒜.VanishesNear S (fun a x => 𝒜.localize β a x • ξ'.1 a x) :=
    ⟨O, hO, hSO, fun a x hx => by simp [FiniteAtlas.localize, hβ0 _ hx.2]⟩
  have hwu : (fun a x => 𝒜.localize β a x • u' a x) ∈ B'.1.configCocycle.smoothSections := localize_smul_mem_smoothSections M'.frameGeometry hβ hu'
  have hwξ : (fun a x => 𝒜.localize β a x • ξ'.1 a x) ∈ B'.1.negativeActionCocycle.smoothSections := localize_smul_mem_smoothSections M'.frameGeometry hβ hξ'
  obtain ⟨un, hun⟩ := (@Fact.out ExistsTransportedSectionSequence _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
    (ConfigurationFibre r s V) P.configurationFibreAction hoX _ (by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.1]; exact hwu) hvanX
  obtain ⟨ξn, hξn⟩ := (@Fact.out ExistsTransportedSectionSequence _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
    V P.negativeAction hoM _ (by rw [(transitionCocycle_standardActions_eq hP M').2.1]; exact hwξ) hvanM
  have hYl := hKY β hβ hβ01 ε₀ h1 h2
  have hHl := hKH β hβ ε₀ h1 h2
  have hY1 := eventually_l2NormSq_equationLinearization_sub_le h hp hpx hBig hLB hγF hτ hΦ' hwu hun hwξ hξn ξ'.2 hy' hyn (L := ε / 4)
    (lt_of_le_of_lt hYl hKY')
  have hH1 := eventually_l2NormSq_spinorLinearization_sub_le h hp hpx hBig hLB hγ hDΦ hΦ' hwu hun hwξ hξn ξ'.2 hh' hhn (L := ε / 4)
    (lt_of_le_of_lt hHl hKH')
  filter_upwards [hY1, hH1, eventually_mem_smoothSections_of_tendstoVanishingNear h hun, eventually_mem_smoothSections_of_tendstoVanishingNear h hξn] with n hn1 hn2 hun' hξn'
  refine ⟨un n, ?_, (ξn n, ξ'.2), ?_, ?_, ?_⟩
  · rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.1] at hun'
  · rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.1] at hξn'
  · linarith
  · linarith

instance instFactLinearizationTestSectionsConverge
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact WordValueTendstoModGauge]
    [Fact WordValuesAreSections] [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact StandardRepresentationsCompatible] [Fact BlockWeightedExtensionIdentities] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus] :
    Fact LinearizationTestSectionsConverge := ⟨linearization_limit_estimate_holds⟩

end MonopoleEquations
