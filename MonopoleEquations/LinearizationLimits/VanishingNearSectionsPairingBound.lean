import MonopoleEquations.LinearizationLimits.MixedWordCombinationPairingLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem isSourceValid_of_sibling [Fact SourcesAreSmoothSections] (hP : P.IsQuaternionicUnitary) (M0 : CompatibleMetric B) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B)
    {B'' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B'') : p.IsAdmissible B'' :=
  ⟨hp.1, fun i => (((@Fact.out SourcesAreSmoothSections _) r s V X P 𝒜 B M0 hP).2.1 _ (hp.2.1 i)).1 B'' h, hp.2.2.1,
    hp.2.2.2⟩

theorem isSmoothSection_orthogonalSumMk_fst_snd [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B'' : LiftedPrincipalBundle P 𝒜} (Mt : CompatibleMetric B'') {A E : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hA : B''.positiveFieldCocycle.IsSmoothSection A) (hE : B''.positiveFieldCocycle.IsSmoothSection E) :
    B''.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk (A a x).fst (E a x).snd) := by
  have hD := ((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B'' Mt hP).2.2.2.2.1
  exact (hD _).2 ⟨((hD A).1 hA).1, ((hD E).1 hE).2.1, ((hD E).1 hE).2.2⟩

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem eventually_abs_le_of_tendsto_zero {ι : Type} {l : Filter ι} {f : ι → ℝ} (h : Tendsto f l (𝓝 0)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in l, |f n| ≤ e := by
  have h2 : Tendsto (fun n => |f n|) l (𝓝 0) := by simpa using h.abs
  exact h2.eventually (ge_mem_nhds he)

theorem exists_tendstoVanishingNearSections_abs_l2Inner_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus]
    [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact ExistsPrimalDecomposition] [Fact ExistsTransportedSectionSequence]
    [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact CurvatureVolumeBounded] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections]
    {M : ℝ → CompatibleMetric B} (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Ultrafilter ι}
    {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V}
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (p : ThickeningChoice 𝒜 r s V) (b : ℝ) (hp : p.IsAdmissible B) (hC : BoundedAlongConvergentFamily l M Bn tn cn B' c' b)
    (hO : p.IsBlockwiseSurjective (B'.metric M t') c')
    (hw : ∀ i, (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) b) ∧
      TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i))
        ((B'.metric M t').wordValue p.shift c' (p.word i)))
    (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ)
    (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C)
    (hD : Tendsto (fun n => (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (u n))) l (𝓝 0))
    (hi : ∀ i, Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).fst)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).fst) l (𝓝 0) ∧
      Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).snd)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).snd) l (𝓝 0))
    (σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hσ : σ ∈ B'.1.positiveFieldCocycle.smoothSections) (hσS : 𝒜.VanishesNear S σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ σn, TendstoVanishingNearSections (l : Filter ι) S g P.domainFiberTangentAction Bn σn σ ∧
      ∀ᶠ n in (l : Filter ι), |(M (tn n)).l2Inner (u n) (σn n)| ≤ ε := by
  have hTS := (@Fact.out ExistsTransportedSectionSequence _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  have hSP := (@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  have hOC := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  have hT' := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  have hdomRep : IsQuotientOrthogonalRep P P.domainFiberTangentAction := hT'.1.2.2.2.2.2.1
  have htgtRep : IsQuotientOrthogonalRep P P.targetFiberTangentAction := hT'.1.2.2.2.2.2.2.1
  have gTWp : gaugeAction P.domainFiberTangentAction = P.positiveGaugeAction := hT'.2.2.1.1
  have kWp' : B'.1.associatedCocycle P.domainFiberTangentAction = B'.1.positiveFieldCocycle := hT'.2.1.2.2.2.2.2.1
  have htgt' : B'.1.associatedCocycle P.targetFiberTangentAction = B'.1.negativeFieldCocycle := hT'.2.1.2.2.2.2.2.2.1
  have kWp : ∀ n, (Bn n).1.associatedCocycle P.domainFiberTangentAction = (Bn n).1.positiveFieldCocycle := fun n =>
    ((@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP).2.1.2.2.2.2.2.1
  have htgt : ∀ n, (Bn n).1.associatedCocycle P.targetFiberTangentAction = (Bn n).1.negativeFieldCocycle := fun n =>
    ((@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP).2.1.2.2.2.2.2.2.1
  have hDG' := (@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  have hDGn := fun n => (@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
  have hcfg0 : (B'.metric M t').IsSmoothConfigurationSection c' := ⟨hR.limit_isConfiguration, hC.1⟩
  have hpB' : p.IsAdmissible B'.1 := isSourceValid_of_sibling hP (M t') hp B'.2.1
  obtain ⟨χ, hχ, γ, γ', hσeq⟩ :=
    (@Fact.out ExistsPrimalDecomposition _) r s V X P 𝒜 B'.1 (B'.metric M t') hP p c' hpB' hcfg0 hO σ hσ
  obtain ⟨K, hK, hcut⟩ := exists_l2NormSq_localDeformationAdjoint_cutoff_le hP (B'.metric M t') hR.limit_isConfiguration.isConnection hχ.1
  have hC1 : 0 < max C 0 + 1 := by positivity
  have hδ : 0 < ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) := by positivity
  obtain ⟨β, hβ, -, ⟨O, hOo, hSO, hβO⟩, hβ1, hβ2⟩ :=
    (@Fact.out PointsHaveZeroCapacity _) r s V X P 𝒜 B'.1 (B'.metric M t') hP S _ hδ
  have hCm := (@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.negativeFieldCocycle B'.1.negativeFieldCocycle
  have hβχ : (fun a x => 𝒜.localize β a x • χ a x) ∈ B'.1.negativeFieldCocycle.smoothSections :=
    ⟨hCm.isSmoothSection_smul ((finiteAtlas_isAdmissible 𝒜).isCompatible_localize β) ((finiteAtlas_isAdmissible 𝒜).isSmooth_localize hβ) hχ.1, fun a x hx => by simp [hχ.2 a x hx]⟩
  have hβχS : 𝒜.VanishesNear S (fun a x => 𝒜.localize β a x • χ a x) :=
    ⟨O, hOo, hSO, fun a x hx => by simp [FiniteAtlas.localize, hβO _ hx.2]⟩
  obtain ⟨χn, hχn⟩ := hTS (DeformationTargetFiber r s V) P.targetFiberTangentAction htgtRep _ (by rw [htgt']; exact hβχ) hβχS
  obtain ⟨σn, hσn⟩ := hTS (DeformationDomainFiber r s V) P.domainFiberTangentAction hdomRep σ (by rw [kWp']; exact hσ) hσS
  refine ⟨σn, hσn, ?_⟩
  obtain ⟨⟨Oχ, hOχ, hSOχ, hχev⟩, hχc⟩ := hχn
  obtain ⟨⟨Oσ, hOσ, hSOσ, hσev⟩, hσc⟩ := hσn
  have hIsCfg0 : ∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).IsSmoothConfigurationSection (cn n) :=
    (hev.and hC.2).mono fun n hn => ⟨hn.1.2, hn.2.1⟩
  have hpBn : ∀ n, p.IsAdmissible (Bn n).1 := fun n => isSourceValid_of_sibling hP (M t') hp (Bn n).2.1
  have hVS := fun n => (@Fact.out WordValuesAreSections _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
  have hVS' := (@Fact.out WordValuesAreSections _) r s V X P 𝒜 B'.1 (B'.metric M t') hP p.shift c' hp.1 hcfg0
  have hUn : ∀ᶠ n in (l : Filter ι), ∀ c : StandardInnerSpace p.numWords,
      (Bn n).1.positiveFieldCocycle.IsSmoothSection (p.wordCombination ((Bn n).metric M (tn n)) (cn n) c) :=
    hIsCfg0.mono fun n hn c => ((hVS n p.shift (cn n) hp.1 hn).2 p rfl (hpBn n) c).1
  have hWn : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection
      (mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ') :=
    hUn.mono fun n hn => isSmoothSection_orthogonalSumMk_fst_snd hP ((Bn n).metric M (tn n)) (hn γ) (hn γ')
  have hW' : B'.1.positiveFieldCocycle.IsSmoothSection (mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ') :=
    isSmoothSection_orthogonalSumMk_fst_snd hP (B'.metric M t') (hVS'.2 p rfl hpB' γ).1 (hVS'.2 p rfl hpB' γ').1
  have hWc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.domainFiberTangentAction)
      (fun n => mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ')
      (mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ') := by
    rw [gTWp]; exact tendstoSectionsModGauge_mixedWordCombination hP (M t') γ γ' fun i => (hw i).2
  have hDc := hOC.2.2.1 χn _ (hχev.mono fun n hn => hn.1.1.1) hχc
  have hDn : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n)) :=
    (hev.and hχev).mono fun n hn => by
      have := (hDGn n).2.2.2.2.2.2.2.2 _ hn.1.2.isConnection |>.2.2.2.1 (χn n) (by rw [← htgt n]; exact hn.2.1.1)
      rwa [metric_localDeformationAdjoint] at this
  have hD' : B'.1.positiveFieldCocycle.IsSmoothSection ((M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x)) := by
    have := hDG'.2.2.2.2.2.2.2.2 _ hR.limit_isConfiguration.isConnection |>.2.2.2.1 _ hβχ.1
    rwa [metric_localDeformationAdjoint] at this
  have hσsm : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection (σn n) := hσev.mono fun n hn => hn.1.1
  have hσ'sm : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection σ := by rw [kWp']; exact hσ.1
  have hDsm : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n)) :=
    hDn.mono fun n hn => by rw [kWp n]; exact hn
  have hD'sm : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection ((M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x)) := by
    rw [kWp']; exact hD'
  have hWsm : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection
      (mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ') :=
    hWn.mono fun n hn => by rw [kWp n]; exact hn
  have hW'sm : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection (mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ') := by
    rw [kWp']; exact hW'
  have hSD := hSP (DeformationDomainFiber r s V) P.domainFiberTangentAction hdomRep _ _ hDsm hD'sm hDc
  have hadd := (hSD.2.2.2 _ _ hWsm hW'sm hWc).1
  have hVsm : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
      mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ') :=
    (hDn.and hWn).mono fun n hn => by
      rw [kWp n]; exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle).isSmoothSection_add hn.1 hn.2
  have hV'sm : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection ((M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x) +
      mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ') := by
    rw [kWp']; exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle).isSmoothSection_add hD' hW'
  have hSσ := hSP (DeformationDomainFiber r s V) P.domainFiberTangentAction hdomRep σn σ hσsm hσ'sm hσc
  obtain ⟨Cσ, hCσ⟩ := (hSσ.2.1 Oσ hOσ hSOσ (hσev.mono fun n hn => hn.2)).2
  obtain ⟨CD, hCD⟩ := (hSD.2.1 Oχ hOχ hSOχ
    (hχev.mono fun n hn => localDeformationAdjoint_vanishOn_of_vanishOn hP (M (tn n)) (cn n).potential hOχ hn.2)).2
  have hbW := (Filter.eventually_all.2 fun i => (hw i).1).mono fun n hn => isNormBoundedBy_mixedWordCombination γ γ' hn
  have hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (σn n) (max Cσ (CD + (‖(fstProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ *
      ((∑ i, ‖γ i‖) * b) + ‖(sndProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ * ((∑ i, ‖γ' i‖) * b)))) ∧
      𝒜.IsNormBoundedBy ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
        mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ')
        (max Cσ (CD + (‖(fstProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ *
      ((∑ i, ‖γ i‖) * b) + ‖(sndProjection : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)‖ * ((∑ i, ‖γ' i‖) * b)))) :=
    ((hCσ.and hCD).and hbW).mono fun n hn => ⟨fun a x hx => (hn.1.1 a x hx).trans (le_max_left _ _),
      fun a x hx => ((norm_add_le _ _).trans (add_le_add (hn.1.2 a x hx) (hn.2 a x hx))).trans
        (le_max_right _ _)⟩
  have hlim := ((hSσ.2.2.2 _ _ hVsm hV'sm hadd).2.2 _ hb).2
  have hL : (M t').l2NormSq (σ - ((M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x) +
      mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ')) ≤
      K * (ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) + ε ^ 2 / (16 * (K + 1) * (max C 0 + 1))) := by
    have e : (M t').l2NormSq (σ - ((M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x) +
        mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ')) =
        (B'.metric M t').l2NormSq (fun a x => (B'.metric M t').localDeformationAdjoint c'.potential χ a x -
          (B'.metric M t').localDeformationAdjoint c'.potential (fun a x => 𝒜.localize β a x • χ a x) a x) := by
      rw [metric_l2NormSq]; unfold CompatibleMetric.l2NormSq
      apply (orthonormalFrameMetric_hasIntegralProperties _).integral_congr
      intro a x hx
      have h1 := hσeq a hx
      simp only [] at h1
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [h1, metric_localDeformationAdjoint, metric_localDeformationAdjoint]
      have e2 : orthogonalSumMk (p.wordCombination (B'.metric M t') c' γ a x).fst (p.wordCombination (B'.metric M t') c' γ' a x).snd =
          mixedWordCombination (fun i => (B'.metric M t').wordValue p.shift c' (p.word i)) γ γ' a x := rfl
      rw [e2]
      congr 2; abel
    rw [e]
    exact (hcut β hβ).trans (mul_le_mul_of_nonneg_left (add_le_add hβ1 hβ2) hK)
  have hlt : K * (ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) + ε ^ 2 / (16 * (K + 1) * (max C 0 + 1))) <
      ε ^ 2 / (4 * (max C 0 + 1)) := by
    have h1 : K * (ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) + ε ^ 2 / (16 * (K + 1) * (max C 0 + 1))) ≤
        (K + 1) * (ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) + ε ^ 2 / (16 * (K + 1) * (max C 0 + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (K + 1) * (ε ^ 2 / (16 * (K + 1) * (max C 0 + 1)) +
        ε ^ 2 / (16 * (K + 1) * (max C 0 + 1))) = ε ^ 2 / (8 * (max C 0 + 1)) := by
      field_simp; ring
    have h3 : ε ^ 2 / (8 * (max C 0 + 1)) < ε ^ 2 / (4 * (max C 0 + 1)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith
  have hev2 := hlim.eventually (gt_mem_nhds (hL.trans_lt hlt))
  have hSχ := hSP (DeformationTargetFiber r s V) P.targetFiberTangentAction htgtRep χn _ (hχev.mono fun n hn => hn.1.1)
    (by rw [htgt']; exact hβχ.1) hχc
  obtain ⟨Cχ, hCχ⟩ := (hSχ.2.1 Oχ hOχ hSOχ (hχev.mono fun n hn => hn.2)).2
  have hdt := tendsto_l2Inner_localDeformationAdjoint_zero hP hM χn u Cχ (((hev.and hu).and (hχev.and hCχ)).mono fun n hn =>
    ⟨hn.1.1.1, hn.1.1.2.isConnection, hn.1.2.1, by rw [← htgt n]; exact hn.2.1.1.1, hn.2.2⟩) hD
  have hvals : ∀ᶠ n in (l : Filter ι), ∀ i,
      (Bn n).1.positiveFieldCocycle.IsSmoothSection (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) :=
    hIsCfg0.mono fun n hn i => ((hVS n p.shift (cn n) hp.1 hn).1 (p.word i) ((hpBn n).2.1 i)).1.1
  have hwt := tendsto_l2Inner_mixedWordCombination_zero (tn := tn) (Bn := Bn) hP
    (fun n i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ' u
    ((hu.and hvals).mono fun n hn => ⟨hn.1.1, hn.2⟩) hi
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [hev2, hu, eventually_abs_le_of_tendsto_zero hdt hε4, eventually_abs_le_of_tendsto_zero hwt hε4, hσsm, hDn, hWn] with n h1 h2 h3 h4 h5 h6 h7
  have hval := (hDGn n).1
  have hCp := (@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle
  have h5' : (Bn n).1.positiveFieldCocycle.IsSmoothSection (σn n) := by rw [← kWp n]; exact h5
  rw [l2Inner_eq_sub_add_add (M (tn n)) hval h2.1 h5' h6 h7]
  have hsub : (Bn n).1.positiveFieldCocycle.IsSmoothSection (σn n - ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
      mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ')) := hCp.isSmoothSection_sub h5' (hCp.isSmoothSection_add h6 h7)
  have hR := abs_l2Inner_le (M (tn n)) hval h2.1 hsub
  have hR2 : √((M (tn n)).l2NormSq (u n)) * √((M (tn n)).l2NormSq (σn n - ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
      mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ'))) ≤ ε / 2 := by
    rw [← Real.sqrt_mul (l2NormSq_nonneg _ _), show ε / 2 = √((ε / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc _ ≤ (max C 0 + 1) * (ε ^ 2 / (4 * (max C 0 + 1))) :=
          mul_le_mul (h2.2.trans (by linarith [le_max_left C 0])) h1.le (l2NormSq_nonneg _ _) hC1.le
      _ = (ε / 2) ^ 2 := by field_simp; ring
  have ha := abs_add_le ((M (tn n)).l2Inner (u n) (σn n - ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
      mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ')) +
      (M (tn n)).l2Inner (u n) ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n)))
    ((M (tn n)).l2Inner (u n) (mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ'))
  have hb' := abs_add_le ((M (tn n)).l2Inner (u n) (σn n - ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n) +
      mixedWordCombination (fun i => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) γ γ')))
    ((M (tn n)).l2Inner (u n) ((M (tn n)).localDeformationAdjoint (cn n).potential (χn n)))
  linarith

end CutoffAdjointEstimates
end MonopoleEquations
