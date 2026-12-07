import MonopoleEquations.NeckSplicingLimits.RootSplicingComponentProjections
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RootSplicingLimit

theorem gluing_at_root [Fact PointsHaveZeroCapacity] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible]
    [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact HasMetricConnectionCalculus] : BaseKernelTransplantExists := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT J _ ϖ' hϖ' η hη
  classical
  have hP : P.IsQuaternionicUnitary := hSet.isAdmissible
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hconv := hT.isSolutionFamilyLimit.tendstoModGauge
  have hcfg : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧ (𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration :=
    hT.bubbleTreeConvergence.eventually_time_mem_and_isSmoothConfiguration
  obtain ⟨⟨-, -, -, -, -, -, hnegEq₀, -⟩, ⟨-, -, -, -, -, -, hnegEq, -⟩, -, -⟩ :=
    (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  obtain ⟨-, ⟨-, -, -, -, -, -, hnegEq₁, -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 T.bundle.1 (T.bundle.metric 𝒟.metric T.configuration.time) hP
  obtain ⟨hWp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (𝒟.metric 0) hP
  obtain ⟨hWp', hnegSmooth, -, -, -, -, -, -, hpot'⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 T.bundle.1 (T.bundle.metric 𝒟.metric T.configuration.time) hP
  have hc'0 : (T.bundle.metric 𝒟.metric T.configuration.time).IsSmoothConfigurationSection T.configuration.configuration := ⟨hT.isSolutionFamilyLimit.isSolution_limit.isSmoothConfiguration, hT.isSolutionFamilyLimit.isSolution_limit.matterField_mem_smoothSections⟩
  obtain ⟨-, -, -, hDm', -⟩ := hpot' T.configuration.configuration.potential hc'0.1.isConnection
  have hcoc : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W), TransitionCocycle.SmoothSectionCalculus (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry κ κ := fun κ => (@Fact.out HasSmoothSectionCalculus _) (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry κ κ
  have hb1 : ∀ j, ∃ C, 0 ≤ C ∧ 𝒜.IsNormBoundedBy (ϖ' j).1 C := fun j =>
    exists_isNormBoundedBy_of_isSmoothSection (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry _ hnegSmooth _ (hϖ' j).1.1
  choose C1 hC1 hBd1 using hb1
  set K1 := ∑ j, C1 j with hK1def
  have hK10 : 0 ≤ K1 := Finset.sum_nonneg fun i _ => hC1 i
  have hK1 : ∀ j, 𝒜.IsNormBoundedBy (ϖ' j).1 K1 := fun j a x hx =>
    (hBd1 j a x hx).trans (Finset.single_le_sum (fun i _ => hC1 i) (Finset.mem_univ j))
  obtain ⟨Up, hUpdef⟩ : ∃ Up : J → 𝒜.LocalFamily (DeformationDomainFiber r s V), Up = fun j a x =>
    orthogonalSumMk (p.wordCombination (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (ϖ' j).2.1 a x).fst (p.wordCombination (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (ϖ' j).2.2 a x).snd := ⟨_, rfl⟩
  have hUpeq : ∀ j a, ∀ x ∈ 𝒜.chartTarget a, P.adjointChiralCodiffOperator ((T.bundle.metric 𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a) ((ϖ' j).1 a) x = Up j a x :=
    fun j a x hx => by rw [hUpdef]; exact sub_eq_zero.1 ((hϖ' j).2 a x hx)
  have hUpsm : ∀ j, T.bundle.1.positiveFieldCocycle.IsSmoothSection (Up j) := fun j =>
    (hcoc T.bundle.1.positiveFieldCocycle).isSmoothSection_congr (hDm' _ (hϖ' j).1.1) (fun a x hx => (hUpeq j a x hx).symm)
  have hb2 : ∀ j, ∃ C, 0 ≤ C ∧ 𝒜.IsNormBoundedBy (Up j) C := fun j => exists_isNormBoundedBy_of_isSmoothSection (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry _ hWp' _ (hUpsm j)
  choose C2 hC2 hBd2 using hb2
  set K2 := ∑ j, C2 j with hK2def
  have hK20 : 0 ≤ K2 := Finset.sum_nonneg fun i _ => hC2 i
  have hK2 : ∀ j, 𝒜.IsNormBoundedBy (Up j) K2 := fun j a x hx =>
    (hBd2 j a x hx).trans (Finset.single_le_sum (fun i _ => hC2 i) (Finset.mem_univ j))
  set vol := (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (fun _ _ => (1 : ℝ)) with hV0def
  set CR := 2 * K2 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K1) ^ 2 with hCRdef
  have hCR : 0 ≤ CR := by positivity
  set ε := min ((η / (4 * K1 ^ 2 + 1)) ^ 2 / (|vol| + 1)) (η ^ 2 / (2 * CR + 2)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨β, hβsm, hβ01, ⟨Oβ, hOβ, hSOβ, hβ0⟩, hn1, hn2⟩ :=
    (Fact.out : PointsHaveZeroCapacity) r s V X P 𝒜 T.bundle.1 (T.bundle.metric 𝒟.metric T.configuration.time) hP S ε hε
  obtain ⟨σ, hσdef⟩ : ∃ σ : J → 𝒜.LocalFamily (DeformationTargetFiber r s V), σ = fun j a x => 𝒜.localize β a x • (ϖ' j).1 a x :=
    ⟨_, rfl⟩
  have hσsm : ∀ j, T.bundle.1.negativeFieldCocycle.IsSmoothSection (σ j) := fun j => by
    rw [hσdef]; exact (hcoc T.bundle.1.negativeFieldCocycle).isSmoothSection_smul (hat.isCompatible_localize β) (hat.isSmooth_localize hβsm) (hϖ' j).1.1
  have hσsec : ∀ j, σ j ∈ (T.bundle.1.associatedCocycle P.targetFiberTangentAction).smoothSections := fun j => by
    rw [hnegEq₁]; exact ⟨hσsm j, fun a x hx => by simp [hσdef, (hϖ' j).1.2 a x hx]⟩
  have hσvan : ∀ j, 𝒜.VanishesNear S (σ j) := fun j => ⟨Oβ, hOβ, hSOβ, fun a x hx => by
    simp [hσdef, FiniteAtlas.localize, hβ0 _ hx.2]⟩
  have hTS := fun j => (Fact.out : ExistsTransportedSectionSequence) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
    (fun n => (z n).time) (fun n => (z n).configuration) T.bundle T.configuration.time T.configuration.configuration S g hconv hcfg (DeformationTargetFiber r s V) P.targetFiberTangentAction hnegEq₀
    (σ j) (hσsec j) (hσvan j)
  choose σn hσn using hTS
  choose Oj hOj hSOj hev using fun j => (hσn j).1
  have hev' : ∀ j, ∀ᶠ n in (l : Filter ι), σn j n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn (Oj j) (σn j n) := by
    intro j; simpa only [hnegEq] using hev j
  have hvol : 0 ≤ vol := (@Fact.out IntegralPropertiesHold _) (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry |>.integral_nonneg fun a x _ => zero_le_one
  have hI : (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (𝒜.localize fun q => 1 - β q) ≤ η / (4 * K1 ^ 2 + 1) := by
    obtain ⟨hI0, hI2⟩ := integral_one_sub_nonneg_and_sq_le (T.bundle.metric 𝒟.metric T.configuration.time) β hβsm.continuous hβ01
    have hn0 := l2NormSq_nonneg (T.bundle.metric 𝒟.metric T.configuration.time) (𝒜.localize fun q => 1 - β q)
    have h1 : (T.bundle.metric 𝒟.metric T.configuration.time).l2NormSq (𝒜.localize fun q => 1 - β q) * vol ≤ ε * (|vol| + 1) :=
      (mul_le_mul_of_nonneg_right hn1 hvol).trans
        (mul_le_mul_of_nonneg_left (by linarith [le_abs_self vol]) hε.le)
    have h2 : ε * (|vol| + 1) ≤ (η / (4 * K1 ^ 2 + 1)) ^ 2 := by
      have := min_le_left ((η / (4 * K1 ^ 2 + 1)) ^ 2 / (|vol| + 1)) (η ^ 2 / (2 * CR + 2))
      rw [← hεdef] at this
      rwa [le_div_iff₀ (by positivity)] at this
    have h3 : 0 ≤ η / (4 * K1 ^ 2 + 1) := by positivity
    nlinarith
  have hIη : 2 * K1 ^ 2 * (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (𝒜.localize fun q => 1 - β q) ≤ η / 2 := by
    have h1 : 2 * K1 ^ 2 * (η / (4 * K1 ^ 2 + 1)) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans h1
  refine ⟨⋂ j, Oj j, isOpen_iInter_of_finite hOj, subset_iInter hSOj, ?_⟩
  have E1 : ∀ᶠ n in (l : Filter ι), ∀ j, σn j n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn (Oj j) (σn j n) :=
    Filter.eventually_all.2 hev'
  have hval : ∀ i, ∀ w ∈ (p.word i).subwords, TendstoSectionsModGauge l S g P.positiveGaugeAction
      (fun n => (𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) ((T.bundle.metric 𝒟.metric T.configuration.time).wordValue p.shift T.configuration.configuration w) := hT.isSolutionFamilyLimit.tendsto_wordValues
  have hsol : ∀ᶠ n in (l : Filter ι), (z n).configuration.matterField ∈ B.positiveActionCocycle.smoothSections ∧
      ∀ i, ∀ w ∈ (p.word i).subwords, 𝒜.IsNormBoundedBy ((𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) κ :=
    hT.isJetBoundedFamily.mono fun n hn => ⟨hn.1.matterField_mem_smoothSections, hn.2.2.2.2.2.2.2⟩
  have EA : ∀ᶠ n in (l : Filter ι), ∀ j, p.IsApproximateKernelElement (𝒟.metric (z n).time) (z n).configuration η (σn j n, (ϖ' j).2) := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨hsmn, hsm', hlim⟩ := isSmoothSection_and_tendsto_norm_thickenedMap hP 𝒟.isSmoothFamily_metric hconv hcfg p hT.thickening_isAdmissible κ hsol hc'0 hval (σn j) (σ j)
      (Oj j) (hOj j) (hSOj j) (hev' j) (hσsm j) (hσn j).2 (ϖ' j).2
    have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖p.thickenedAdjointOperator (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (σ j, (ϖ' j).2) a x‖ ≤
        K2 * (1 - 𝒜.localize β a x) + ((∑ i, ‖P.adjointDeformationSymbol i‖) * K1) * ‖covariantDeriv ((T.bundle.metric 𝒟.metric T.configuration.time).frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ := by
      intro a x hx
      have eσ : σ j = fun a y => 𝒜.localize β a y • (ϖ' j).1 a y := by rw [hσdef]
      rw [eσ]
      have hβd : DifferentiableAt ℝ (𝒜.localize β a) x :=
        ((hat.isSmooth_localize hβsm a).contDiffAt ((hat.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
      have hσd : DifferentiableAt ℝ ((ϖ' j).1 a) x :=
        (((hϖ' j).1.1.1 a).contDiffAt ((hat.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
      have hU1 := hUpeq j a x hx
      have hU2 := hK2 j a x hx
      rw [hUpdef] at hU1 hU2
      have hb : 0 ≤ 𝒜.localize β a x ∧ 𝒜.localize β a x ≤ 1 := hβ01 _
      have h := norm_thickenedAdjointOperator_smul_le hP (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration p (𝒜.localize β) (ϖ' j).1 (ϖ' j).2 a x hβd hσd hU1 hb K1 K2
        (hK1 j a x hx) hU2
      exact h
    have hcf : 𝒜.IsContinuous fun a x => ‖p.thickenedAdjointOperator (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (σ j, (ϖ' j).2) a x‖ ^ 2 :=
      ((hcoc T.bundle.1.positiveFieldCocycle).isSmooth_norm_sq hWp' hsm').2.1
    have hrb := l2NormSq_le_of_norm_le_cutoff_add_covariantDeriv (T.bundle.metric 𝒟.metric T.configuration.time) _ hcf β hβsm K2 _ hpt hβ01
    have hR' : (T.bundle.metric 𝒟.metric T.configuration.time).l2NormSq (p.thickenedAdjointOperator (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (σ j, (ϖ' j).2)) < η ^ 2 :=
      lt_sq_of_le_mul_add_mul_of_le hrb hn1 hn2 rfl hη (min_le_right _ _)
    filter_upwards [hsmn, hlim.eventually (gt_mem_nhds hR'), hev' j] with n hs hn hsec
    exact ⟨hsec.1, fun u hu => sq_l2Inner_le_mul_l2OneNormSq_of_l2NormSq_le _ hWp _ hs η hn.le _ u hu.1⟩
  obtain ⟨⟨-, -, -, -, oM, -⟩, ⟨-, -, -, -, kM', -⟩, -, hvalid'⟩ :=
    (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 T.bundle.1 (T.bundle.metric 𝒟.metric T.configuration.time) hP
  have hMV' : T.bundle.1.negativeActionCocycle.IsOrthogonalCocycle := kM' ▸ hvalid' V P.negativeAction oM
  obtain ⟨-, -, hTgV', -, -, hnegDom, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 T.bundle.1 (T.bundle.metric 𝒟.metric T.configuration.time) hP
  have EG1 : ∀ᶠ n in (l : Filter ι), ∀ i j, |(𝒟.metric (z n).time).spinorBlockInner (σn i n, (ϖ' i).2) (σn j n, (ϖ' j).2) -
      (T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j)| ≤ η := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hT1 := tendsto_l2Inner_fst hP 𝒟.isSmoothFamily_metric hconv hcfg (σn i) (σn j) (σ i) (σ j) (Oj i) (Oj j) (hev' i)
      (hev' j) (hOj i) (hOj j) (hSOj i) (hSOj j) (hσsm i) (hσsm j) (hσn i).2 (hσn j).2
    rw [← metric_l2Inner T.bundle 𝒟.metric T.configuration.time] at hT1
    have e1 : ∀ j, (fun a x => (σ j a x).fst) = fun a x => 𝒜.localize β a x • ((ϖ' j).1 a x).fst :=
      fun j => by funext a x; simp only [hσdef, WithLp.smul_fst]
    have hL : |(T.bundle.metric 𝒟.metric T.configuration.time).l2Inner (fun a x => (σ i a x).fst) (fun a x => (σ j a x).fst) -
        (T.bundle.metric 𝒟.metric T.configuration.time).l2Inner (fun a x => ((ϖ' i).1 a x).fst) (fun a x => ((ϖ' j).1 a x).fst)| ≤
        η / 2 := by
      rw [e1 i, e1 j]
      refine le_trans (tendsto_l2Inner_cutoff_smul _ β hβsm.continuous hβ01 _ _ ?_ K1 ?_ ?_) hIη
      · exact ((hcoc T.bundle.1.negativeActionCocycle).isSmooth_inner hMV' ((hnegDom _).1 (hϖ' i).1.1).1
          ((hnegDom _).1 (hϖ' j).1.1).1).1
      · exact fun a x hx => (WithLp.norm_fst_le _ _).trans (hK1 i a x hx)
      · exact fun a x hx => (WithLp.norm_fst_le _ _).trans (hK1 j a x hx)
    filter_upwards [hT1.eventually (Metric.ball_mem_nhds _ (half_pos hη))] with n hn
    rw [Real.dist_eq] at hn
    unfold CompatibleMetric.spinorBlockInner
    exact abs_sub_lt_of_abs_sub_lt_half hn hL
  have EG2 : ∀ᶠ n in (l : Filter ι), ∀ i j, |(𝒟.metric (z n).time).formBlockInner (σn i n, (ϖ' i).2) (σn j n, (ϖ' j).2) -
      (T.bundle.metric 𝒟.metric T.configuration.time).formBlockInner (ϖ' i) (ϖ' j)| ≤ η := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hT1 := tendsto_l2Inner_snd hP 𝒟.isSmoothFamily_metric hconv hcfg (σn i) (σn j) (σ i) (σ j) (Oj i) (Oj j) (hev' i)
      (hev' j) (hOj i) (hOj j) (hSOj i) (hSOj j) (hσsm i) (hσsm j) (hσn i).2 (hσn j).2
    rw [← metric_l2Inner T.bundle 𝒟.metric T.configuration.time] at hT1
    have e1 : ∀ j, (fun a x => (σ j a x).snd) = fun a x => 𝒜.localize β a x • ((ϖ' j).1 a x).snd :=
      fun j => by funext a x; simp only [hσdef, WithLp.smul_snd]
    have hL : |(T.bundle.metric 𝒟.metric T.configuration.time).l2Inner (fun a x => (σ i a x).snd) (fun a x => (σ j a x).snd) -
        (T.bundle.metric 𝒟.metric T.configuration.time).l2Inner (fun a x => ((ϖ' i).1 a x).snd) (fun a x => ((ϖ' j).1 a x).snd)| ≤
        η / 2 := by
      rw [e1 i, e1 j]
      refine le_trans (tendsto_l2Inner_cutoff_smul _ β hβsm.continuous hβ01 _ _ ?_ K1 ?_ ?_) hIη
      · exact ((hcoc T.bundle.1.cotangentAdjointCocycle).isSmooth_inner hTgV' ((hnegDom _).1 (hϖ' i).1.1).2
          ((hnegDom _).1 (hϖ' j).1.1).2).1
      · exact fun a x hx => (WithLp.norm_snd_le _ _).trans (hK1 i a x hx)
      · exact fun a x hx => (WithLp.norm_snd_le _ _).trans (hK1 j a x hx)
    filter_upwards [hT1.eventually (Metric.ball_mem_nhds _ (half_pos hη))] with n hn
    rw [Real.dist_eq] at hn
    unfold CompatibleMetric.formBlockInner
    exact abs_sub_lt_of_abs_sub_lt_half hn hL
  filter_upwards [E1, EA, EG1, EG2] with n h1 hA hG1 hG2
  refine ⟨fun j => (σn j n, (ϖ' j).2), fun j => ⟨hA j, fun a x hx => (h1 j).2 a x ⟨hx.1, ?_⟩⟩,
    fun i j => ⟨hG1 i j, hG2 i j⟩⟩
  exact mem_iInter.1 hx.2 j

end RootSplicingLimit
end MonopoleEquations
