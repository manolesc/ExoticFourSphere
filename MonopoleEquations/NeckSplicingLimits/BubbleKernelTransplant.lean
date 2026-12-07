import MonopoleEquations.NeckSplicingLimits.LocalUnitaryGaugeExistence
import MonopoleEquations.NeckSplicingLimits.BubbleKernelCutoff
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open BubbleRescaling

theorem bubbleKernelTransplantExists [Fact RescalingNaturality] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] [hVF : Fact CoordinatePotentialComparison] [hCT : Fact BubbleTreeCombinatorics]
    [hBE : Fact BubbleKernelCutoffEstimate] [hSC : Fact TendstoSmoothLocallyProperties] [Fact ExtensionByZeroProperties] [hDG : Fact DeformationOperatorGlobalProperties] [hMA : Fact IntegralPropertiesHold]
    [hAA : Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [hSG : Fact UniformL4Bound] : BubbleKernelTransplantExists := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ hT v J _ ψ hψ η hη
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  set a := T.chartIndex v with ha
  obtain ⟨-, hSconv, hkids, -, -⟩ := hCT.out r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hT.bubbleTreeConvergence
  obtain ⟨hKfin, hbase, -⟩ := hkids v
  have hscl := hT.bubbleTreeConvergence.isBlowUpSequenceAt v
  have hvc := hT.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom v
  have hFam := hT.isJetBoundedFamily
  have hpotev : ∀ᶠ n in (l : Filter ι), (𝒟.metric (z n).time).IsConnection (z n).configuration.potential ∧ (z n).time ∈ Icc (-1 : ℝ) 2 := by
    filter_upwards [hFam] with n hn using ⟨hn.1.isSmoothConfiguration.isConnection, hn.2.1⟩
  have hAev : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (potentialSeq z a n) (𝒜.chartTarget a) := by
    filter_upwards [hpotev] with n hn using hn.1.smooth a
  obtain ⟨-, -, hrfr, hmaps, -⟩ := hVF.out.2 r s V P (fun _ => 0) hP ι l (𝒜.chartTarget a) (frameSeq 𝒟 z a)
    ((𝒟.metric T.configuration.time).frame a) (potentialSeq z a) (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v) ((𝒟.metric T.configuration.time).frame_isSmoothOn a) hbase
    (hSconv a) hAev hscl
  have hKo : IsOpen (T.childAttachPoints v)ᶜ := hKfin.isClosed.isOpen_compl
  have hrfrK := ((hSC.out ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ _ _).1 (l : Filter ι) hrfr).2.2.2.2 _ (subset_univ _) hKo
  obtain ⟨CS, hCS⟩ := hSG.out r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric
  set η' := η / (max CS 0 + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨β, hβs, hβc, hβK, hev⟩ := hBE.out r s V P (fun _ => 0) hP ι l (T.childAttachPoints v)
    (fun n => rescaledFrame (frameSeq 𝒟 z a n) (zv v n) (lam v n) (T.spinFrame v))
    (fun n => gaugeTransform (rescaledFrame (frameSeq 𝒟 z a n) (zv v n) (lam v n) (T.spinFrame v)) (gv v n)
      (rescaledPotential (frameSeq 𝒟 z a n) (potentialSeq z a n) (zv v n) (lam v n) (T.spinFrame v)))
    (T.bubble v).potential J ψ hKfin (hT.bubbleTreeConvergence.bubble_isSmoothAntiSelfDual v).contDiff_potential hrfrK hvc.tendstoSmoothLocally_gaugeTransform hψ η' hη'0
  refine ⟨tsupport β, hβK, hβc, ?_⟩
  obtain ⟨O₀, hO₀, hQO₀, hUn⟩ := exists_isOpen_isSmoothUnitaryOn_of_isCompact hvc.eventuallyUnitaryLocally_gauge hβc hβK
  obtain ⟨R, hR⟩ := hβc.isBounded.subset_ball (0 : RealFourSpace)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 ((hAA.out 𝒜).isOpen_chartTarget a) _ hbase
  set O := O₀ ∩ ball (0 : RealFourSpace) R with hOdef
  have hO : IsOpen O := hO₀.inter isOpen_ball
  have hQO : tsupport β ⊆ O := subset_inter hQO₀ hR
  filter_upwards [hev, hmaps ρ hρ R, hUn, hpotev] with n hBEn hMn hUnn hpn
  have H : RescalingHypotheses ((𝒟.metric (z n).time).frame a) (𝒜.chartTarget a) O ((z n).configuration.potential a) (zv v n) (lam v n) (T.spinFrame v) (gv v n) :=
    ⟨(𝒟.metric (z n).time).frame_isSmoothOn a, hpn.1.smooth a, hMn.1, hscl.scale_pos n, hscl.norm_rotation_eq_one.1, hscl.norm_rotation_eq_one.2, hO,
      fun y hy => hρU (hMn.2 hy.2), ⟨hUnn.contDiffOn.mono inter_subset_left,
        fun y hy => hUnn.mem_unitary y hy.1⟩⟩
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := hscl.scale_pos n
  set rm := rescalingMap ((𝒟.metric (z n).time).frame a) (zv v n) (lam v n) (T.spinFrame v) with hrm
  have hLc : IsCompact (rm '' tsupport β) := hβc.image (contDiff_rescalingMap _ _ _ _).continuous
  have hLU : rm '' tsupport β ⊆ 𝒜.chartTarget a := by rintro _ ⟨y, hy, rfl⟩; exact H.mapsTo_rescalingMap (hQO hy)
  set sj := fun j => chartSection P ((𝒟.metric (z n).time).frame a) (zv v n) (lam v n) (T.spinFrame v) (gv v n) β (ψ j) with hsj
  have hs : ∀ j, ContDiff ℝ ∞ (sj j) := fun j =>
    contDiff_chartSection P hP _ _ _ β (ψ j) hO hQO H.gauge_isSmoothUnitaryOn.contDiffOn hβs (hψ j).1
  have hs0 : ∀ j x, x ∉ rm '' tsupport β → sj j x = 0 := fun j x hx =>
    chartSection_eq_zero_of_notMem_image P hP _ _ _ β (ψ j) hL hlam.ne' hx
  have hsL : ∀ j, tsupport (sj j) ⊆ rm '' tsupport β := fun j =>
    closure_minimal (fun x hx => by by_contra h; exact hx (hs0 j x h)) hLc.isClosed
  refine ⟨fun j => B.negativeFieldCocycle.extendByZero a (sj j), fun j => ⟨⟨(extendByZero_mem_smoothSections_and_eq (𝒟.metric (z n).time) hP a hLc hLU (hs j) (hsL j)).1,
    fun u hu => ?_⟩, vanishesOn_compl_extendByZero B.negativeFieldCocycle a (hs0 j)⟩, fun i j => ⟨?_, ?_⟩⟩
  · have D := hDG.out r s V X P 𝒜 B (𝒟.metric (z n).time) hP
    have hTW : p.thickenedAdjointOperator (𝒟.metric (z n).time) (z n).configuration (B.negativeFieldCocycle.extendByZero a (sj j), 0, 0) = fun b x =>
        P.adjointChiralCodiffOperator ((𝒟.metric (z n).time).frame b) ((z n).configuration.potential b) (B.negativeFieldCocycle.extendByZero a (sj j) b) x := by
      funext b x
      simp [ThickeningChoice.thickenedAdjointOperator, ThickeningChoice.wordCombination, orthogonalSumMk]
    rw [hTW, l2Inner_adjointChiralCodiffOperator_extendByZero (𝒟.metric (z n).time) hP (z n).configuration.potential hpn.1 a hLc hLU (hs j) (hsL j) (hs0 j) u hu,
      integral_inner_adjointChiralCodiffOperator_chartSection P hP H hβs hQO (hψ j).1 (u a)]
    have hk : ContinuousOn (fun y => P.domainFiberAction (liftedGauge (T.spinFrame v) (gv v n) y)) O :=
      ((Fact.out : FiberActionProperties) r s V P (fun _ => 0) hP).2.2.1.continuous.comp_continuousOn
        (continuousOn_const.prodMk (continuousOn_const.prodMk H.gauge_isSmoothUnitaryOn.contDiffOn.continuousOn))
    have hu' : ContinuousOn (fun y => u a (rm y)) (tsupport β) :=
      (hu.1.1 a).continuousOn.comp (contDiff_rescalingMap _ _ _ _).continuous.continuousOn
        (fun y hy => hLU ⟨y, hy, rfl⟩)
    have hũc : ContinuousOn (fun y => lam v n • P.domainFiberAction (liftedGauge (T.spinFrame v) (gv v n) y) (u a (rm y)))
        (tsupport β) := fun y hy => (((hk.mono hQO).clm_apply hu') y hy).const_smul (lam v n)
    have h1 := hBEn.1 j _ hũc
    have h2 := (setIntegral_norm_pow_four_rescalingMap P hP H hβs hQO hβc (u a)).trans_le (setIntegral_norm_pow_four_le_integralNormPowFour (𝒟.metric (z n).time) hP a hLc hLU u hu)
    have h3 : (𝒟.metric (z n).time).integralNormPowFour u ≤ CS * (𝒟.metric (z n).time).l2OneNormSq (z n).configuration.potential u ^ 2 :=
      hCS (z n).time hpn.2 (DeformationDomainFiber r s V) B.positiveFieldCocycle _ D.1 (D.2.2.2.2.2.2.2.2 _ hpn.1).1 u hu.1
    have hn1 : 0 ≤ (𝒟.metric (z n).time).l2OneNormSq (z n).configuration.potential u := by
      have MA := hMA.out (𝒟.metric (z n).time).frameGeometry
      exact add_nonneg (MA.integral_nonneg fun _ _ _ => by positivity)
        (MA.integral_nonneg fun _ _ _ => by positivity)
    exact sq_le_sq_mul_of_pow_four_le hη hη' h1 h2 h3 hn1
  · have e1 : (𝒟.metric (z n).time).spinorBlockInner (N := p.numWords) (B.negativeFieldCocycle.extendByZero a (sj i), 0, 0) (B.negativeFieldCocycle.extendByZero a (sj j), 0, 0) =
        ∫ y in tsupport β, ⟪(β y • ψ i y).fst, (β y • ψ j y).fst⟫ *
          (rescaledFrame ((𝒟.metric (z n).time).frame a) (zv v n) (lam v n) (T.spinFrame v)).volumeDensity y := by
      rw [CompatibleMetric.spinorBlockInner]
      simp only [inner_zero_left, add_zero]
      rw [l2Inner_fst_extendByZero (𝒟.metric (z n).time) hP a hLc hLU (hs i) (hsL i) (hs0 i) (hs j) (hsL j) (hs0 j)]
      exact integral_inner_fst_chartSection P hP H hβs hQO (ψ i) (ψ j)
    rw [e1]
    exact (hBEn.2 i j).1.trans (div_le_self hη.le (by have := le_max_right CS 0; linarith))
  · have e1 : (𝒟.metric (z n).time).formBlockInner (N := p.numWords) (B.negativeFieldCocycle.extendByZero a (sj i), 0, 0) (B.negativeFieldCocycle.extendByZero a (sj j), 0, 0) =
        ∫ y in tsupport β, ⟪(β y • ψ i y).snd, (β y • ψ j y).snd⟫ *
          (rescaledFrame ((𝒟.metric (z n).time).frame a) (zv v n) (lam v n) (T.spinFrame v)).volumeDensity y := by
      rw [CompatibleMetric.formBlockInner]
      simp only [inner_zero_left, add_zero]
      rw [l2Inner_snd_extendByZero (𝒟.metric (z n).time) hP a hLc hLU (hs i) (hsL i) (hs0 i) (hs j) (hsL j) (hs0 j)]
      exact integral_inner_snd_chartSection P hP H hβs hQO (ψ i) (ψ j)
    rw [e1]
    exact (hBEn.2 i j).2.trans (div_le_self hη.le (by have := le_max_right CS 0; linarith))

instance instFactBubbleSplicing
    [Fact RescalingNaturality] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] [Fact CoordinatePotentialComparison] [Fact BubbleTreeCombinatorics] [Fact BubbleKernelCutoffEstimate]
    [Fact TendstoSmoothLocallyProperties] [Fact ExtensionByZeroProperties] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact UniformL4Bound] : Fact BubbleKernelTransplantExists := ⟨bubbleKernelTransplantExists⟩

end MonopoleEquations
