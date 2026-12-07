import MonopoleEquations.NeckSplicingLimits.RescaledKernelLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem adjointSolutionBubbleLimit_holds [Fact LocalLimitOffFinite] [Fact ThickeningTermsVanishOnBubbles] [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder]
    [Fact BubbleTreeCombinatorics] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : CokernelFamilyConvergesOnBubbles := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv κ H ξ hξ
  have hP := hset.isAdmissible
  have hCl : IsAnticommutingSymbol P.adjointSymbol := ((Fact.out : DeformationOperatorIsCovariantFirstOrder) r s V P (fun _ => 0) hP).2.2.1
  obtain ⟨-, hSe, hCT, -, -⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv
    H.bubbleTreeConvergence
  have hAtl : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have hcocycles : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hMeas : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hCoc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hA : 𝒜.IsAdmissible := hAtl 𝒜
  have hval : B.negativeActionCocycle.IsOrthogonalCocycle := (hcocycles (B := B) B.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle
  have hbd : ∀ n, ξ n ∈ p.chiralAdjointSolutionSet (𝒟.metric (z n).time) (z n).configuration → ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ n) ≤ 1 →
      ‖(ξ n).2.1‖ ≤ 1 ∧ ∀ a, ∀ Kc : Set RealFourSpace, IsCompact Kc → Kc ⊆ 𝒜.chartTarget a →
        ∫⁻ x in Kc, ENNReal.ofReal (‖(ξ n).1 a x‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity x) ≤ ENNReal.ofReal 1 := by
    intro n hmem hle
    have hG := hMeas (𝒟.metric (z n).time).frameGeometry
    have hsm : B.negativeActionCocycle.IsSmoothSection (ξ n).1 := hmem.1.1
    have hF := (hCoc (𝒟.metric (z n).time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmooth_inner hval hsm hsm
    have hF0 : ∀ a x, 0 ≤ ⟪(ξ n).1 a x, (ξ n).1 a x⟫ := fun a x => real_inner_self_nonneg
    have hint0 := hG.integral_nonneg (f := fun a x => ⟪(ξ n).1 a x, (ξ n).1 a x⟫) fun a x _ => hF0 a x
    have h2 : 0 ≤ ⟪(ξ n).2.2, (ξ n).2.2⟫ := real_inner_self_nonneg
    have hle' : (𝒟.metric (z n).time).frameGeometry.integral (fun a x => ⟪(ξ n).1 a x, (ξ n).1 a x⟫) +
        ⟪(ξ n).2.1, (ξ n).2.1⟫ + ⟪(ξ n).2.2, (ξ n).2.2⟫ ≤ 1 := hle
    have e1 : ⟪(ξ n).2.1, (ξ n).2.1⟫ = ‖(ξ n).2.1‖ ^ 2 := real_inner_self_eq_norm_sq _
    refine ⟨?_, fun a Kc hKc hKcU => ?_⟩
    · have : ‖(ξ n).2.1‖ ^ 2 ≤ 1 := by rw [← e1]; linarith
      nlinarith [norm_nonneg (ξ n).2.1]
    · have h1 := BubbleRescaledLimit.lintegral_chart_le_integral hA (𝒟.metric (z n).time).frameGeometry hG hF.1 hF0 a hKc hKcU
      calc ∫⁻ x in Kc, ENNReal.ofReal (‖(ξ n).1 a x‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity x)
          = ∫⁻ x in Kc, ENNReal.ofReal (⟪(ξ n).1 a x, (ξ n).1 a x⟫ * ((𝒟.metric (z n).time).frameGeometry.frame a).volumeDensity x) := by
            simp only [real_inner_self_eq_norm_sq]; rfl
        _ ≤ _ := h1
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by
            have : 0 ≤ ⟪(ξ n).2.1, (ξ n).2.1⟫ := real_inner_self_nonneg
            linarith)
  have key : ∀ v, ∃ ψv : RealFourSpace → V, ψv ∈ (T.bubble v).chiralAdjointL2Kernel P ∧ TendstoSmoothLocally (l : Filter ι) (T.childAttachPoints v)ᶜ
      (fun n y => lam v n ^ 2 • P.groupAction (gv v n y) (P.quaternionMul (T.spinFrame v).2
        ((ξ n).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y)))) ψv := by
    intro v
    obtain ⟨hfin, hbase, -⟩ := hCT v
    have hγ : ∀ᶠ n in (l : Filter ι), ‖(ξ n).2.1‖ ≤ 1 := hξ.mono fun n hn => (hbd n hn.1 hn.2).1
    have hword := (Fact.out : ThickeningTermsVanishOnBubbles) r s V X P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv κ H v
      (fun n => (ξ n).2.1) hγ
    have hev : ∀ᶠ n in (l : Filter ι), ((𝒟.metric (z n).time).frame (T.chartIndex v)).IsSmoothOn (𝒜.chartTarget (T.chartIndex v)) ∧
        ContDiffOn ℝ ∞ ((z n).configuration.potential (T.chartIndex v)) (𝒜.chartTarget (T.chartIndex v)) ∧
        ContDiffOn ℝ ∞ ((ξ n).1 (T.chartIndex v)) (𝒜.chartTarget (T.chartIndex v)) ∧
        (∀ x ∈ 𝒜.chartTarget (T.chartIndex v), P.chiralOperatorAdjoint ((𝒟.metric (z n).time).frame (T.chartIndex v)) ((z n).configuration.potential (T.chartIndex v)) ((ξ n).1 (T.chartIndex v)) x =
          (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst) ∧
        ∀ Kc : Set RealFourSpace, IsCompact Kc → Kc ⊆ 𝒜.chartTarget (T.chartIndex v) →
          ∫⁻ x in Kc, ENNReal.ofReal (‖(ξ n).1 (T.chartIndex v) x‖ ^ 2 * ((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity x) ≤
            ENNReal.ofReal 1 := by
      filter_upwards [hξ, H.bubbleTreeConvergence.eventually_time_mem_and_isSmoothConfiguration] with n hn hc
      exact ⟨(𝒟.metric (z n).time).frame_isSmoothOn _, hc.2.isConnection.smooth _, hn.1.1.1.1 _, hn.1.2 _,
        (hbd n hn.1 hn.2).2 _⟩
    exact BubbleRescaledLimit.exists_tendstoSmoothLocally_rescaled_kernel_limit hP hCl l (frameSeq 𝒟 z (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (potentialSeq z (T.chartIndex v))
      (𝒜.chartTarget (T.chartIndex v)) (T.chartBasePoint v) (zv v) (lam v) (T.spinFrame v) (gv v) (T.childAttachPoints v) (T.bubble v).potential
      (fun n => (ξ n).1 (T.chartIndex v)) (fun n x => (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst)
      hfin (H.bubbleTreeConvergence.bubble_isSmoothAntiSelfDual v).contDiff_potential hbase ((𝒟.metric T.configuration.time).frame_isSmoothOn _) (hSe _) hev (H.bubbleTreeConvergence.isBlowUpSequenceAt v) (H.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom v)
      hword
  choose ψ hψ using key
  exact ⟨ψ, fun v => (hψ v).1, fun v => (hψ v).2⟩

instance instFactBubblingCompactness
    [Fact LocalLimitOffFinite] [Fact ThickeningTermsVanishOnBubbles] [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder]
    [Fact BubbleTreeCombinatorics] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : Fact CokernelFamilyConvergesOnBubbles := ⟨adjointSolutionBubbleLimit_holds⟩

end MonopoleEquations
