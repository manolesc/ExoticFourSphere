import MonopoleEquations.LinearizationLimits.CokernelPairingComponents
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open CokernelPairingLimit in
theorem isOpen_surjectiveLinearization [Fact LinearizationSurjectiveOfCokernelTrivial] [Fact CokernelEstimate] [Fact LinearizationTestSectionsConverge] [Fact LinearizationMapsSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite]
    [Fact ExistsTransportedSectionSequence] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : LinearizedSurjectivityIsOpen := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hcfg p b κ γ γF τ τ'
    hpB hpx hBig hc'Φ hLin hγ hγF hτ hD hD0 hOnto
  by_contra hne
  have hbad := Ultrafilter.eventually_not.mpr hne
  obtain ⟨C, hC⟩ := (Fact.out : CokernelEstimate) r s V X P 𝒜 B M hP hM p b κ hpB hpx hBig
  have hpn : ∀ n, p.IsAdmissible (Bn n).1 := fun n => thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hpB
  have hMA := @Fact.out IntegralPropertiesHold _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hG : ∀ t, (M t).frameGeometry.IntegralProperties := fun t => hMA (M t).frameGeometry
  have hex : ∀ n, ∃ yh : 𝒜.LocalFamily (EquationFibre r s V) × 𝒜.LocalFamily V,
      LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) →
      ¬ StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n) →
      StabilizedConfiguration.IsOrthogonalToRange (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n) yh.1 yh.2 ∧
        (M (tn n)).l2NormSq (cokernelSection yh.1 yh.2) = 1 := fun n => by
    by_cases hc : LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) ∧
      ¬ StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n)
    swap
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    obtain ⟨hL, hno⟩ := hc
    obtain ⟨h1, Csub, -, hCiff⟩ := (Fact.out : LinearizationSurjectiveOfCokernelTrivial) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP p
      ⟨tn n, cn n, γ n, γF n⟩ (τ n) (hpn n) hpx hL.isConfiguration
    have hne0 : ∃ y h, StabilizedConfiguration.IsOrthogonalToRange (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n) y h ∧
        ¬ (y = 0 ∧ h = 0) := by
      by_contra hc
      push Not at hc
      exact hno (h1 hc)
    obtain ⟨y, h, hyc, hyh0⟩ := hne0
    obtain ⟨-, -, hb⟩ := hC (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) hL y h hyc
    obtain ⟨⟨-, -, -, hPorth, -, -, -, -, hYorth, -⟩, ⟨-, -, -, eP, -, -, -, -, eY, -⟩, -, hV⟩ :=
      (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
    have vY : (Bn n).1.equationCocycle.IsOrthogonalCocycle := eY ▸ hV _ _ hYorth
    have vP : (Bn n).1.positiveActionCocycle.IsOrthogonalCocycle := eP ▸ hV _ _ hPorth
    have hN0 : 0 ≤ (M (tn n)).l2NormSq (cokernelSection y h) := integral_norm_sq_nonneg (hG _) _
    have n1 := integral_norm_sq_nonneg (hG (tn n)) y
    have n2' := integral_norm_sq_nonneg (hG (tn n)) h
    have n3 := integral_norm_sq_nonneg (hG (tn n)) ((M (tn n)).localCovariantDeriv (cn n).potential (cokernelSection y h))
    set N := (M (tn n)).l2NormSq (cokernelSection y h) with hN
    have hNpos : 0 < N := by
      rcases hN0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq, mul_zero] at hb
        simp only [CompatibleMetric.l2NormSq] at hb
        have hy0 := eq_zero_of_integral_norm_sq_nonpos (hG (tn n)) (hCA (M (tn n)).frameGeometry (Bn n).1.equationCocycle (Bn n).1.equationCocycle) vY hyc.1
          (by linarith)
        have hh0 := eq_zero_of_integral_norm_sq_nonpos (hG (tn n)) (hCA (M (tn n)).frameGeometry (Bn n).1.positiveActionCocycle (Bn n).1.positiveActionCocycle) vP hyc.2.1
          (by linarith)
        exact hyh0 ⟨hy0, hh0⟩
    refine ⟨((1 / Real.sqrt N) • y, (1 / Real.sqrt N) • h), fun _ _ => ⟨(hCiff _ _).2 ?_, ?_⟩⟩
    · have := Csub.smul_mem (1 / Real.sqrt N) ((hCiff y h).1 hyc)
      simpa using this
    · show (M (tn n)).frameGeometry.integral (fun a x => ‖cokernelSection ((1 / Real.sqrt N) • y) ((1 / Real.sqrt N) • h) a x‖ ^ 2) = 1
      have e : (fun a x => ‖cokernelSection ((1 / Real.sqrt N) • y) ((1 / Real.sqrt N) • h) a x‖ ^ 2) =
          fun a x => ‖(1 / Real.sqrt N) • cokernelSection y h a x‖ ^ 2 := by
        funext a x
        rw [show cokernelSection ((1 / Real.sqrt N) • y) ((1 / Real.sqrt N) • h) = _ from cokernelSection_smul (1 / Real.sqrt N) y h]
      have e2 : (M (tn n)).frameGeometry.integral (fun a x => ‖cokernelSection y h a x‖ ^ 2) = N := rfl
      rw [e, integral_norm_smul_sq (hG _), e2, div_pow, one_pow, Real.sq_sqrt hN0]
      field_simp
  choose yh hyh using hex
  have hgood : ∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) ∧
      StabilizedConfiguration.IsOrthogonalToRange (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n) (yh n).1 (yh n).2 ∧
        (M (tn n)).l2NormSq (cokernelSection (yh n).1 (yh n).2) = 1 := by
    filter_upwards [hLin, hbad] with n h1 h2
    exact ⟨h1, hyh n h1 h2⟩
  have hbd : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (cokernelSection (yh n).1 (yh n).2) ∧
      (M (tn n)).l2NormSq (yh n).1 ≤ C ∧ (M (tn n)).l2NormSq (yh n).2 ≤ C ∧
      (M (tn n)).l2NormSq (cokernelSection (yh n).1 (yh n).2) +
        (M (tn n)).l2NormSq ((M (tn n)).localCovariantDeriv (cn n).potential (cokernelSection (yh n).1 (yh n).2)) ≤ 1 + C := by
    filter_upwards [hgood] with n hn
    obtain ⟨hs, -, hb⟩ := hC (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) hn.1 _ _ hn.2.1
    have e := hn.2.2
    have n1 := integral_norm_sq_nonneg (hG (tn n)) (yh n).1
    have n2 := integral_norm_sq_nonneg (hG (tn n)) (yh n).2
    have n3 := integral_norm_sq_nonneg (hG (tn n)) ((M (tn n)).localCovariantDeriv (cn n).potential (cokernelSection (yh n).1 (yh n).2))
    simp only [CompatibleMetric.l2NormSq] at e hb ⊢
    rw [e, mul_one] at hb
    refine ⟨hs, by linarith, by linarith, by linarith⟩
  have htest : ∀ σ ∈ B'.1.positiveFieldCocycle.smoothSections, 𝒜.VanishesNear S σ → ∀ ε > 0, ∃ σn, TendstoVanishingNearSections l S g P.domainFiberTangentAction Bn σn σ ∧
      ∀ᶠ n in (l : Filter ι), |(M (tn n)).l2Inner (cokernelSection (yh n).1 (yh n).2) (σn n)| ≤ ε := by
    intro σ hσ hσS ε hε
    obtain ⟨⟨-, -, -, -, -, hdomRep, -, -, -, -⟩, ⟨-, -, -, -, -, eWp', -, -, -, -⟩,
      ⟨gWp, -, gP, -, -, -, -, -, gY, -⟩, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B'.1 (B'.metric M t') hP
    have hDG' := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric M t') hP
    have hz' : B'.1.negativeActionCocycle.IsSmoothSection 0 := (hCA (M t').frameGeometry B'.1.negativeActionCocycle B'.1.negativeActionCocycle).isSmoothSection_zero
    have hh' := fst_mem_smoothSections hDG'.2.2.2.2.1 hσ
    have hy' := mk_selfDualPart_mem_smoothSections hDG'.2.2.2.2.1 hDG'.2.2.2.2.2.2.2.1 hz' hσ
    obtain ⟨u', hu', ξ', hξ', hY', hH'⟩ := hOnto _ hy' _ hh'
    have hTn := fun n => (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
    have hDn := fun n => (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
    have hσ2 : σ ∈ (B'.1.associatedCocycle P.domainFiberTangentAction).smoothSections := by rw [eWp']; exact hσ
    obtain ⟨σn, hσn⟩ := (Fact.out : ExistsTransportedSectionSequence) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hcfg
      (DeformationDomainFiber r s V) P.domainFiberTangentAction hdomRep σ hσ2 hσS
    have hhn := tendstoVanishingNearSections_fst (fun n => (hDn n).2.2.2.2.1) (fun n => (hTn n).2.1.2.2.2.2.2.1) gWp
      (fun n => (hTn n).2.1.2.2.2.1) gP hσn
    have hyn := tendstoVanishingNearSections_mk_selfDualPart (fun n => (hDn n).2.2.2.2.1) (fun n => (hTn n).2.1.2.2.2.2.2.1) gWp
      (fun n => (hTn n).2.1.2.2.2.2.2.2.2.2.1) gY (fun n => (hDn n).2.2.2.2.2.2.2.1)
      (fun n => (hCA (M (tn n)).frameGeometry (Bn n).1.negativeActionCocycle (Bn n).1.negativeActionCocycle).isSmoothSection_zero) hσn
    have hδpos : 0 < ε ^ 2 / (4 * (|C| + 1)) := by positivity
    have hLT := (Fact.out : LinearizationTestSectionsConverge) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hcfg p b κ γ γF τ τ'
      hpB hpx hBig hc'Φ hLin hγ hγF hτ hD hD0 u' hu' ξ' hξ' _ hy' (vanishesNear_mk_selfDualPart hσS) _ hh' (vanishesNear_fst hσS)
      hY' hH' _ _ hyn hhn _ hδpos
    refine ⟨σn, hσn, ?_⟩
    obtain ⟨⟨O1, -, -, hev1⟩, -⟩ := hhn
    obtain ⟨⟨O2, -, -, hev2⟩, -⟩ := hyn
    have hKδ : (|C| + 1) * (ε ^ 2 / (4 * (|C| + 1))) ≤ (ε / 2) ^ 2 := by
      apply le_of_eq
      field_simp
      ring
    filter_upwards [hLT, hgood, hbd, hev1, hev2] with n hn1 hn2 hn3 hn4 hn5
    obtain ⟨u, hu, ξ, hξ, hl1, hl2⟩ := hn1
    obtain ⟨⟨-, -, -, hPorth, -, -, -, -, hYorth, -⟩, ⟨-, -, -, eP, -, -, -, -, eY, -⟩, -, hV⟩ := hTn n
    have vY : (Bn n).1.equationCocycle.IsOrthogonalCocycle := eY ▸ hV _ _ hYorth
    have vP : (Bn n).1.positiveActionCocycle.IsOrthogonalCocycle := eP ▸ hV _ _ hPorth
    have hLS := ((Fact.out : LinearizationMapsSections) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP p
      ⟨tn n, cn n, γ n, γF n⟩ (τ n) (hpn n) hpx hn2.1.isConfiguration).2 u hu ξ hξ
    have hco := hn2.2.1.2.2 u hu ξ hξ
    rw [l2Inner_metric_eq, l2Inner_metric_eq] at hco
    have hyS : (Bn n).1.equationCocycle.IsSmoothSection (yh n).1 := hn2.2.1.1.1
    have hhS : (Bn n).1.positiveActionCocycle.IsSmoothSection (yh n).2 := hn2.2.1.2.1.1
    have m4 : (fun a x => (σn n a x).fst) ∈ (Bn n).1.positiveActionCocycle.smoothSections := eP ▸ hn4.1
    have m5 : (fun a x => (orthogonalSumMk (σn n a x).snd.snd 0 : EquationFibre r s V)) ∈ (Bn n).1.equationCocycle.smoothSections := eY ▸ hn5.1
    have hAY := hCA (M (tn n)).frameGeometry (Bn n).1.equationCocycle (Bn n).1.equationCocycle
    have hAP := hCA (M (tn n)).frameGeometry (Bn n).1.positiveActionCocycle (Bn n).1.positiveActionCocycle
    have key := integral_inner_cokernelSection (hG (tn n)) (yh n).1 (yh n).2 (σn n) (hAP.isSmooth_inner vP hhS m4.1).1
      (hAY.isSmooth_inner vY hyS m5.1).1
    have hbY : (M (tn n)).l2NormSq (yh n).1 ≤ |C| + 1 := by linarith [hn3.2.1, le_abs_self C]
    have hbH : (M (tn n)).l2NormSq (yh n).2 ≤ |C| + 1 := by linarith [hn3.2.2.1, le_abs_self C]
    show |(M (tn n)).frameGeometry.integral _| ≤ ε
    rw [key]
    exact abs_integral_inner_add_le_of_approx (hG (tn n)) hAY vY hAP vP hyS m5.1 hLS.1 hhS m4.1 hLS.2.1 hco hbY hbH hl1 hl2 hKδ hε.le
  have hlim := (Fact.out : TendstoL2ZeroOfWeaklyNullOffFinite) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hcfg
    (fun n => cokernelSection (yh n).1 (yh n).2) (1 + C) (hbd.mono fun n hn => ⟨hn.1, hn.2.2.2⟩) htest
  have h1 : Tendsto (fun n => (M (tn n)).l2NormSq (cokernelSection (yh n).1 (yh n).2)) (l : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' (hgood.mono fun n hn => hn.2.2.symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hlim)

instance instFactLinearizationSurjectiveOnOpenSet
    [Fact LinearizationSurjectiveOfCokernelTrivial] [Fact CokernelEstimate] [Fact LinearizationTestSectionsConverge] [Fact LinearizationMapsSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite]
    [Fact ExistsTransportedSectionSequence] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact LinearizedSurjectivityIsOpen := ⟨isOpen_surjectiveLinearization⟩

end MonopoleEquations
