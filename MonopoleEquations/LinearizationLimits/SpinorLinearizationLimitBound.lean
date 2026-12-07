import MonopoleEquations.LinearizationLimits.EquationLinearizationLimitBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
  [Fact ConvergentSectionsCalculus] [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact HasMetricConnectionCalculus] [Fact WordValuesAreSections] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]
  [Fact BlockWeightedExtensionIdentities] [Fact OperatorsTendstoModGauge] [Fact WordValueTendstoModGauge]
  {ι : Type} {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem eventually_l2NormSq_spinorLinearization_sub_le (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P)
    {b κ : ℝ} (hBig : IsLargeShift M b p.shift) {γ γF : ι → StandardInnerSpace p.numWords} {τ : ι → GaugeFactor r s → ℝ}
    (hLB : ∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n))
    (hγ : Tendsto γ (l : Filter ι) (𝓝 0))
    (hDΦ : Tendsto (fun n => (M (tn n)).l2NormSq fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a))
      (l : Filter ι) (𝓝 0))
    (hΦ' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections) {un : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {wu : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hwu : wu ∈ B'.1.configCocycle.smoothSections) (hun : TendstoVanishingNearSections (l : Filter ι) S g P.configurationFibreAction Bn un wu) {ξn : ι → 𝒜.LocalFamily V}
    {wξ : 𝒜.LocalFamily V} (hwξ : wξ ∈ B'.1.negativeActionCocycle.smoothSections) (hξn : TendstoVanishingNearSections (l : Filter ι) S g P.negativeAction Bn ξn wξ)
    (γ2 : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) {h' : 𝒜.LocalFamily V} (hh' : h' ∈ B'.1.positiveActionCocycle.smoothSections) {hn : ι → 𝒜.LocalFamily V}
    (hhn : TendstoVanishingNearSections (l : Filter ι) S g P.positiveAction Bn hn h') {L : ℝ}
    (hL : (M t').l2NormSq (spinorLinearizationPrincipal p (B'.metric M t') c' (wξ, γ2) - h') < L) :
    ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (StabilizedConfiguration.linearizedAdjointEquation (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n))
      (un n) (ξn n, γ2) - hn n) ≤ 4 * L := by
  have hP := h.1
  obtain ⟨-, hoP, -, hoX, -, -, -, -⟩ := isCompatibleRep_standardActions hP (M t')
  set M' := B'.metric M t'
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hcfg : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧
      𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b := hLB.mono fun n hn => ⟨hn.isConfiguration.2, hn.isNormBoundedBy_and_curvature_le.1, hn.isNormBoundedBy_and_curvature_le.2.1⟩
  have hc' : M'.IsSmoothConfiguration c' := h.2.2.1.limit_isConfiguration
  have hunS : ∀ᶠ n in (l : Filter ι), un n ∈ (Bn n).1.configCocycle.smoothSections := (eventually_mem_smoothSections_of_tendstoVanishingNear h hun).mono fun n hn => by
    rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.1] at hn
  have hξS : ∀ᶠ n in (l : Filter ι), ξn n ∈ (Bn n).1.negativeActionCocycle.smoothSections := (eventually_mem_smoothSections_of_tendstoVanishingNear h hξn).mono fun n hn => by
    rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.1] at hn
  have hhnS : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.positiveAction).IsSmoothSection (hn n) := (eventually_mem_smoothSections_of_tendstoVanishingNear h hhn).mono fun n hn => hn.1
  have hwu' : (B'.1.associatedCocycle P.configurationFibreAction).IsSmoothSection wu := by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.1]; exact hwu.1
  have hh'' : (B'.1.associatedCocycle P.positiveAction).IsSmoothSection h' := by rw [(transitionCocycle_standardActions_eq hP M').1]; exact hh'.1
  obtain ⟨Ku, hKu⟩ := exists_eventually_isNormBoundedBy_of_tendstoVanishingNear h hoX hwu' hun
  obtain ⟨Kh, hKh⟩ := exists_eventually_isNormBoundedBy_of_tendstoVanishingNear h hoP hh'' hhn
  have hunSec : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (un n) := hunS.mono fun n hn => hn.1
  have hZc := tendstoSectionsModGauge_spinorLinearizationPrincipal h hp hBig hcfg hΦ' (hξS.mono fun n hn => hn.1) hξn.2 γ2
  have hpB' := thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp
  have hZS : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveActionCocycle.IsSmoothSection (spinorLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (ξn n, γ2)) :=
    (hLB.and hξS).mono fun n hn => isSmoothSection_spinorLinearizationPrincipal hP (thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp) _ hn.1.isConfiguration
      (ξ := (ξn n, γ2)) hn.2.1
  have hZ' : B'.1.positiveActionCocycle.IsSmoothSection (spinorLinearizationPrincipal p M' c' (wξ, γ2)) := isSmoothSection_spinorLinearizationPrincipal hP hpB' M' ⟨hc', hΦ'⟩ (ξ := (wξ, γ2)) hwξ.1
  obtain ⟨O2, hO2, hSO2, hv2⟩ := hξn.1
  have e := gaugeAction_standardActions_eq hP (M t')
  have hO := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M hP h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2
  have hξ2 : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) ξn wξ := by
    have := hξn.2; rw [e.1]; rw [e.2.1] at this; exact this
  have hD := (hO.2.2.2.1 ξn wξ (hξS.mono fun n hn => hn.1.1) hξ2).2
  obtain ⟨KD, hKD⟩ := exists_eventually_isNormBoundedBy_of_vanishOn h hoP
    (u := fun n a => P.chiralOperatorAdjoint ((M (tn n)).frame a) ((cn n).potential a) (ξn n a))
    ((hLB.and hξS).mono fun n hn => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]
      exact ((@Fact.out HasSmoothOperations _) ((Bn n).metric M (tn n)) (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_chiralSpinorDeriv hn.1.isConfiguration.1.isConnection hn.2.1)
    (by rw [(transitionCocycle_standardActions_eq hP M').1]; exact ((@Fact.out HasSmoothOperations _) M' (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_chiralSpinorDeriv hc'.isConnection hwξ.1)
    hD hO2 hSO2 (hv2.mono fun n hn => vanishesOn_firstOrderOperator hA hO2 ((Bn n).metric M (tn n)) (cn n) hn.2)
  obtain ⟨CL, hCL⟩ := (@Fact.out ZeroOrderTermsL2Bound _) r s V X P 𝒜 B M hP h.2.1 p b κ hp hpx hBig
  have hZB : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (spinorLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (ξn n, γ2)) (KD + CL * ‖γ2.1‖) := by
    filter_upwards [hLB, hKD] with n hLn hKDn
    intro a x hx
    have hU := (hCL (Bn n) _ _ hLn).1 γ2.1 a x hx
    have h1 : ‖P.chiralOperatorAdjoint ((M (tn n)).frame a) ((cn n).potential a) (ξn n a) x‖ ≤ KD := hKDn a x hx
    simp only [spinorLinearizationPrincipal]
    exact (norm_sub_le _ _).trans (add_le_add h1 ((norm_directSum_fst_le _).trans hU))
  have hconv := tendsto_l2NormSq_sub_of_tendstoSectionsModGauge h hoP (u := fun n => spinorLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (ξn n, γ2)) (v := hn)
    (hZS.mono fun n hn => by rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).1]; exact hn)
    (by rw [(transitionCocycle_standardActions_eq hP M').1]; exact hZ') hZc hhnS hh'' hhn.2 (C := max (KD + CL * ‖γ2.1‖) Kh)
    ((hZB.and hKh).mono fun n hn => ⟨fun a x hx => (hn.1 a x hx).trans (le_max_left _ _),
      fun a x hx => (hn.2 a x hx).trans (le_max_right _ _)⟩)
  obtain ⟨N, hN⟩ := exists_eventually_l2NormSq_le h hunSec hwu.1 hun.2 hKu
  have hrH := tendsto_l2NormSq_spinorRemainder_zero h hp hpx hBig hLB hγ hDΦ hunS hN hKu
  have hL0 : 0 < L := lt_of_le_of_lt (((@Fact.out IntegralPropertiesHold _) (M t').frameGeometry).integral_nonneg fun _ _ _ => by positivity) hL
  filter_upwards [eventually_lt_of_tendsto hconv hL, eventually_lt_of_tendsto hrH hL0, hZS, hhnS, hLB, hunS] with
    n h1 h2 hZn hhn' hLn hun'
  set Mn := (Bn n).metric M (tn n)
  have hvP := (associatedCocycles_valid hP Mn).1
  have hCP := (@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.positiveActionCocycle (Bn n).1.positiveActionCocycle
  have hhn2 : (Bn n).1.positiveActionCocycle.IsSmoothSection (hn n) := by rwa [(transitionCocycle_standardActions_eq hP Mn).1] at hhn'
  set z : StabilizedConfiguration 𝒜 r s V p.numWords := ⟨tn n, cn n, γ n, γF n⟩
  have hp' := thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp
  have hLS := ((@Fact.out LinearizationMapsSections _) r s V X P 𝒜 (Bn n).1 Mn hP p z (τ n) hp' hpx hLn.isConfiguration).2 (un n) hun'
    (0, 0, 0) (Bn n).1.negativeActionCocycle.smoothSections.zero_mem
  have hzh0 := isSmoothSection_spinorLinearizationPrincipal hP hp' Mn hLn.isConfiguration (ξ := ((0 : 𝒜.LocalFamily V), (0 : StandardInnerSpace p.numWords), (0 : StandardInnerSpace p.numWords)))
    ((Bn n).1.negativeActionCocycle.smoothSections.zero_mem).1
  have hrHs : (Bn n).1.positiveActionCocycle.IsSmoothSection (spinorLinearizationRemainder p Mn (cn n) (γ n) (un n)) :=
    hCP.isSmoothSection_congr (hCP.isSmoothSection_sub hzh0 hLS.2.1) fun a x _ => by
      rw [linearizedAdjointEquation_eq_principal_sub_remainder z Mn (un n) (0, 0, 0) a x]; abel
  have hd1 := hCP.isSmoothSection_sub hZn hhn2
  have e : (StabilizedConfiguration.linearizedAdjointEquation (p := p) z Mn (un n) (ξn n, γ2) - hn n) =
      ((spinorLinearizationPrincipal p Mn (cn n) (ξn n, γ2) - hn n) - spinorLinearizationRemainder p Mn (cn n) (γ n) (un n)) := by
    funext a x
    simp only [Pi.sub_apply, linearizedAdjointEquation_eq_principal_sub_remainder]
    abel
  rw [e]
  have := l2NormSq_sub_le (M (tn n)) (u := spinorLinearizationPrincipal p Mn (cn n) (ξn n, γ2) - hn n)
    (v := spinorLinearizationRemainder p Mn (cn n) (γ n) (un n)) (hCP.isSmooth_norm_sq hvP (hCP.isSmoothSection_sub hd1 hrHs)).2.1 (hCP.isSmooth_norm_sq hvP hd1).2.1
    (hCP.isSmooth_norm_sq hvP hrHs).2.1
  beta_reduce at h1 h2
  linarith

end LinearizationConvergence
end MonopoleEquations
