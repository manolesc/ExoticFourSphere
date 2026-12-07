import MonopoleEquations.LinearizationLimits.LinearizationRemainderDecay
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

theorem eventually_mem_smoothSections_of_tendstoVanishingNear (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {un : ι → 𝒜.LocalFamily W} {w : 𝒜.LocalFamily W}
    (hun : TendstoVanishingNearSections (l : Filter ι) S g ρ Bn un w) : ∀ᶠ n in (l : Filter ι), un n ∈ ((Bn n).1.associatedCocycle ρ).smoothSections := by
  obtain ⟨⟨O, -, -, hO⟩, -⟩ := hun
  exact hO.mono fun n hn => hn.1

theorem exists_eventually_isNormBoundedBy_of_tendstoVanishingNear (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hρ : IsQuotientOrthogonalRep P ρ) {un : ι → 𝒜.LocalFamily W} {w : 𝒜.LocalFamily W}
    (hw : (B'.1.associatedCocycle ρ).IsSmoothSection w) (hun : TendstoVanishingNearSections (l : Filter ι) S g ρ Bn un w) :
    ∃ K, ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (un n) K := by
  obtain ⟨⟨O, hO, hSO, hv⟩, hc⟩ := hun
  exact exists_eventually_isNormBoundedBy_of_vanishOn h hρ (hv.mono fun n hn => hn.1.1) hw hc hO hSO (hv.mono fun n hn => hn.2)

theorem eventually_lt_of_tendsto {f : ι → ℝ} {a L : ℝ} (hf : Tendsto f (l : Filter ι) (𝓝 a)) (haL : a < L) :
    ∀ᶠ n in (l : Filter ι), f n < L := hf.eventually (gt_mem_nhds haL)

theorem eventually_norm_le_norm_add_one {W : Type} [NormedAddCommGroup W] {f : ι → W} {a : W}
    (hf : Tendsto f (l : Filter ι) (𝓝 a)) : ∀ᶠ n in (l : Filter ι), ‖f n‖ ≤ ‖a‖ + 1 :=
  (hf.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))).mono fun _ hn => hn.le

theorem eventually_l2NormSq_equationLinearization_sub_le (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P)
    {b κ : ℝ} (hBig : IsLargeShift M b p.shift) {γ γF : ι → StandardInnerSpace p.numWords} {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hLB : ∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n))
    (hγF : Tendsto γF (l : Filter ι) (𝓝 0)) (hτ : Tendsto τ (l : Filter ι) (𝓝 τ'))
    (hΦ' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections) {un : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {wu : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hwu : wu ∈ B'.1.configCocycle.smoothSections) (hun : TendstoVanishingNearSections (l : Filter ι) S g P.configurationFibreAction Bn un wu) {ξn : ι → 𝒜.LocalFamily V}
    {wξ : 𝒜.LocalFamily V} (hwξ : wξ ∈ B'.1.negativeActionCocycle.smoothSections) (hξn : TendstoVanishingNearSections (l : Filter ι) S g P.negativeAction Bn ξn wξ)
    (γ2 : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) {y' : 𝒜.LocalFamily (EquationFibre r s V)} (hy' : y' ∈ B'.1.equationCocycle.smoothSections) {yn : ι → 𝒜.LocalFamily (EquationFibre r s V)}
    (hyn : TendstoVanishingNearSections (l : Filter ι) S g P.equationFibreAction Bn yn y') {L : ℝ}
    (hL : (M t').l2NormSq (equationLinearizationPrincipal p (B'.metric M t') c' τ' wu (wξ, γ2) - y') < L) :
    ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n))
      (τ n) (un n) (ξn n, γ2) - yn n) ≤ 4 * L := by
  have hP := h.1
  obtain ⟨-, -, -, hoX, hoY, -, -, -⟩ := isCompatibleRep_standardActions hP (M t')
  set M' := B'.metric M t'
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hcfg : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧
      𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b := hLB.mono fun n hn => ⟨hn.isConfiguration.2, hn.isNormBoundedBy_and_curvature_le.1, hn.isNormBoundedBy_and_curvature_le.2.1⟩
  have hb := hcfg.mono fun n hn => hn.2.1
  have hc' : M'.IsSmoothConfiguration c' := h.2.2.1.limit_isConfiguration
  have hunS : ∀ᶠ n in (l : Filter ι), un n ∈ (Bn n).1.configCocycle.smoothSections := (eventually_mem_smoothSections_of_tendstoVanishingNear h hun).mono fun n hn => by
    rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.1] at hn
  have hξS : ∀ᶠ n in (l : Filter ι), ξn n ∈ (Bn n).1.negativeActionCocycle.smoothSections := (eventually_mem_smoothSections_of_tendstoVanishingNear h hξn).mono fun n hn => by
    rwa [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.1] at hn
  have hynS : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.equationFibreAction).IsSmoothSection (yn n) := (eventually_mem_smoothSections_of_tendstoVanishingNear h hyn).mono fun n hn => hn.1
  have hwu' : (B'.1.associatedCocycle P.configurationFibreAction).IsSmoothSection wu := by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.1]; exact hwu.1
  have hy'' : (B'.1.associatedCocycle P.equationFibreAction).IsSmoothSection y' := by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.2.1]; exact hy'.1
  obtain ⟨Ku, hKu⟩ := exists_eventually_isNormBoundedBy_of_tendstoVanishingNear h hoX hwu' hun
  obtain ⟨Ky, hKy⟩ := exists_eventually_isNormBoundedBy_of_tendstoVanishingNear h hoY hy'' hyn
  have hunSec : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (un n) := hunS.mono fun n hn => hn.1
  have hzv := tendstoSectionsModGauge_equationLinearizationLocal h hpx hb hΦ'.1 hτ hunSec hun.2 hξn.2
  have hzb := tendstoSectionsModGauge_equationThickeningTerm h hp hpx hBig hcfg hΦ' hτ hunSec hwu.1 hun.2 hKu γ2.2
  have hZc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.equationFibreAction) (fun n => equationLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n)
      (ξn n, γ2)) (equationLinearizationPrincipal p M' c' τ' wu (wξ, γ2)) := tendstoSectionsModGauge_sub h (p := p) hzv hzb
  have hpB' := thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp
  have hzvS : ∀ᶠ n in (l : Filter ι), (Bn n).1.equationCocycle.IsSmoothSection (equationLinearizationLocal p.extension ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) (ξn n)) :=
    (hLB.and (hunS.and hξS)).mono fun n hn => isSmoothSection_equationLinearizationLocal hP hpx _ (τ n) hn.1.isConfiguration.1 hn.2.1.1 hn.2.2.1
  have hzbS : ∀ᶠ n in (l : Filter ι), (Bn n).1.equationCocycle.IsSmoothSection (equationLinearizationWeightWord p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) γ2.2) :=
    hLB.mono fun n hn => isSmoothSection_equationWeightTerm hP (thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp) hpx _ (τ n) hn.isConfiguration (un n) γ2.2
  have hZS : ∀ᶠ n in (l : Filter ι), (Bn n).1.equationCocycle.IsSmoothSection (equationLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) (ξn n, γ2)) :=
    (hzvS.and hzbS).mono fun n hn => ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry (Bn n).1.equationCocycle (Bn n).1.equationCocycle).isSmoothSection_sub hn.1 hn.2
  have hzv' := isSmoothSection_equationLinearizationLocal hP hpx M' τ' hc' hwu.1 hwξ.1
  have hzb' := isSmoothSection_equationWeightTerm hP hpB' hpx M' τ' ⟨hc', hΦ'⟩ wu γ2.2
  have hZ' : B'.1.equationCocycle.IsSmoothSection (equationLinearizationPrincipal p M' c' τ' wu (wξ, γ2)) :=
    ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.equationCocycle B'.1.equationCocycle).isSmoothSection_sub hzv' hzb'
  obtain ⟨O1, hO1, hSO1, hv1⟩ := hun.1
  obtain ⟨O2, hO2, hSO2, hv2⟩ := hξn.1
  obtain ⟨Kv, hKv⟩ := exists_eventually_isNormBoundedBy_of_vanishOn h hoY (u := fun n => equationLinearizationLocal p.extension ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) (ξn n))
    (hzvS.mono fun n hn => by rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.2.1]; exact hn)
    (by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.2.1]; exact hzv') hzv (hO1.inter hO2) (subset_inter hSO1 hSO2)
    ((hv1.and hv2).mono fun n hn => vanishesOn_equationLinearizationLocal hA (hO1.inter hO2) _ _ _ _ (vanishesOn_mono inter_subset_left hn.1.2)
      (vanishesOn_mono inter_subset_right hn.2.2))
  obtain ⟨CL, hCL⟩ := (@Fact.out ZeroOrderTermsL2Bound _) r s V X P 𝒜 B M hP h.2.1 p b κ hp hpx hBig
  have hk2 := tendsto_fderiv_blockWeight hpx (tendsto_blockSqNorms h hpx hb hΦ'.1) (tendsto_blockSqNormsDeriv h hpx hb hΦ'.1 hunSec hwu.1 hun.2 hKu)
  have hL2 := tendsto_blockProjectionCombination p.extension hk2
  set L2 := blockProjectionCombination p.extension (fun β => fderiv ℝ p.extension.blockWeight (p.extension.blockSqNorms M' c') (p.extension.blockSqNormsDeriv M' c' wu) β)
  set Kb := (∑ a, ‖P.polarizedMomentMap a‖) * (‖τ'‖ + 1) * (‖L2‖ + 1) * b * b + CL * ‖γ2.2‖
  have hzbB : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (equationLinearizationWeightWord p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) γ2.2) Kb := by
    filter_upwards [hLB, eventually_norm_le_norm_add_one hτ, eventually_norm_le_norm_add_one hL2] with n hLn hτn hLn2
    intro a x hx
    have hU := (hCL (Bn n) _ _ hLn).1 γ2.2 a x hx
    have hΦx := hLn.isNormBoundedBy_and_curvature_le.1 a x hx
    have hΦ0 := norm_nonneg ((cn n).matterField a x)
    have hb0 : 0 ≤ b := hΦ0.trans hΦx
    have hm0 : 0 ≤ ∑ a, ‖P.polarizedMomentMap a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set D := p.extension.weightDeriv ((Bn n).metric M (tn n)) (cn n) (un n)
    have hD : ‖D‖ ≤ ‖L2‖ + 1 := hLn2
    have hDΦ : ‖D ((cn n).matterField a x)‖ ≤ (‖L2‖ + 1) * b :=
      (D.le_opNorm _).trans (mul_le_mul hD hΦx hΦ0 (by positivity))
    have t1 : ‖P.scaledMomentMap (τ n) (D ((cn n).matterField a x)) ((cn n).matterField a x)‖ ≤
        (∑ a, ‖P.polarizedMomentMap a‖) * (‖τ'‖ + 1) * (‖L2‖ + 1) * b * b := by
      refine (norm_scaledMomentMap_le P _ _ _).trans ?_
      have s1 : (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ n‖ ≤ (∑ a, ‖P.polarizedMomentMap a‖) * (‖τ'‖ + 1) := mul_le_mul_of_nonneg_left hτn hm0
      calc (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ n‖ * ‖D ((cn n).matterField a x)‖ * ‖(cn n).matterField a x‖
          ≤ (∑ a, ‖P.polarizedMomentMap a‖) * (‖τ'‖ + 1) * ((‖L2‖ + 1) * b) * b := by
            apply mul_le_mul (mul_le_mul s1 hDΦ (norm_nonneg _) (by positivity)) hΦx hΦ0 (by positivity)
        _ = _ := by ring
    have t2 : ‖(p.wordCombination ((Bn n).metric M (tn n)) (cn n) γ2.2 a x).snd.snd‖ ≤ CL * ‖γ2.2‖ :=
      (norm_directSum_snd_le _).trans ((norm_directSum_snd_le _).trans hU)
    refine (norm_orthogonalSumMk_le _ _).trans ?_
    rw [norm_zero, add_zero]
    exact (norm_add_le _ _).trans (add_le_add t1 t2)
  have hZB : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (equationLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) (ξn n, γ2)) (Kv + Kb) :=
    (hKv.and hzbB).mono fun n hn a x hx => (norm_sub_le _ _).trans (add_le_add (hn.1 a x hx) (hn.2 a x hx))
  have hconv := tendsto_l2NormSq_sub_of_tendstoSectionsModGauge h hoY (u := fun n => equationLinearizationPrincipal p ((Bn n).metric M (tn n)) (cn n) (τ n) (un n) (ξn n, γ2)) (v := yn)
    (hZS.mono fun n hn => by rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.2.1]; exact hn)
    (by rw [(transitionCocycle_standardActions_eq hP M').2.2.2.2.1]; exact hZ') hZc hynS hy'' hyn.2 (C := max (Kv + Kb) Ky)
    ((hZB.and hKy).mono fun n hn => ⟨fun a x hx => (hn.1 a x hx).trans (le_max_left _ _),
      fun a x hx => (hn.2 a x hx).trans (le_max_right _ _)⟩)
  obtain ⟨N, hN⟩ := exists_eventually_l2NormSq_le h hunSec hwu.1 hun.2 hKu
  have hrY := tendsto_l2NormSq_equationRemainder_zero h hp hpx hBig hLB hγF hunS hN
  have hL0 : 0 < L := lt_of_le_of_lt (((@Fact.out IntegralPropertiesHold _) (M t').frameGeometry).integral_nonneg fun _ _ _ => by positivity) hL
  filter_upwards [eventually_lt_of_tendsto hconv hL, eventually_lt_of_tendsto hrY hL0, hZS, hynS, hLB, hunS] with
    n h1 h2 hZn hyn' hLn hun'
  set Mn := (Bn n).metric M (tn n)
  have hvY := (associatedCocycles_valid hP Mn).2.2.2.2.1
  have hCY := (@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.equationCocycle (Bn n).1.equationCocycle
  have hyn2 : (Bn n).1.equationCocycle.IsSmoothSection (yn n) := by rwa [(transitionCocycle_standardActions_eq hP Mn).2.2.2.2.1] at hyn'
  have hrYs := isSmoothSection_equationRemainder hP (thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp) hpx Mn ⟨tn n, cn n, γ n, γF n⟩ (τ n) hLn.isConfiguration hun' (γF n)
  have hd1 := hCY.isSmoothSection_sub hZn hyn2
  have e : (StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨tn n, cn n, γ n, γF n⟩ Mn (τ n) (un n) (ξn n, γ2) - yn n) =
      ((equationLinearizationPrincipal p Mn (cn n) (τ n) (un n) (ξn n, γ2) - yn n) - equationLinearizationRemainder p Mn (cn n) (γF n) (un n)) := by
    funext a x
    simp only [Pi.sub_apply, linearizedEquation_eq_local_sub_sub, equationLinearizationPrincipal]
    abel
  rw [e]
  have := l2NormSq_sub_le (M (tn n)) (u := equationLinearizationPrincipal p Mn (cn n) (τ n) (un n) (ξn n, γ2) - yn n)
    (v := equationLinearizationRemainder p Mn (cn n) (γF n) (un n)) (hCY.isSmooth_norm_sq hvY (hCY.isSmoothSection_sub hd1 hrYs)).2.1 (hCY.isSmooth_norm_sq hvY hd1).2.1
    (hCY.isSmooth_norm_sq hvY hrYs).2.1
  beta_reduce at h1 h2
  linarith

end LinearizationConvergence
end MonopoleEquations
