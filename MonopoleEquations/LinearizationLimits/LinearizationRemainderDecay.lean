import MonopoleEquations.LinearizationLimits.EquationLinearizationConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} [MeasurableSpace X]
  {B : LiftedPrincipalBundle P 𝒜}

theorem eventuallyEq_zero_of_vanishesOn {W : Type} [NormedAddCommGroup W] (hA : 𝒜.IsAdmissible) {O : Set X} (hO : IsOpen O)
    {u : 𝒜.LocalFamily W} (hu : 𝒜.VanishesOn O u) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTargetOver O a) :
    u a =ᶠ[𝓝 x] 0 :=
  Filter.eventually_of_mem ((hA.isOpen_chartImage O hO a).mem_nhds hx) fun y hy => hu a y hy

theorem vanishesOn_equationLinearizationLocal (hA : 𝒜.IsAdmissible) {O : Set X} (hO : IsOpen O) (E : BlockWeightedExtension V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (τ : GaugeFactor r s → ℝ) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : 𝒜.VanishesOn O u) {ξ : 𝒜.LocalFamily V} (hξ : 𝒜.VanishesOn O ξ) :
    𝒜.VanishesOn O (equationLinearizationLocal E M c τ u ξ) := by
  intro a x hx
  have hev := eventuallyEq_zero_of_vanishesOn hA hO hu hx
  have h1 : (fun y => (u a y).fst) =ᶠ[𝓝 x] 0 := hev.mono fun y hy => by simp [hy]
  have h2 : (fun y => (u a y).snd) =ᶠ[𝓝 x] 0 := hev.mono fun y hy => by simp [hy]
  have hux : u a x = 0 := hu a x hx
  simp only [equationLinearizationLocal, deformationOperator_zero_fst_snd, deformationOperator_zero_snd, codiffSelfDualOperator, QuaternionicRepresentation.chiralOperator, firstOrderOperator_eq_zero_of_eventuallyEq_zero _ _ _ h1, firstOrderOperator_eq_zero_of_eventuallyEq_zero _ _ _ h2, hux,
    hξ a x hx, symmScaledMomentMap]
  have z1 : ∀ w : V, P.scaledMomentMap τ 0 w = 0 := fun w => by simpa using scaledMomentMap_smul_left P τ 0 0 w
  have z2 : ∀ w : V, P.scaledMomentMap τ w 0 = 0 := fun w => by simpa using scaledMomentMap_smul_right P τ 0 w 0
  simp [z1, z2, orthogonalSumMk]

theorem vanishesOn_firstOrderOperator (hA : 𝒜.IsAdmissible) {O : Set X} (hO : IsOpen O) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {ξ : 𝒜.LocalFamily V}
    (hξ : 𝒜.VanishesOn O ξ) : 𝒜.VanishesOn O (fun a => P.chiralOperatorAdjoint (M.frame a) (c.potential a) (ξ a)) := by
  intro a x hx
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_eq_zero_of_eventuallyEq_zero _ _ _ (eventuallyEq_zero_of_vanishesOn hA hO hξ hx), neg_zero]

theorem vanishesOn_mono {W : Type} [NormedAddCommGroup W] {O O' : Set X} (h : O' ⊆ O) {u : 𝒜.LocalFamily W} (hu : 𝒜.VanishesOn O u) :
    𝒜.VanishesOn O' u := fun a x hx => hu a x ⟨hx.1, h hx.2⟩
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
  [Fact ConvergentSectionsCalculus] [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact HasMetricConnectionCalculus] [Fact WordValuesAreSections] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact BlockWeightedExtensionIdentities]
  {ι : Type} {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem l2NormSq_add_le {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {W : Type} [NormedAddCommGroup W]
    {u v : 𝒜.LocalFamily W} (huv : 𝒜.IsContinuous fun a x => ‖u a x + v a x‖ ^ 2) (hu : 𝒜.IsContinuous fun a x => ‖u a x‖ ^ 2)
    (hv : 𝒜.IsContinuous fun a x => ‖v a x‖ ^ 2) : M0.l2NormSq (fun a x => u a x + v a x) ≤ 2 * M0.l2NormSq u + 2 * M0.l2NormSq v := by
  have hA := (@Fact.out IntegralPropertiesHold _) M0.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hA.integral_const_mul, ← hA.integral_const_mul, ← hA.integral_add (isContinuous_mul (isContinuous_const _) hu)
    (isContinuous_mul (isContinuous_const _) hv)]
  refine hA.integral_mono huv (isContinuous_add (isContinuous_mul (isContinuous_const _) hu) (isContinuous_mul (isContinuous_const _) hv))
    fun a x _ => ?_
  have h1 := norm_add_le (u a x) (v a x)
  have h2 : ‖u a x + v a x‖ ^ 2 ≤ (‖u a x‖ + ‖v a x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u a x‖ - ‖v a x‖)]

theorem exists_eventually_l2NormSq_le (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.configCocycle.IsSmoothSection (u n)) (hu' : B'.1.configCocycle.IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) u u') {K : ℝ} (hK : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) K) :
    ∃ N, ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (u n) ≤ N := by
  have hP := h.1
  obtain ⟨-, -, -, hoX, -⟩ := isCompatibleRep_standardActions hP (M t')
  have key := tendsto_l2NormSq_sub_of_tendstoSectionsModGauge h hoX (u := u) (v := fun _ _ _ => (0 : ConfigurationFibre r s V)) (u' := u') (v' := fun _ _ => 0)
    (C := max K 0)
    (hu.mono fun n hn => by rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.1]; exact hn)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).2.2.2.1]; exact hu')
    hc
    (Eventually.of_forall fun n => by
      rw [(transitionCocycle_standardActions_eq hP ((Bn n).metric M (tn n))).2.2.2.1]
      exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry (Bn n).1.configCocycle (Bn n).1.configCocycle).isSmoothSection_zero)
    (by rw [(transitionCocycle_standardActions_eq hP (B'.metric M t')).2.2.2.1]; exact ((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.configCocycle B'.1.configCocycle).isSmoothSection_zero)
    (tendstoSectionsModGauge_zero h _ fun g => by rw [(gaugeAction_standardActions_eq hP (M t')).2.2.2.1]; simp [orthogonalSumMk])
    (hK.mono fun n hn => ⟨fun a x hx => (hn a x hx).trans (le_max_left _ _), fun a x _ => by simp⟩)
  refine ⟨(M t').l2NormSq (u' - fun _ _ => 0) + 1, (key.eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => ?_⟩
  have e : (u n - fun _ _ => (0 : ConfigurationFibre r s V)) = u n := by funext a x; simp
  rwa [e] at hn

theorem tendsto_l2NormSq_equationRemainder_zero (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P)
    {b κ : ℝ} (hBig : IsLargeShift M b p.shift) {γ γF : ι → StandardInnerSpace p.numWords} {τ : ι → GaugeFactor r s → ℝ}
    (hLB : ∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n))
    (hγF : Tendsto γF (l : Filter ι) (𝓝 0)) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : ∀ᶠ n in (l : Filter ι), u n ∈ (Bn n).1.configCocycle.smoothSections) {N : ℝ}
    (hN : ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (u n) ≤ N) :
    Tendsto (fun n => (M (tn n)).l2NormSq (equationLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γF n) (u n))) (l : Filter ι) (𝓝 0) := by
  have hP := h.1
  obtain ⟨CL, hCL⟩ := (@Fact.out ZeroOrderTermsL2Bound _) r s V X P 𝒜 B M hP h.2.1 p b κ hp hpx hBig
  set CL' := max CL 0
  have hup : ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (equationLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γF n) (u n)) ≤
      CL' * ‖γF n‖ ^ 2 * N := by
    filter_upwards [hLB, hu, hN] with n hL hun hNn
    set Mn := (Bn n).metric M (tn n)
    have hp' := thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp
    have hdU := (((@Fact.out LinearizationMapsSections _) r s V X P 𝒜 (Bn n).1 Mn hP p ⟨tn n, cn n, γ n, γF n⟩ (τ n) hp' hpx
      hL.isConfiguration).2 (u n) hun (0, 0, 0) (Bn n).1.negativeActionCocycle.smoothSections.zero_mem).2.2.1 (γF n)
    have hvWp := (associatedCocycles_valid hP Mn).2.2.2.2.2.1
    have hvY := (associatedCocycles_valid hP Mn).2.2.2.2.1
    have h1 : (M (tn n)).l2NormSq (equationLinearizationRemainder p Mn (cn n) (γF n) (u n)) ≤ 1 ^ 2 * (M (tn n)).l2NormSq (p.wordCombinationDeriv Mn (cn n) (γF n) (u n)) := by
      refine l2NormSq_le_sq_mul_of_norm_le (M (tn n)) ?_ ?_ 1 fun a x _ => ?_
      · exact (((@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.equationCocycle (Bn n).1.equationCocycle).isSmooth_norm_sq hvY
          (isSmoothSection_equationRemainder hP hp' hpx Mn ⟨tn n, cn n, γ n, γF n⟩ (τ n) hL.isConfiguration hun (γF n))).2.1
      · exact (((@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle).isSmooth_norm_sq hvWp hdU.1).2.1
      · rw [one_mul]
        refine (norm_orthogonalSumMk_le _ _).trans ?_
        rw [norm_zero, add_zero]
        exact (norm_directSum_snd_le _).trans (norm_directSum_snd_le _)
    have h2 := ((hCL (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n) hL).2.2.2.2 (u n) hun).1 (γF n)
    have h3 : 0 ≤ (M (tn n)).l2NormSq (u n) := ((@Fact.out IntegralPropertiesHold _) (M (tn n)).frameGeometry).integral_nonneg fun _ _ _ => by positivity
    calc _ ≤ 1 ^ 2 * (M (tn n)).l2NormSq (p.wordCombinationDeriv Mn (cn n) (γF n) (u n)) := h1
      _ ≤ CL * ‖γF n‖ ^ 2 * (M (tn n)).l2NormSq (u n) := by rw [one_pow, one_mul]; exact h2
      _ ≤ CL' * ‖γF n‖ ^ 2 * (M (tn n)).l2NormSq (u n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h3
      _ ≤ CL' * ‖γF n‖ ^ 2 * N := mul_le_mul_of_nonneg_left hNn (mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hlow : ∀ n, 0 ≤ (M (tn n)).l2NormSq (equationLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γF n) (u n)) := fun n =>
    ((@Fact.out IntegralPropertiesHold _) (M (tn n)).frameGeometry).integral_nonneg fun _ _ _ => by positivity
  have hlim : Tendsto (fun n => CL' * ‖γF n‖ ^ 2 * N) (l : Filter ι) (𝓝 0) := by
    have := ((hγF.norm.pow 2).const_mul CL').mul_const N
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall hlow) hup
theorem norm_sum_gammas_rho_apply_le {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (u : ConfigurationFibre r s V) (w : V) {K : ℝ} (hK : ‖u‖ ≤ K) :
    ‖∑ i, P.adjointSymbol i (P.infinitesimalAction (u.fst i) w)‖ ≤ ((∑ i, ‖P.adjointSymbol i‖) * ‖P.infinitesimalAction‖ * K) * ‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : ‖u.fst i‖ ≤ K := (PiLp.norm_apply_le _ i).trans ((norm_directSum_fst_le u).trans hK)
  calc ‖P.adjointSymbol i (P.infinitesimalAction (u.fst i) w)‖ ≤ ‖P.adjointSymbol i‖ * (‖P.infinitesimalAction‖ * ‖u.fst i‖ * ‖w‖) :=
        ((P.adjointSymbol i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (P.infinitesimalAction.le_opNorm₂ _ _) (norm_nonneg _))
    _ ≤ ‖P.adjointSymbol i‖ * (‖P.infinitesimalAction‖ * K * ‖w‖) := by gcongr
    _ = _ := by ring

theorem tendsto_l2NormSq_spinorRemainder_zero (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P)
    {b κ : ℝ} (hBig : IsLargeShift M b p.shift) {γ γF : ι → StandardInnerSpace p.numWords} {τ : ι → GaugeFactor r s → ℝ}
    (hLB : ∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n))
    (hγ : Tendsto γ (l : Filter ι) (𝓝 0))
    (hDΦ : Tendsto (fun n => (M (tn n)).l2NormSq fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a))
      (l : Filter ι) (𝓝 0)) {u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : ∀ᶠ n in (l : Filter ι), u n ∈ (Bn n).1.configCocycle.smoothSections) {N : ℝ}
    (hN : ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (u n) ≤ N) {K : ℝ}
    (hK : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) K) :
    Tendsto (fun n => (M (tn n)).l2NormSq (spinorLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γ n) (u n))) (l : Filter ι) (𝓝 0) := by
  have hP := h.1
  obtain ⟨CL, hCL⟩ := (@Fact.out ZeroOrderTermsL2Bound _) r s V X P 𝒜 B M hP h.2.1 p b κ hp hpx hBig
  set CL' := max CL 0
  set Cr := (∑ i, ‖P.adjointSymbol i‖) * ‖P.infinitesimalAction‖ * max K 0
  have hup : ∀ᶠ n in (l : Filter ι), (M (tn n)).l2NormSq (spinorLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γ n) (u n)) ≤
      2 * (Cr ^ 2 * (M (tn n)).l2NormSq (fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a))) +
        2 * (CL' * ‖γ n‖ ^ 2 * N) := by
    filter_upwards [hLB, hu, hN, hK] with n hL hun hNn hKn
    set Mn := (Bn n).metric M (tn n)
    have hp' := thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp
    set z : StabilizedConfiguration 𝒜 r s V p.numWords := ⟨tn n, cn n, γ n, γF n⟩
    have hLS := ((@Fact.out LinearizationMapsSections _) r s V X P 𝒜 (Bn n).1 Mn hP p z (τ n) hp' hpx hL.isConfiguration).2 (u n) hun
      (0, 0, 0) (Bn n).1.negativeActionCocycle.smoothSections.zero_mem
    have hdU := hLS.2.2.1 (γ n)
    have hv := associatedCocycles_valid hP Mn
    have hCP := (@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.positiveActionCocycle (Bn n).1.positiveActionCocycle
    have hzh := isSmoothSection_spinorLinearizationPrincipal hP hp' Mn hL.isConfiguration (ξ := ((0 : 𝒜.LocalFamily V), (0 : StandardInnerSpace p.numWords), (0 : StandardInnerSpace p.numWords)))
      ((Bn n).1.negativeActionCocycle.smoothSections.zero_mem).1
    have hrH : (Bn n).1.positiveActionCocycle.IsSmoothSection (spinorLinearizationRemainder p Mn (cn n) (γ n) (u n)) :=
      hCP.isSmoothSection_congr (hCP.isSmoothSection_sub hzh hLS.2.1) fun a x _ => by
        rw [linearizedAdjointEquation_eq_principal_sub_remainder z Mn (u n) (0, 0, 0) a x]; abel
    have hR2 : (Bn n).1.positiveActionCocycle.IsSmoothSection fun a x => (p.wordCombinationDeriv Mn (cn n) (γ n) (u n) a x).fst := (isSmoothSection_components_of_positiveFieldCocycle hP Mn hdU.1).1
    have hR1 : (Bn n).1.positiveActionCocycle.IsSmoothSection fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u n a x).fst i)
        (P.chiralOperator (Mn.frame a) ((cn n).potential a) ((cn n).matterField a) x)) :=
      hCP.isSmoothSection_congr (hCP.isSmoothSection_sub hrH hR2) fun a x _ => by simp only [spinorLinearizationRemainder, add_sub_cancel_right]
    have hchiralSec := ((@Fact.out HasSmoothOperations _) Mn (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_chiralOperator hL.isConfiguration.1.isConnection hL.isConfiguration.1.isSmoothSection
    have hn0 := l2NormSq_add_le (M (tn n)) (hCP.isSmooth_norm_sq hv.1 hrH).2.1 (hCP.isSmooth_norm_sq hv.1 hR1).2.1 (hCP.isSmooth_norm_sq hv.1 hR2).2.1
    have hn1 : (M (tn n)).l2NormSq (fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u n a x).fst i)
        (P.chiralOperator (Mn.frame a) ((cn n).potential a) ((cn n).matterField a) x))) ≤
        Cr ^ 2 * (M (tn n)).l2NormSq (fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a)) :=
      l2NormSq_le_sq_mul_of_norm_le (M (tn n)) (hCP.isSmooth_norm_sq hv.1 hR1).2.1
        (((@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.negativeActionCocycle (Bn n).1.negativeActionCocycle).isSmooth_norm_sq hv.2.1 hchiralSec).2.1 Cr fun a x hx =>
          norm_sum_gammas_rho_apply_le P _ _ ((hKn a x hx).trans (le_max_left _ _))
    have hn2 : (M (tn n)).l2NormSq (fun a x => (p.wordCombinationDeriv Mn (cn n) (γ n) (u n) a x).fst) ≤ CL' * ‖γ n‖ ^ 2 * N := by
      have h1 : (M (tn n)).l2NormSq (fun a x => (p.wordCombinationDeriv Mn (cn n) (γ n) (u n) a x).fst) ≤
          1 ^ 2 * (M (tn n)).l2NormSq (p.wordCombinationDeriv Mn (cn n) (γ n) (u n)) :=
        l2NormSq_le_sq_mul_of_norm_le (M (tn n)) (hCP.isSmooth_norm_sq hv.1 hR2).2.1
          (((@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle).isSmooth_norm_sq hv.2.2.2.2.2.1 hdU.1).2.1 1
          fun a x _ => by rw [one_mul]; exact norm_directSum_fst_le _
      have h2 := ((hCL (Bn n) z (τ n) hL).2.2.2.2 (u n) hun).1 (γ n)
      have h3 : 0 ≤ (M (tn n)).l2NormSq (u n) :=
        ((@Fact.out IntegralPropertiesHold _) (M (tn n)).frameGeometry).integral_nonneg fun _ _ _ => by positivity
      calc _ ≤ 1 ^ 2 * (M (tn n)).l2NormSq (p.wordCombinationDeriv Mn (cn n) (γ n) (u n)) := h1
        _ ≤ CL * ‖γ n‖ ^ 2 * (M (tn n)).l2NormSq (u n) := by rw [one_pow, one_mul]; exact h2
        _ ≤ CL' * ‖γ n‖ ^ 2 * (M (tn n)).l2NormSq (u n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h3
        _ ≤ CL' * ‖γ n‖ ^ 2 * N := mul_le_mul_of_nonneg_left hNn (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    have e : spinorLinearizationRemainder p Mn (cn n) (γ n) (u n) = fun a x => (∑ i, P.adjointSymbol i (P.infinitesimalAction ((u n a x).fst i)
        (P.chiralOperator (Mn.frame a) ((cn n).potential a) ((cn n).matterField a) x))) + (p.wordCombinationDeriv Mn (cn n) (γ n) (u n) a x).fst := rfl
    rw [e]
    refine hn0.trans ?_
    linarith
  have hlow : ∀ n, 0 ≤ (M (tn n)).l2NormSq (spinorLinearizationRemainder p ((Bn n).metric M (tn n)) (cn n) (γ n) (u n)) := fun n =>
    ((@Fact.out IntegralPropertiesHold _) (M (tn n)).frameGeometry).integral_nonneg fun _ _ _ => by positivity
  have hlim : Tendsto (fun n => 2 * (Cr ^ 2 * (M (tn n)).l2NormSq (fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a)
      ((cn n).matterField a))) + 2 * (CL' * ‖γ n‖ ^ 2 * N)) (l : Filter ι) (𝓝 0) := by
    have h1 := (hDΦ.const_mul (Cr ^ 2)).const_mul 2
    have h2 := (((hγ.norm.pow 2).const_mul CL').mul_const N).const_mul 2
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall hlow) hup
end

end LinearizationConvergence
end MonopoleEquations
