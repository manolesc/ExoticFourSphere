import MonopoleEquations.LinearizationLimits.CutoffLinearizationIdentities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus] [Fact WordValuesAreSections]

theorem continuous_norm_localize_one_sub_sq {β : X → ℝ} (hβ : Continuous β) :
    𝒜.IsContinuous fun a x => ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2 :=
  ((@Fact.out AtlasPropertiesHold _) 𝒜).continuous_localize (f := fun q => ‖1 - β q‖ ^ 2) (by fun_prop)

theorem localize_smul_mem_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {β : X → ℝ} (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) {u : 𝒜.LocalFamily W}
    (hu : u ∈ κ.smoothSections) : (fun a x => 𝒜.localize β a x • u a x) ∈ κ.smoothSections := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  refine ⟨((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmoothSection_smul (hA.isCompatible_localize β) (hA.isSmooth_localize hβ) hu.1, fun a x hx => ?_⟩
  simp only [hu.2 a x hx, smul_zero]

theorem exists_l2NormSq_equationLinearization_cutoff_sub_le [Fact ZeroOrderTermsL2Bound] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} (hMs : CompatibleMetric.IsSmoothFamily M) {p : ThickeningChoice 𝒜 r s V}
    {b κ : ℝ} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P) (hBig : IsLargeShift M b p.shift) {B' : B.EquivalentOffFinite} {t' : ℝ}
    {c' : Configuration 𝒜 r s V} {τ' : GaugeFactor r s → ℝ} (hLB : LinearizationBounds M p b κ B' ⟨t', c', 0, 0⟩ τ')
    {u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu' : u' ∈ B'.1.configCocycle.smoothSections) {ξ' : ThickenedTargetSpace 𝒜 V p.numWords} (hξ' : ξ'.1 ∈ B'.1.negativeActionCocycle.smoothSections)
    {y' : 𝒜.LocalFamily (EquationFibre r s V)} (hy' : B'.1.equationCocycle.IsSmoothSection y')
    (hY : 𝒜.EqOnTargets (StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨t', c', 0, 0⟩ (B'.metric M t') τ' u' ξ') y') :
    ∃ K, ∀ β : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β → (∀ q, 0 ≤ β q ∧ β q ≤ 1) → ∀ ε₀ : ℝ,
      (M t').l2NormSq (𝒜.localize fun q => 1 - β q) ≤ ε₀ →
      (M t').l2NormSq (fun a => covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a)) ≤ ε₀ →
      (M t').l2NormSq (equationLinearizationPrincipal p (B'.metric M t') c' τ' (fun a x => 𝒜.localize β a x • u' a x)
        ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2) - y') ≤ K * ε₀ := by
  set M' := B'.metric M t'
  obtain ⟨hvP, hvM, hvSD, hvX, hvY, -, -, -⟩ := associatedCocycles_valid hP M'
  obtain ⟨CL, hCL⟩ := (@Fact.out ZeroOrderTermsL2Bound _) r s V X P 𝒜 B M hP hMs p b κ hp hpx hBig
  have hL := hCL B' ⟨t', c', 0, 0⟩ τ' hLB
  have hc : M'.IsSmoothConfigurationSection c' := hLB.isConfiguration
  obtain ⟨K1, hK1⟩ := exists_bound_of_isSmoothSection M'.frameGeometry hvY (isSmoothSection_equationLinearizationLocal hP hpx M' τ' hc.1 hu'.1 hξ'.1)
  obtain ⟨Ku, hKu⟩ := exists_bound_of_isSmoothSection M'.frameGeometry hvX hu'.1
  have hb := hLB.isNormBoundedBy_and_curvature_le.1
  set Kc := (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ'‖ * b * b
  set K2 := ((∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) + ∑ i, ‖P.symbol i‖) * Ku
  set vol := (M t').frameGeometry.integral fun _ _ => 1
  set CL' := max CL 0
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hG := (@Fact.out IntegralPropertiesHold _) (M t').frameGeometry
  have hvol : 0 ≤ vol := hG.integral_nonneg fun _ _ _ => zero_le_one
  refine ⟨3 * (K1 ^ 2 + K2 ^ 2 + Kc ^ 2 * (CL' * Ku ^ 2) * vol), fun β hβ hβ01 ε₀ h1 h2 => ?_⟩
  have hβc : Continuous β := hβ.continuous
  have hfs := hA.isSmooth_localize hβ
  set wu : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x => 𝒜.localize β a x • u' a x with hwu_def
  have hwu : wu ∈ B'.1.configCocycle.smoothSections := localize_smul_mem_smoothSections M'.frameGeometry hβ hu'
  have hwξ : (fun a x => 𝒜.localize β a x • ξ'.1 a x) ∈ B'.1.negativeActionCocycle.smoothSections := localize_smul_mem_smoothSections M'.frameGeometry hβ hξ'
  have hε0 : 0 ≤ ε₀ := le_trans (hG.integral_nonneg fun _ _ _ => by positivity) h1
  set Δ := p.extension.weightDeriv M' c' wu - p.extension.weightDeriv M' c' u'
  have hΔ : ‖Δ‖ ^ 2 ≤ CL' * Ku ^ 2 * ε₀ := by
    have e : Δ = p.extension.weightDeriv M' c' (wu - u') := weightDeriv_sub hP M' hpx hc.1.isSmoothSection hwu.1 hu'.1
    have hm : wu - u' ∈ B'.1.configCocycle.smoothSections := sub_mem hwu hu'
    have h3 := (hL.2.2.2.2 _ hm).2.2
    have h4 : (M t').l2NormSq (fun a x => ((wu - u') a x).snd) ≤ Ku ^ 2 * (M t').l2NormSq (𝒜.localize fun q => 1 - β q) := by
      refine l2NormSq_le_sq_mul_of_norm_le (M t') ?_ (continuous_norm_localize_one_sub_sq hβc) Ku fun a x hx => ?_
      · exact (((@Fact.out HasSmoothSectionCalculus _) (M t').frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle).isSmooth_norm_sq hvP (isSmoothSection_components_of_configCocycle hP M' hm.1).2).2.1
      · have e1 : ((wu - u') a x).snd = (𝒜.localize β a x - 1) • (u' a x).snd := by
          rw [sub_smul, one_smul]; rfl
        have e2 : ‖𝒜.localize β a x - 1‖ = ‖𝒜.localize (fun q => 1 - β q) a x‖ := by
          simp only [FiniteAtlas.localize, Function.comp_apply, Real.norm_eq_abs, abs_sub_comm]
        rw [e1, norm_smul, e2, mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_directSum_snd_le _).trans (hKu a x hx)) (norm_nonneg _)
    have h5 : 0 ≤ (M t').l2NormSq (fun a x => ((wu - u') a x).snd) := hG.integral_nonneg fun _ _ _ => by positivity
    rw [e]
    calc _ ≤ CL * (M t').l2NormSq (fun a x => ((wu - u') a x).snd) := h3
      _ ≤ CL' * (M t').l2NormSq (fun a x => ((wu - u') a x).snd) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h5
      _ ≤ CL' * (Ku ^ 2 * ε₀) := mul_le_mul_of_nonneg_left
          (h4.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) (le_max_right _ _)
      _ = _ := by ring
  have hsm : B'.1.equationCocycle.IsSmoothSection (equationLinearizationPrincipal p M' c' τ' wu ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2)) :=
    ((@Fact.out HasSmoothSectionCalculus _) M'.frameGeometry B'.1.equationCocycle B'.1.equationCocycle).isSmoothSection_sub (isSmoothSection_equationLinearizationLocal hP hpx M' τ' hc.1 hwu.1 hwξ.1)
      (isSmoothSection_equationWeightTerm hP (thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp) hpx M' τ' hc wu ξ'.2.2)
  have hcf := (((@Fact.out HasSmoothSectionCalculus _) M'.frameGeometry B'.1.equationCocycle B'.1.equationCocycle).isSmooth_norm_sq hvY
    (((@Fact.out HasSmoothSectionCalculus _) M'.frameGeometry B'.1.equationCocycle B'.1.equationCocycle).isSmoothSection_sub hsm hy')).2.1
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(equationLinearizationPrincipal p M' c' τ' wu ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2) - y') a x‖ ≤
      K1 * ‖𝒜.localize (fun q => 1 - β q) a x‖ + K2 * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ +
        Kc * ‖Δ‖ := by
    intro a x hx
    have hy := hY a hx
    rw [linearizedEquation_eq_local_sub_sub] at hy
    have hr : equationLinearizationRemainder p M' c' 0 u' a x = 0 := by
      simp [equationLinearizationRemainder, ThickeningChoice.wordCombinationDeriv, orthogonalSumMk]
    have hUo : IsOpen (𝒜.chartTarget a) := hA.isOpen_chartTarget a
    have hdf : DifferentiableAt ℝ (𝒜.localize β a) x :=
      ((hfs a).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by simp)
    have hdu : DifferentiableAt ℝ (u' a) x :=
      ((hu'.1.1 a).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by simp)
    have hcut := equationPrincipal_cutoff_smul p.extension M' c' τ' u' ξ'.1 (𝒜.localize β) a x hdf hdu
    have hzb := equationWeightTerm_sub p M' c' τ' wu u' ξ'.2.2 a x
    have e : (equationLinearizationPrincipal p M' c' τ' wu ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2) - y') a x =
        (𝒜.localize β a x - 1) • equationLinearizationLocal p.extension M' c' τ' u' ξ'.1 a x +
          orthogonalSumMk ((∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).fst)).snd)
            (∑ i, P.symbol i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).snd)) -
          orthogonalSumMk (P.scaledMomentMap τ' (Δ (c'.matterField a x)) (c'.matterField a x)) 0 := by
      rw [Pi.sub_apply, Pi.sub_apply, ← hy, hr, sub_zero]
      simp only [equationLinearizationPrincipal]
      rw [hcut, ← hzb, sub_smul, one_smul]
      abel
    rw [e]
    have hcov : ‖covariantDeriv (M'.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ = ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ := rfl
    have hK1' := hK1 a x hx
    have hKu' := hKu a x hx
    have hb' := hb a x hx
    have t1 : ‖(𝒜.localize β a x - 1) • equationLinearizationLocal p.extension M' c' τ' u' ξ'.1 a x‖ ≤ K1 * ‖𝒜.localize (fun q => 1 - β q) a x‖ := by
      have e2 : ‖𝒜.localize β a x - 1‖ = ‖𝒜.localize (fun q => 1 - β q) a x‖ := by
        simp only [FiniteAtlas.localize, Function.comp_apply, Real.norm_eq_abs, abs_sub_comm]
      rw [norm_smul, e2, mul_comm]
      exact mul_le_mul_of_nonneg_right hK1' (norm_nonneg _)
    have t2 : ‖(orthogonalSumMk ((∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).fst)).snd)
        (∑ i, P.symbol i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).snd)) : EquationFibre r s V)‖ ≤
        K2 * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ := by
      refine (norm_orthogonalSumMk_le _ _).trans ?_
      have c1 := (norm_directSum_snd_le _).trans (norm_sum_apply_directionalDeriv_smul_le (M'.frame a) (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s)) (𝒜.localize β a) x (u' a x).fst)
      have c2 := norm_sum_apply_directionalDeriv_smul_le (M'.frame a) P.symbol (𝒜.localize β a) x (u' a x).snd
      rw [hcov] at c1 c2
      have n1 : ‖(u' a x).fst‖ ≤ Ku := (norm_directSum_fst_le _).trans hKu'
      have n2' : ‖(u' a x).snd‖ ≤ Ku := (norm_directSum_snd_le _).trans hKu'
      have p1 : 0 ≤ ∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have p2 : 0 ≤ ∑ i, ‖P.symbol i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have pc := norm_nonneg (covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x)
      calc _ ≤ (∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * ‖(u' a x).fst‖ +
            (∑ i, ‖P.symbol i‖) * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * ‖(u' a x).snd‖ := add_le_add c1 c2
        _ ≤ (∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * Ku +
            (∑ i, ‖P.symbol i‖) * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * Ku :=
          add_le_add (mul_le_mul_of_nonneg_left n1 (mul_nonneg p1 pc))
            (mul_le_mul_of_nonneg_left n2' (mul_nonneg p2 pc))
        _ = _ := by simp only [K2]; ring
    have t3 : ‖(orthogonalSumMk (P.scaledMomentMap τ' (Δ (c'.matterField a x)) (c'.matterField a x)) 0 : EquationFibre r s V)‖ ≤ Kc * ‖Δ‖ := by
      refine (norm_orthogonalSumMk_le _ _).trans ?_
      rw [norm_zero, add_zero]
      refine (norm_scaledMomentMap_le P τ' _ _).trans ?_
      have hΦ0 := norm_nonneg (c'.matterField a x)
      have hm0 : 0 ≤ ∑ a, ‖P.polarizedMomentMap a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hΔΦ : ‖Δ (c'.matterField a x)‖ ≤ ‖Δ‖ * b := (Δ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
      calc (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ'‖ * ‖Δ (c'.matterField a x)‖ * ‖c'.matterField a x‖
          ≤ (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ'‖ * (‖Δ‖ * b) * b := by
            have hb0 : 0 ≤ b := hΦ0.trans hb'
            have s1 : (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ'‖ * ‖Δ (c'.matterField a x)‖ ≤ (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ'‖ * (‖Δ‖ * b) :=
              mul_le_mul_of_nonneg_left hΔΦ (mul_nonneg hm0 (norm_nonneg _))
            exact mul_le_mul s1 hb' hΦ0 (mul_nonneg (mul_nonneg hm0 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) hb0))
        _ = Kc * ‖Δ‖ := by simp only [Kc]; ring
    calc _ ≤ ‖(𝒜.localize β a x - 1) • equationLinearizationLocal p.extension M' c' τ' u' ξ'.1 a x +
          orthogonalSumMk ((∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).fst)).snd)
            (∑ i, P.symbol i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • (u' a x).snd))‖ +
          ‖(orthogonalSumMk (P.scaledMomentMap τ' (Δ (c'.matterField a x)) (c'.matterField a x)) 0 : EquationFibre r s V)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
  have hmain := l2NormSq_le_of_norm_le_add_add (M t') hcf (continuous_norm_localize_one_sub_sq hβc) (isContinuous_norm_covariantDeriv_sq (M t') hβ) K1 K2 (Kc * ‖Δ‖) hpt
  refine hmain.trans ?_
  have hΔ' : (Kc * ‖Δ‖) ^ 2 * vol ≤ Kc ^ 2 * (CL' * Ku ^ 2) * ε₀ * vol := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Kc]) hvol
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg K1), mul_le_mul_of_nonneg_left h2 (sq_nonneg K2)]

theorem exists_l2NormSq_spinorLinearizationPrincipal_cutoff_sub_le (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {B' : B.EquivalentOffFinite} {t' : ℝ}
    {c' : Configuration 𝒜 r s V} (hc : (B'.metric M t').IsSmoothConfigurationSection c')
    (hD' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator ((M t').frame a) (c'.potential a) (c'.matterField a) x = 0)
    (u' : 𝒜.LocalFamily (ConfigurationFibre r s V)) {ξ' : ThickenedTargetSpace 𝒜 V p.numWords} (hξ' : ξ'.1 ∈ B'.1.negativeActionCocycle.smoothSections)
    {h' : 𝒜.LocalFamily V} (hh' : B'.1.positiveActionCocycle.IsSmoothSection h')
    (hH : 𝒜.EqOnTargets (StabilizedConfiguration.linearizedAdjointEquation (p := p) ⟨t', c', 0, 0⟩ (B'.metric M t') u' ξ') h') :
    ∃ K, ∀ β : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β → ∀ ε₀ : ℝ,
      (M t').l2NormSq (𝒜.localize fun q => 1 - β q) ≤ ε₀ →
      (M t').l2NormSq (fun a => covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a)) ≤ ε₀ →
      (M t').l2NormSq (spinorLinearizationPrincipal p (B'.metric M t') c' ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2) - h') ≤ K * ε₀ := by
  set M' := B'.metric M t'
  obtain ⟨hvP, hvM, -, -, -, -, -, -⟩ := associatedCocycles_valid hP M'
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hspinDeriv := ((@Fact.out HasSmoothOperations _) M' (0 : GaugeFactor r s → ℝ) hP).isSmoothSection_chiralSpinorDeriv hc.1.isConnection hξ'.1
  obtain ⟨K1, hK1⟩ := exists_bound_of_isSmoothSection M'.frameGeometry hvP hspinDeriv
  obtain ⟨Kξ, hKξ⟩ := exists_bound_of_isSmoothSection M'.frameGeometry hvM hξ'.1
  set K2 := (∑ i, ‖P.adjointSymbol i‖) * Kξ
  refine ⟨3 * (K1 ^ 2 + K2 ^ 2), fun β hβ ε₀ h1 h2 => ?_⟩
  have hβc : Continuous β := hβ.continuous
  have hfs := hA.isSmooth_localize hβ
  have hwξ : (fun a x => 𝒜.localize β a x • ξ'.1 a x) ∈ B'.1.negativeActionCocycle.smoothSections := localize_smul_mem_smoothSections M'.frameGeometry hβ hξ'
  have hsm : B'.1.positiveActionCocycle.IsSmoothSection (spinorLinearizationPrincipal p M' c' ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2)) :=
    isSmoothSection_spinorLinearizationPrincipal hP (thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp) M' hc (ξ := ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2)) hwξ.1
  have hCP := (@Fact.out HasSmoothSectionCalculus _) M'.frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle
  have hcf := (hCP.isSmooth_norm_sq hvP (hCP.isSmoothSection_sub hsm hh')).2.1
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(spinorLinearizationPrincipal p M' c' ((fun a x => 𝒜.localize β a x • ξ'.1 a x), ξ'.2) - h') a x‖ ≤
      K1 * ‖𝒜.localize (fun q => 1 - β q) a x‖ + K2 * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ + 0 := by
    intro a x hx
    have hy := hH a hx
    rw [linearizedAdjointEquation_eq_principal_sub_remainder] at hy
    have hr : spinorLinearizationRemainder p M' c' 0 u' a x = 0 := by
      have hd : P.chiralOperator (M'.frame a) (c'.potential a) (c'.matterField a) x = 0 := hD' a x hx
      simp [spinorLinearizationRemainder, ThickeningChoice.wordCombinationDeriv, hd]
    have hUo : IsOpen (𝒜.chartTarget a) := hA.isOpen_chartTarget a
    have hdf : DifferentiableAt ℝ (𝒜.localize β a) x :=
      ((hfs a).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by simp)
    have hdξ : DifferentiableAt ℝ (ξ'.1 a) x :=
      ((hξ'.1.1 a).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by simp)
    have hcut := spinorLinearizationPrincipal_cutoff_smul_sub p M' c' ξ' (𝒜.localize β) a x hdf hdξ
    rw [Pi.sub_apply, Pi.sub_apply, ← hy, hr, sub_zero, hcut, add_zero]
    have e2 : ‖𝒜.localize β a x - 1‖ = ‖𝒜.localize (fun q => 1 - β q) a x‖ := by
      simp only [FiniteAtlas.localize, Function.comp_apply, Real.norm_eq_abs, abs_sub_comm]
    have t1 : ‖(𝒜.localize β a x - 1) • P.chiralOperatorAdjoint (M'.frame a) (c'.potential a) (ξ'.1 a) x‖ ≤ K1 * ‖𝒜.localize (fun q => 1 - β q) a x‖ := by
      rw [norm_smul, e2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK1 a x hx) (norm_nonneg _)
    have t2 : ‖∑ i, P.adjointSymbol i ((M'.frame a).directionalDeriv i (𝒜.localize β a) x • ξ'.1 a x)‖ ≤
        K2 * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ := by
      refine (norm_sum_apply_directionalDeriv_smul_le (M'.frame a) P.adjointSymbol (𝒜.localize β a) x (ξ'.1 a x)).trans ?_
      have p2 : 0 ≤ ∑ i, ‖P.adjointSymbol i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have pc := norm_nonneg (covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x)
      calc (∑ i, ‖P.adjointSymbol i‖) * ‖covariantDeriv (M'.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * ‖ξ'.1 a x‖
          ≤ (∑ i, ‖P.adjointSymbol i‖) * ‖covariantDeriv ((M t').frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * Kξ :=
            mul_le_mul_of_nonneg_left (hKξ a x hx) (mul_nonneg p2 pc)
        _ = _ := by simp only [K2]; ring
    exact (norm_sub_le _ _).trans (add_le_add t1 t2)
  have hmain := l2NormSq_le_of_norm_le_add_add (M t') hcf (continuous_norm_localize_one_sub_sq hβc) (isContinuous_norm_covariantDeriv_sq (M t') hβ) K1 K2 0 hpt
  refine hmain.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg K1), mul_le_mul_of_nonneg_left h2 (sq_nonneg K2)]

end LinearizationConvergence
end MonopoleEquations
