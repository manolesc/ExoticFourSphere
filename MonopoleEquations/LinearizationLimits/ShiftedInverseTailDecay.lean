import MonopoleEquations.LinearizationLimits.CutoffApproximation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem l2NormSq_localize_one_sub_smul_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    {β : X → ℝ} (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) {v : 𝒜.LocalFamily W} (hv : κ.IsSmoothSection v) {Bv : ℝ}
    (hBv : 𝒜.IsNormBoundedBy v Bv) :
    M0.l2NormSq (fun c x => 𝒜.localize (fun q => 1 - β q) c x • v c x) ≤ Bv ^ 2 * M0.l2NormSq (𝒜.localize fun q => 1 - β q) := by
  have hAt := isAdmissible_of_fact 𝒜
  have hC := (‹Fact HasSmoothSectionCalculus›).out M0.frameGeometry κ κ
  have hs : κ.IsSmoothSection (fun c x => 𝒜.localize (fun q => 1 - β q) c x • v c x) :=
    hC.isSmoothSection_smul (hAt.isCompatible_localize _) (hAt.isSmooth_localize (contMDiff_const.sub hβ)) hv
  refine integral_le_const_mul_of_le M0.frameGeometry (isContinuous_norm_sq_of_isSmoothSection M0.frameGeometry hκ hs) (isContinuous_norm_sq_localize_one_sub hβ.continuous) _ fun c x hx => ?_
  rw [norm_smul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBv c x hx) 2) (sq_nonneg _)

section
variable {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B} {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendsto_setIntegral_norm_sq_shiftedInverse_sub [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorLocalCalculus]
    [Fact DeformationOperatorGlobalProperties] [Fact StandardRepresentationsCompatible] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    {m : ℝ} (hm : 0 < m) {f : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ}
    (hf : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) (hf' : B'.1.positiveFieldCocycle.IsSmoothSection f')
    (hfc : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction f f') (a : Fin 𝒜.numCharts) {K : Set RealFourSpace}
    (hKU : K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) (hK : IsCompact K) :
    Tendsto (fun n => ∫ x in K, ‖P.positiveGaugeAction (g n a x) (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) a x) -
      (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2) (l : Filter ι) (𝓝 0) ∧
    Tendsto (fun n => ∫ x in K, ‖P.negativeGaugeAction (g n a x)
      ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a x) -
      (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x‖ ^ 2) (l : Filter ι) (𝓝 0) := by
  have hAt := isAdmissible_of_fact 𝒜
  have hKa : K ⊆ 𝒜.chartTarget a := hKU.trans inter_subset_left
  obtain ⟨okp, -, hκp', -, hgp, -⟩ := standardRepresentation_cocycles_eq hP B'.1 (B'.metric M t')
  have hκnp : ∀ n, (Bn n).1.associatedCocycle P.domainFiberTangentAction = (Bn n).1.positiveFieldCocycle := fun n =>
    (standardRepresentation_cocycles_eq hP (Bn n).1 ((Bn n).metric M (tn n))).2.2.1
  have SPp := (‹Fact ConvergentSectionsCalculus›).out r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev (DeformationDomainFiber r s V) P.domainFiberTangentAction okp
  simp only [hκnp, hκp', hgp] at SPp
  have hCf : 𝒜.IsNormBoundedBy f' C := (SPp f f' (hf.mono fun n h => h.1) hf' hfc).1 C (hf.mono fun n h => h.2)
  have hpot' : (B'.metric M t').IsConnection c'.potential := hR.limit_isConfiguration.isConnection
  obtain ⟨-, hgr'⟩ := (‹Fact ShiftedInverseCharacterization›).out r s V X P 𝒜 B'.1 (B'.metric M t') hP m c'.potential hm hpot'
  obtain ⟨⟨hu'sec, -⟩, -⟩ := hgr' f' hf'
  obtain ⟨hWp', hWneg', -, -, -, -, -, -, hA'⟩ := (‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 B'.1 (B'.metric M t') hP
  obtain ⟨-, -, hdp', -, -⟩ := hA' c'.potential hpot'
  have hdpu' : B'.1.negativeFieldCocycle.IsSmoothSection ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) := hdp' _ hu'sec.1
  have hCm' := (‹Fact HasSmoothSectionCalculus›).out (B'.metric M t').frameGeometry B'.1.negativeFieldCocycle B'.1.negativeFieldCocycle
  obtain ⟨Bu, -, hBu⟩ := exists_isNormBoundedBy_of_isSmoothSection (B'.metric M t').frameGeometry hWp' hu'sec.1
  obtain ⟨Bχ, -, hBχ⟩ := exists_isNormBoundedBy_of_isSmoothSection (B'.metric M t').frameGeometry hWneg' hdpu'
  have hBχc : 𝒜.IsNormBoundedBy (𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f'))) Bχ := fun c x hx => by
    simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]; exact hBχ c x hx
  obtain ⟨C1, hC1, hloc⟩ := exists_setIntegral_le_mul_integral (M t').frameGeometry a hK hKa
  obtain ⟨CG, hCG, hGB⟩ := (‹Fact CurvatureVolumeBounded›).out r s V X P 𝒜 B M hP hM
  have ht' : t' ∈ Icc (-1 : ℝ) 2 := isClosed_Icc.mem_of_tendsto hR.tendsto_time (hev.mono fun n h => h.1)
  have hcomp := fun t (ht : t ∈ Icc (-1 : ℝ) 2) => (hGB t' ht').2.2.2 t ht
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (2 * C ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ) ^ 2 +
      ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 2) / min m 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 1 := ⟨_, rfl⟩
  have hK1p : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2p : 0 ≤ K2 := by rw [hK2]; positivity
  have hl : ∀ (β : X → ℝ) x, 𝒜.localize (fun q => 1 - β q) a x = 1 - 𝒜.localize β a x := fun _ _ => rfl
  have hmain : ∀ ε > 0, ∀ᶠ n in (l : Filter ι),
      (∫ x in K, ‖P.positiveGaugeAction (g n a x) (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) a x) -
        (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2) ≤
        ε * (3 * (C1 * (CG * K1) + volume.real K + C1 * Bu ^ 2)) ∧
      (∫ x in K, ‖P.negativeGaugeAction (g n a x)
        ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a x) -
        (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x‖ ^ 2) ≤
        ε * (4 * (C1 * (CG * K1) + C1 * (CG * K2) + volume.real K + C1 * Bχ ^ 2)) := by
    intro ε hε
    obtain ⟨β, hβ, -, hβO, hβ1, hβ2⟩ := (‹Fact PointsHaveZeroCapacity›).out r s V X P 𝒜 B (M t') hP S ε hε
    obtain ⟨an, bn, hev1, hSCa, hSCb⟩ := exists_cutoff_approximating_sections hP hM hR hev hm hf hf' hfc hCf hBu hBχ hε hβ hβO hβ1 hβ2
    rw [← hK1, ← hK2] at hev1
    have hunit := eventually_mem_unitary_of_isCompact (hR.eventuallyUnitary a) hK hKU
    have hua := eventually_norm_sub_le_of_isCompact (hSCa a) hK hKU (√ε) (Real.sqrt_pos.mpr hε)
    have hub := eventually_norm_sub_le_of_isCompact (hSCb a) hK hKU (√ε) (Real.sqrt_pos.mpr hε)
    have hsq : ∀ z : ℝ, 0 ≤ z → z ≤ √ε → z ^ 2 ≤ ε := fun z hz h => by
      have := pow_le_pow_left₀ hz h 2
      rwa [Real.sq_sqrt hε.le] at this
    have hCp' := (‹Fact HasSmoothSectionCalculus›).out (M t').frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle
    have hCm'' := (‹Fact HasSmoothSectionCalculus›).out (M t').frameGeometry B'.1.negativeFieldCocycle B'.1.negativeFieldCocycle
    have hsm1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun q => 1 - β q := contMDiff_const.sub hβ
    have h3u : ∫ x in K, ‖𝒜.localize (fun q => 1 - β q) a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2 ≤
        C1 * (Bu ^ 2 * ε) := by
      have hs := l2NormSq_localize_one_sub_smul_le (M t') hWp' hβ hu'sec.1 hBu
      refine (hloc _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWp' (hCp'.isSmoothSection_smul (hAt.isCompatible_localize _) (hAt.isSmooth_localize hsm1) hu'sec.1))
        fun _ _ _ => sq_nonneg _).trans ?_
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hβ1 (sq_nonneg _))) hC1.le
    have h3χ : ∫ x in K, ‖𝒜.localize (fun q => 1 - β q) a x •
        𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x‖ ^ 2 ≤ C1 * (Bχ ^ 2 * ε) := by
      have hs := l2NormSq_localize_one_sub_smul_le (M t') hWneg' hβ (hCm'.isSmoothSection_indicatorTarget hdpu') hBχc
      refine (hloc _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWneg' (hCm''.isSmoothSection_smul (hAt.isCompatible_localize _) (hAt.isSmooth_localize hsm1)
        (hCm'.isSmoothSection_indicatorTarget hdpu'))) fun _ _ _ => sq_nonneg _).trans ?_
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hβ1 (sq_nonneg _))) hC1.le
    have c3u : ContinuousOn (fun x => ‖𝒜.localize (fun q => 1 - β q) a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2) K :=
      ((((hAt.continuous_localize (f := fun q => 1 - β q) (continuous_const.sub hβ.continuous)).2 a).smul
        (hu'sec.1.1 a).continuousOn).mono hKa).norm.pow 2
    have c3χ : ContinuousOn (fun x => ‖𝒜.localize (fun q => 1 - β q) a x •
        𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x‖ ^ 2) K :=
      ((((hAt.continuous_localize (f := fun q => 1 - β q) (continuous_const.sub hβ.continuous)).2 a).smul
        ((hCm'.isSmoothSection_indicatorTarget hdpu').1 a).continuousOn).mono hKa).norm.pow 2
    filter_upwards [hev, hf, hev1, hunit, hua, hub] with n hn hfn hn1 hun hua hub
    obtain ⟨hW, hD, hG, ha, hb⟩ := hn1
    have hpot := hn.2.isConnection
    obtain ⟨-, hgrn⟩ := (‹Fact ShiftedInverseCharacterization›).out r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP m (cn n).potential hm hpot
    obtain ⟨⟨hun', -⟩, -⟩ := hgrn (f n) hfn.1
    obtain ⟨hWpn, hWmn, -, -, -, -, -, -, hAn⟩ :=
      (‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP
    obtain ⟨-, -, hdpn, -, -⟩ := hAn _ hpot
    have hCpn := (‹Fact HasSmoothSectionCalculus›).out (M t').frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle
    have hCmn := (‹Fact HasSmoothSectionCalculus›).out (M t').frameGeometry (Bn n).1.negativeFieldCocycle (Bn n).1.negativeFieldCocycle
    have hdGr : (Bn n).1.negativeFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n))) :=
      hdpn _ hun'.1
    have hdan : (Bn n).1.negativeFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationOperator (cn n).potential (an n)) := hdpn _ ha
    generalize ((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) = Gr at hW hD hun' hdGr ⊢
    generalize (M (tn n)).localDeformationOperator (cn n).potential Gr = DGr at hD hdGr ⊢
    generalize (M (tn n)).localDeformationOperator (cn n).potential (an n) = Dan at hD hG hdan ⊢
    have hsW : (Bn n).1.positiveFieldCocycle.IsSmoothSection (Gr - an n) := hCpn.isSmoothSection_sub hun'.1 ha
    have hsD : (Bn n).1.negativeFieldCocycle.IsSmoothSection (DGr - Dan) := hCmn.isSmoothSection_sub hdGr hdan
    have hsG : (Bn n).1.negativeFieldCocycle.IsSmoothSection (bn n - Dan) := hCmn.isSmoothSection_sub hb hdan
    have L1 : ∫ x in K, ‖(Gr - an n) a x‖ ^ 2 ≤ C1 * (CG * (M (tn n)).l2NormSq (Gr - an n)) :=
      (hloc _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWpn hsW) fun _ _ _ => sq_nonneg _).trans
        (mul_le_mul_of_nonneg_left (hcomp (tn n) hn.1 _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWpn hsW)
          fun _ _ _ => sq_nonneg _) hC1.le)
    have L2 : ∫ x in K, ‖(DGr - Dan) a x‖ ^ 2 ≤ C1 * (CG * (M (tn n)).l2NormSq (DGr - Dan)) :=
      (hloc _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWmn hsD) fun _ _ _ => sq_nonneg _).trans
        (mul_le_mul_of_nonneg_left (hcomp (tn n) hn.1 _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWmn hsD)
          fun _ _ _ => sq_nonneg _) hC1.le)
    have L3 : ∫ x in K, ‖(bn n - Dan) a x‖ ^ 2 ≤ C1 * (CG * (M (tn n)).l2NormSq (bn n - Dan)) :=
      (hloc _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWmn hsG) fun _ _ _ => sq_nonneg _).trans
        (mul_le_mul_of_nonneg_left (hcomp (tn n) hn.1 _ (isContinuous_norm_sq_of_isSmoothSection (M t').frameGeometry hWmn hsG)
          fun _ _ _ => sq_nonneg _) hC1.le)
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hCG.le) hC1.le
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hCG.le) hC1.le
    have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hCG.le) hC1.le
    constructor
    · have hpt : ∀ x ∈ K, ‖P.positiveGaugeAction (g n a x) (Gr a x) - (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2 ≤
          3 * (‖(Gr - an n) a x‖ ^ 2 + 0 + ε +
            ‖𝒜.localize (fun q => 1 - β q) a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2) := by
        intro x hx
        have h1 := hua x hx
        beta_reduce at h1
        have e : P.positiveGaugeAction (g n a x) (Gr a x) - (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x =
            P.positiveGaugeAction (g n a x) ((Gr - an n) a x) +
              (P.positiveGaugeAction (g n a x) (an n a x) - 𝒜.localize β a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x) +
              -(𝒜.localize (fun q => 1 - β q) a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x) := by
          rw [hl β x, Pi.sub_apply, Pi.sub_apply, positiveGaugeAction_sub P hP, sub_smul, one_smul]
          abel
        rw [e]
        refine (norm_add_three_sq_le _ _ _).trans ?_
        rw [norm_neg, norm_positiveGaugeAction_of_mem_unitary P hP (hun x hx)]
        have := hsq _ (norm_nonneg _) h1
        linarith
      have hI := setIntegral_le_of_le_mul_add hK (F := fun x => ‖P.positiveGaugeAction (g n a x) (Gr a x) - (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2)
        (h₁ := fun x => ‖(Gr - an n) a x‖ ^ 2) (h₂ := fun _ => 0)
        (h₃ := fun x => ‖𝒜.localize (fun q => 1 - β q) a x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2)
        (((hsW.1 a).continuousOn.mono hKa).norm.pow 2) continuousOn_const c3u (fun x _ => sq_nonneg _) hpt
      simp only [integral_zero, add_zero] at hI
      linarith
    · have hpt : ∀ x ∈ K, ‖P.negativeGaugeAction (g n a x) (DGr a x) - (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x‖ ^ 2 ≤
          4 * (‖(DGr - Dan) a x‖ ^ 2 + ‖(bn n - Dan) a x‖ ^ 2 + ε +
            ‖𝒜.localize (fun q => 1 - β q) a x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x‖ ^ 2) := by
        intro x hx
        have h1 := hub x hx
        beta_reduce at h1
        have hc : 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x =
            (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x := Set.indicator_of_mem (hKa hx) _
        have e : P.negativeGaugeAction (g n a x) (DGr a x) - (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x =
            P.negativeGaugeAction (g n a x) ((DGr - Dan) a x) + P.negativeGaugeAction (g n a x) (Dan a x - bn n a x) +
              (P.negativeGaugeAction (g n a x) (bn n a x) -
                𝒜.localize β a x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x) +
              -(𝒜.localize (fun q => 1 - β q) a x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x) := by
          rw [hl β x, hc, Pi.sub_apply, Pi.sub_apply, negativeGaugeAction_sub P hP, negativeGaugeAction_sub P hP, sub_smul, one_smul]
          abel
        rw [e]
        refine (norm_add_four_sq_le _ _ _ _).trans ?_
        rw [norm_neg, norm_negativeGaugeAction_of_mem_unitary P hP (hun x hx), norm_negativeGaugeAction_of_mem_unitary P hP (hun x hx), norm_sub_rev (Dan a x)]
        have := hsq _ (norm_nonneg _) h1
        simp only [Pi.sub_apply] at this ⊢
        linarith
      have hI := setIntegral_le_of_le_mul_add hK
        (F := fun x => ‖P.negativeGaugeAction (g n a x) (DGr a x) - (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x‖ ^ 2)
        (h₁ := fun x => ‖(DGr - Dan) a x‖ ^ 2) (h₂ := fun x => ‖(bn n - Dan) a x‖ ^ 2)
        (h₃ := fun x => ‖𝒜.localize (fun q => 1 - β q) a x •
          𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) a x‖ ^ 2)
        (((hsD.1 a).continuousOn.mono hKa).norm.pow 2) (((hsG.1 a).continuousOn.mono hKa).norm.pow 2) c3χ
        (fun x _ => sq_nonneg _) hpt
      linarith
  refine ⟨tendsto_zero_of_forall_eventually_norm_le_mul (D := 3 * (C1 * (CG * K1) + volume.real K + C1 * Bu ^ 2))
      fun ε hε => (hmain ε hε).mono fun n h => ?_,
    tendsto_zero_of_forall_eventually_norm_le_mul (D := 4 * (C1 * (CG * K1) + C1 * (CG * K2) + volume.real K + C1 * Bχ ^ 2))
      fun ε hε => (hmain ε hε).mono fun n h => ?_⟩
  · rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact h.1
  · rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact h.2

end

end ShiftedInverseEnergyEstimate
end MonopoleEquations
