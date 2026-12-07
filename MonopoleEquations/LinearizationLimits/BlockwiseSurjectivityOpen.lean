import MonopoleEquations.LinearizationLimits.SurjectivityOpenAlongLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_pos_of_ne_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {v : 𝒜.LocalFamily W} (hv : v ∈ κ.smoothSections) (hne : v ≠ 0)
    (M0 : CompatibleMetric B) : 0 < M0.l2NormSq v := by
  by_contra hle
  push_neg at hle
  apply hne
  have hC := (@Fact.out HasSmoothSectionCalculus _) M0.frameGeometry κ κ
  have h0 := (orthonormalFrameMetric_hasIntegralProperties M0.frameGeometry).eq_zero_of_integral_nonpos (hC.isSmooth_norm_sq hκ hv.1).2.1 (fun _ _ _ => sq_nonneg _) hle
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have := h0 a x hx
    show v a x = 0
    simpa using this
  · exact hv.2 a x hx

theorem l2NormSq_smul [Fact IntegralPropertiesHold] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (M0 : CompatibleMetric B)
    (c : ℝ) (v : 𝒜.LocalFamily W) : M0.l2NormSq (c • v) = c ^ 2 * M0.l2NormSq v := by
  unfold CompatibleMetric.l2NormSq
  rw [← (orthonormalFrameMetric_hasIntegralProperties _).integral_const_mul]
  congr 1; funext a x
  simp [norm_smul, mul_pow]

theorem l2NormSq_eq_zero_of_vanish [Fact IntegralPropertiesHold] {W : Type} [NormedAddCommGroup W] (M0 : CompatibleMetric B) {f : 𝒜.LocalFamily W}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0) : M0.l2NormSq f = 0 := by
  unfold CompatibleMetric.l2NormSq
  rw [(orthonormalFrameMetric_hasIntegralProperties _).integral_congr (g := fun a x => (0 : ℝ) * (fun _ _ => (1 : ℝ)) a x) fun a x hx => by
    simp [h a x hx], (orthonormalFrameMetric_hasIntegralProperties _).integral_const_mul, zero_mul]

theorem l2Inner_fst_smul_left [Fact IntegralPropertiesHold] (M0 : CompatibleMetric B) (c : ℝ) (v y : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :
    M0.l2Inner (fun a x => ((c • v) a x).fst) (fun a x => (y a x).fst) =
      c * M0.l2Inner (fun a x => (v a x).fst) (fun a x => (y a x).fst) := by
  unfold CompatibleMetric.l2Inner
  rw [← (orthonormalFrameMetric_hasIntegralProperties _).integral_const_mul]
  congr 1; funext a x
  beta_reduce
  rw [show ((c • v) a x).fst = c • (v a x).fst from rfl, real_inner_smul_left]

theorem l2Inner_snd_smul_left [Fact IntegralPropertiesHold] (M0 : CompatibleMetric B) (c : ℝ) (v y : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :
    M0.l2Inner (fun a x => ((c • v) a x).snd) (fun a x => (y a x).snd) =
      c * M0.l2Inner (fun a x => (v a x).snd) (fun a x => (y a x).snd) := by
  unfold CompatibleMetric.l2Inner
  rw [← (orthonormalFrameMetric_hasIntegralProperties _).integral_const_mul]
  congr 1; funext a x
  beta_reduce
  rw [show ((c • v) a x).snd = c • (v a x).snd from rfl, real_inner_smul_left]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem deformationOperator_const_smul [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (c : ℝ) : P.unperturbedDeformationOperator e A (fun y => c • u y) x = c • P.unperturbedDeformationOperator e A u x := by
  have hDA : DeformationOperatorLocalCalculus := Fact.out
  rw [(hDA r s V P 0 hP).1 e A (fun y => c • u y) x (hu.const_smul c), (hDA r s V P 0 hP).1 e A u x hu]
  have hf : fderiv ℝ (fun y => c • u y) x = c • fderiv ℝ u x := fderiv_const_smul hu c
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hf, ContinuousLinearMap.smul_apply, map_smul, map_add, smul_add,
    Finset.smul_sum]

end CutoffAdjointEstimates

open CutoffAdjointEstimates in
theorem blockwiseSurjectiveIsOpen [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties]
    [Fact DeformationOperatorLocalCalculus] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact ExistsPrimalDecomposition]
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact CurvatureVolumeBounded] [Fact SourcesAreSmoothSections]
    [Fact WordValuesAreSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact CovariantDerivL2Estimate] [Fact WordValuesUniformlyBounded] [Fact WordValueTendstoModGauge] : BlockwiseSurjectiveIsOpen := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev p b hp hBig hC hO
  have hOS := (@Fact.out SourcesAreSmoothSections _) r s V X P 𝒜 B (M t') hP
  choose Cw hCw using fun i =>
    (@Fact.out WordValuesUniformlyBounded _) r s V X P 𝒜 B M hP hM b p.shift hBig (p.word i) (hp.2.1 i)
  have hVC := (@Fact.out WordValueTendstoModGauge _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev b p.shift hBig
    hC.2 hC.1
  have hbb : b ≤ |b| + ∑ i, |Cw i| :=
    (le_abs_self b).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
  have hCb : ∀ i, Cw i ≤ |b| + ∑ i, |Cw i| := fun i =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Cw j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg b)))
  have hC' : BoundedAlongConvergentFamily l M Bn tn cn B' c' (|b| + ∑ i, |Cw i|) := ⟨hC.1, hC.2.mono fun n hn =>
    ⟨hn.1, fun a x hx => (hn.2.1 a x hx).trans hbb, fun a x hx => (hn.2.2 a x hx).trans hbb⟩⟩
  have hw : ∀ i, (∀ᶠ n in (l : Filter ι),
      𝒜.IsNormBoundedBy (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) (|b| + ∑ i, |Cw i|)) ∧
      TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i))
        ((B'.metric M t').wordValue p.shift c' (p.word i)) := fun i =>
    ⟨(hev.and hC.2).mono fun n hn => fun a x hx =>
      ((hCw i (tn n) hn.1.1 (Bn n) (cn n) ⟨hn.1.2, hn.2.1⟩ hn.2.2.1 hn.2.2.2 (p.word i)
        (hOS.2.2.1 (p.word i))).1 a x hx).trans (hCb i), hVC (p.word i) (hp.2.1 i)⟩
  have key := isOpen_surjectivity_along_limits r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev p _ hp hC' hO hw
  refine ⟨key, ?_⟩
  by_contra hne
  have hfr : ∀ᶠ n in (l : Filter ι), ¬ p.IsBlockwiseSurjective ((Bn n).metric M (tn n)) (cn n) :=
    Ultrafilter.eventually_not.2 hne
  have hex : ∀ n, ∃ v : 𝒜.LocalFamily (DeformationDomainFiber r s V), ¬ p.IsBlockwiseSurjective ((Bn n).metric M (tn n)) (cn n) →
      v ∈ (Bn n).1.positiveFieldCocycle.smoothSections ∧ (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.unperturbedDeformationOperator ((M (tn n)).frame a) ((cn n).potential a) (v a) x = 0) ∧
      (∀ i, (M (tn n)).l2Inner (fun a x => (v a x).fst)
          (fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).fst) = 0 ∧
        (M (tn n)).l2Inner (fun a x => (v a x).snd)
          (fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).snd) = 0) ∧ v ≠ 0 := by
    intro n
    by_cases h : p.IsBlockwiseSurjective ((Bn n).metric M (tn n)) (cn n)
    · exact ⟨0, fun h' => absurd h h'⟩
    · simp only [ThickeningChoice.IsBlockwiseSurjective, not_forall] at h
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := h
      refine ⟨v, fun _ => ⟨hv1, hv2, fun i => ?_, hv4⟩⟩
      rw [← metric_l2Inner (Bn n) M (tn n), ← metric_l2Inner (Bn n) M (tn n)]
      exact hv3 i
  choose v hv using hex
  have hpos : ∀ᶠ n in (l : Filter ι), 0 < (M (tn n)).l2NormSq (v n) := hfr.mono fun n hn =>
    l2NormSq_pos_of_ne_zero ((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP).1 (hv n hn).1
      (hv n hn).2.2.2 (M (tn n))
  have hn1 : ∀ᶠ n in (l : Filter ι),
      (M (tn n)).l2NormSq ((√((M (tn n)).l2NormSq (v n)))⁻¹ • v n) = 1 := hpos.mono fun n hn => by
    rw [l2NormSq_smul, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have h0 := key (fun n => (√((M (tn n)).l2NormSq (v n)))⁻¹ • v n) 1
    ((hfr.and hn1).mono fun n hn => ⟨(Submodule.smul_mem _ _ (hv n hn.1).1).1, hn.2.le⟩)
    (tendsto_const_nhds.congr' (hfr.mono fun n hn => (l2NormSq_eq_zero_of_vanish (M (tn n)) fun a x hx => by
      have hU : IsOpen (𝒜.chartTarget a) := ((M (tn n)).frame_isSmoothOn a).isOpen
      show P.unperturbedDeformationOperator ((M (tn n)).frame a) ((cn n).potential a) (fun y => (√((M (tn n)).l2NormSq (v n)))⁻¹ • v n a y) x = 0
      rw [deformationOperator_const_smul hP _ _ (differentiableAt_of_contDiffOn_of_isOpen hU ((hv n hn).1.1.1 a) hx), (hv n hn).2.1 a x hx, smul_zero]).symm))
    (fun i => ⟨tendsto_const_nhds.congr' (hfr.mono fun n hn => by
        beta_reduce; rw [l2Inner_fst_smul_left, ((hv n hn).2.2.1 i).1, mul_zero]),
      tendsto_const_nhds.congr' (hfr.mono fun n hn => by
        beta_reduce; rw [l2Inner_snd_smul_left, ((hv n hn).2.2.1 i).2, mul_zero])⟩)
  have h1 : Tendsto (fun n => (M (tn n)).l2NormSq ((√((M (tn n)).l2NormSq (v n)))⁻¹ • v n)) (l : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' (hn1.mono fun n hn => hn.symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

instance instFactOpenSurjectivity
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties]
    [Fact DeformationOperatorLocalCalculus] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact ExistsPrimalDecomposition]
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact CurvatureVolumeBounded] [Fact SourcesAreSmoothSections]
    [Fact WordValuesAreSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact CovariantDerivL2Estimate] [Fact WordValuesUniformlyBounded] [Fact WordValueTendstoModGauge] : Fact BlockwiseSurjectiveIsOpen :=
  ⟨blockwiseSurjectiveIsOpen⟩

end MonopoleEquations
