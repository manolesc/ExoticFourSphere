import MonopoleEquations.NeckSplicingLimits.ChiralAdjointSmoothLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace BoundedSolutionChartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem mk_one_one_mem_unitary (g : GaugeAmbientAlgebra r s) (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ((1, 1, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (by simp) (Prod.ext (by simp) hg.1), Prod.ext (by simp) (Prod.ext (by simp) hg.2)⟩

theorem self_mem_subwords (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

theorem chiralOperatorAdjoint_congr_of_eventuallyEq (e : Frame) (A : GaugePotential r s) {f f' : RealFourSpace → V} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] f') :
    P.chiralOperatorAdjoint e A f x = P.chiralOperatorAdjoint e A f' x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem fst_sum_smul {N : ℕ} (γ : Fin N → ℝ) (v : Fin N → DeformationDomainFiber r s V) :
    (∑ i, γ i • v i).fst = ∑ i, γ i • (v i).fst := by
  have h : ∀ u : DeformationDomainFiber r s V, u.fst = orthogonalSumFst _ _ u := fun _ => rfl
  simp only [h, map_sum, map_smul]

theorem exists_chart_limit_of_boundedSolutionFamily [Fact LocalLimitOffFinite] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact TendstoSmoothLocallyClosureProperties] [Fact FieldEquationTransitionCovariance]
    [Fact ConnectionTransitionCovariance] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    {B : LiftedPrincipalBundle P 𝒜} (hP : P.IsQuaternionicUnitary) (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B)
    {ι : Type} (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (B' : B.EquivalentOffFinite) (z' : StabilizedConfiguration 𝒜 r s V p.numWords)
    (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (κ : ℝ)
    (hL : IsSolutionFamilyLimit (l : Filter ι) 𝒟 p (fun _ => ⟨B, hB⟩) z B' z' S g m)
    (hfam : BoundedSolutionFamily (l : Filter ι) 𝒟 p κ (fun _ => ⟨B, hB⟩) z)
    (ξ : ι → ThickenedTargetSpace 𝒜 V p.numWords) (hξ : IsBoundedChiralAdjointFamily (l : Filter ι) 𝒟 p z ξ) (c2 : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords)
    (hc2 : Tendsto (fun n => (ξ n).2) l (𝓝 c2)) (a : Fin 𝒜.numCharts) :
    ∃ u' : RealFourSpace → V, ContDiffOn ℝ ∞ u' (𝒜.chartTarget a) ∧
      TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => P.groupAction (g n a x) ((ξ n).1 a x)) u' ∧
      ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint ((B'.metric 𝒟.metric z'.time).frame a) (z'.configuration.potential a) u' x =
        (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration c2.1 a x).fst := by
  classical
  have hMA := @Fact.out IntegralPropertiesHold _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hR := hL.tendstoModGauge
  obtain ⟨⟨-, -, -, -, horthM, -⟩, -, ⟨-, -, hgP, hgM, -⟩, hval⟩ :=
    (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hactM : ∀ g v, P.groupAction g v = P.negativeAction (1, 1, g) v := fun g v => by
    have := congrFun (congrFun hgM g) v; simpa [gaugeAction] using this.symm
  have hactP : ∀ g v, P.groupAction g v = P.positiveAction (1, 1, g) v := fun g v => by
    have := congrFun (congrFun hgP g) v; simpa [gaugeAction] using this.symm
  have hiso : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, ‖P.groupAction g v‖ = ‖v‖ := fun g hg v => by
    rw [hactM]; exact horthM.norm_map _ (mk_one_one_mem_unitary g hg) v
  have hκM : B.negativeActionCocycle.IsOrthogonalCocycle := hval V P.negativeAction horthM
  have hUo : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  set Sa : Set RealFourSpace := (𝒜.chart a) '' (↑S ∩ (𝒜.chart a).source) with hSa
  have hSaf : Sa.Finite := (S.finite_toSet.inter_of_left _).image _
  have hUO : 𝒜.chartTarget a \ Sa = 𝒜.chartTargetOver (↑S)ᶜ a := chartTarget_diff_image_eq_chartTargetOver_compl 𝒜 S a
  have hOo : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := hUO ▸ hUo.sdiff hSaf.isClosed
  set M' := B'.metric 𝒟.metric z'.time with hM'
  have hcfg0 : M'.IsSmoothConfigurationSection z'.configuration := ⟨hL.isSolution_limit.isSmoothConfiguration, hL.isSolution_limit.matterField_mem_smoothSections⟩
  have hOp := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hp' : p.IsAdmissible B'.1 := ⟨hp.1, fun i => (hOp.2.1 _ (hp.2.1 i)).1 B'.1 B'.2.1, hp.2.2.1, hp.2.2.2⟩
  have hVS := (Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 M' hP p.shift z'.configuration hp.1 hcfg0
  have hw' : ContDiffOn ℝ ∞ (fun x => (p.wordCombination M' z'.configuration c2.1 a x).fst) (𝒜.chartTarget a) := by
    have := (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).contDiff.comp_contDiffOn ((hVS.2 p rfl hp' c2.1).1.1 a)
    exact this
  have hval_i : ∀ i, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => (ξ n).2.1 i • P.groupAction (g n a x) ((𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x).fst)
      (fun x => c2.1 i • (M'.wordValue p.shift z'.configuration (p.word i) a x).fst) := by
    intro i
    have h1 := hL.tendsto_wordValues i (p.word i) (self_mem_subwords _) a
    have h2 := tendstoSmoothLocally_clm_comp l (orthogonalSumFst _ _) h1
    have hci : Tendsto (fun n => (ξ n).2.1 i) l (𝓝 (c2.1 i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp
        ((continuous_fst.tendsto _).comp hc2)
    exact tendstoSmoothLocally_smul l h2 hci
  have hsum := tendstoSmoothLocally_finset_sum l hOo Finset.univ _ _ (fun i _ => hval_i i)
  have hww : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a \ Sa)
      (fun n x => P.groupAction (g n a x) ((p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 a x).fst))
      (fun x => (p.wordCombination M' z'.configuration c2.1 a x).fst) := by
    rw [hUO]
    have e1 : (fun n x => P.groupAction (g n a x) ((p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 a x).fst)) =
        fun n x => ∑ i, (ξ n).2.1 i • P.groupAction (g n a x) ((𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x).fst := by
      funext n x; simp only [ThickeningChoice.wordCombination, fst_sum_smul, map_sum, map_smul]
    have e2 : (fun x => (p.wordCombination M' z'.configuration c2.1 a x).fst) =
        fun x => ∑ i, c2.1 i • (M'.wordValue p.shift z'.configuration (p.word i) a x).fst := by
      funext x; simp only [ThickeningChoice.wordCombination, fst_sum_smul]
    rw [e1, e2]; exact hsum
  have hF : ContinuousOn (fun q : ℝ × RealFourSpace => ((𝒟.metric q.1).frame a).volumeDensity q.2) (univ ×ˢ 𝒜.chartTarget a) := by
    unfold Frame.volumeDensity
    exact ContinuousOn.inv₀
      ((ContinuousLinearMap.continuous_det.comp_continuousOn (𝒟.isSmoothFamily_metric a).continuousOn).abs)
      (fun q hq => abs_ne_zero.2 (det_ne_zero_of_isInvertible (((𝒟.metric q.1).frame_isSmoothOn a).isInvertible q.2 hq.2)))
  have hint : ∀ᶠ n in (l : Filter ι), (𝒟.metric (z n).time).frameGeometry.integral (fun b x => ‖(ξ n).1 b x‖ ^ 2) ≤ 1 := by
    filter_upwards [hξ] with n hn
    have hip := hn.2
    have h0 := (hMA (𝒟.metric (z n).time).frameGeometry).integral_nonneg
      (f := fun b x => ‖(ξ n).1 b x‖ ^ 2) (fun b x _ => sq_nonneg _)
    simp only [ThickeningChoice.spinorParameterInner, real_inner_self_eq_norm_sq] at hip
    nlinarith [sq_nonneg ‖(ξ n).2.1‖, sq_nonneg ‖(ξ n).2.2‖]
  have hL2 : ∀ Q ⊆ 𝒜.chartTarget a \ Sa, IsCompact Q → ∀ᶠ n in (l : Filter ι),
      ∫ y in Q, ‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric z'.time).frame a).volumeDensity y ≤ 2 := by
    intro Q hQ hQc
    have hQU : Q ⊆ 𝒜.chartTarget a := hQ.trans sdiff_subset
    filter_upwards [eventually_le_two_mul_of_tendsto l hF (fun y hy => volumeDensity_pos ((𝒟.metric z'.time).frame_isSmoothOn a) hy) hQc hQU hR.tendsto_time,
      hint, hξ] with n h1 h2 h3
    have hsm : ContDiffOn ℝ ∞ ((ξ n).1 a) (𝒜.chartTarget a) := h3.1.1.1.1 a
    have hcQ : ContinuousOn (fun y => 2 * (‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity y)) Q :=
      (continuousOn_const.mul (((hsm.continuousOn.norm).pow 2).mul
        (continuousOn_volumeDensity ((𝒟.metric (z n).time).frame_isSmoothOn a)))).mono hQU
    have hmono : ∫ y in Q, ‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric z'.time).frame a).volumeDensity y ≤
        ∫ y in Q, 2 * (‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _)
        (volumeDensity_nonneg _ _)) (hcQ.integrableOn_compact hQc) ?_
      refine (ae_restrict_iff' hQc.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
      calc ‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric z'.time).frame a).volumeDensity y
          ≤ ‖(ξ n).1 a y‖ ^ 2 * (2 * ((𝒟.metric (z n).time).frame a).volumeDensity y) :=
            mul_le_mul_of_nonneg_left (h1 y hy) (sq_nonneg _)
        _ = 2 * (‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity y) := by ring
    have hcf := (hCA (𝒟.metric (z n).time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmooth_norm_sq hκM h3.1.1.1
    have hci := setIntegral_mul_volumeDensity_le_integral ((𝒟.metric (z n).time).frameGeometry) (hMA _) hcf.2.1
      (fun b x _ => sq_nonneg _) a hQc hQU
    rw [integral_const_mul] at hmono
    have : ∫ y in Q, ‖(ξ n).1 a y‖ ^ 2 * ((𝒟.metric (z n).time).frame a).volumeDensity y ≤ 1 := hci.trans h2
    linarith
  have hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ ((z n).configuration.potential a) (𝒜.chartTarget a) := by
    filter_upwards [hfam] with n hn
    exact hn.1.isSmoothConfiguration.isConnection.smooth a
  have hξsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ ((ξ n).1 a) (𝒜.chartTarget a) := by
    filter_upwards [hξ] with n hn
    exact hn.1.1.1.1 a
  have heqn : ∀ᶠ n in (l : Filter ι), ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) ((ξ n).1 a) x =
      (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 a x).fst := by
    filter_upwards [hξ] with n hn
    exact hn.1.2 a
  have hAA : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a \ Sa)
      (fun n => gaugeTransform ((𝒟.metric (z n).time).frame a) (g n a) ((z n).configuration.potential a)) (z'.configuration.potential a) := by
    rw [hUO]; exact hR.tendsto_potential a
  have hgu : EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTarget a \ Sa) := by
    rw [hUO]; exact hR.eventuallyUnitary a
  obtain ⟨u', hu', hconv, heq'⟩ := exists_smooth_limit_of_chiralOperatorAdjoint_eq hP hactM hactP horthM.contDiff hiso l hUo hSaf
    (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric z'.time).frame a) (fun n => (𝒟.metric (z n).time).frame_isSmoothOn a)
    ((𝒟.metric z'.time).frame_isSmoothOn a) (tendstoSmoothLocally_apply_of_tendsto_time l hUo (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (𝒟.isSmoothFamily_metric a) hR.tendsto_time)
    (fun n => (z n).configuration.potential a) (z'.configuration.potential a) (fun n => g n a) hA (hL.isSolution_limit.isSmoothConfiguration.isConnection.smooth a) hAA hgu
    (fun n => (ξ n).1 a) hξsm (fun n x => (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 a x).fst)
    (fun x => (p.wordCombination M' z'.configuration c2.1 a x).fst) hw' heqn hww ((𝒟.metric z'.time).frame a).volumeDensity
    (continuousOn_volumeDensity ((𝒟.metric z'.time).frame_isSmoothOn a)) (fun x hx => volumeDensity_pos ((𝒟.metric z'.time).frame_isSmoothOn a) hx) 2 hL2
  refine ⟨u', hu', ?_, heq'⟩
  rw [← hUO]; exact hconv
end BoundedSolutionChartLimit
end MonopoleEquations
