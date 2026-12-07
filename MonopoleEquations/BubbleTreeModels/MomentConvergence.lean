import MonopoleEquations.BubbleTreeModels.VertexNodeTransform
import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentIntegralContinuity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem momentFunctional_eq_sum_integral {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (ε₀ : ℝ)
    (α : MomentFunctionalIndex 𝒜 r s V N) : T.momentFunctional M C H ε₀ α = ∑ as, ∫ θ, momentIntegrand T M C ε₀ α as θ ∂(α.shape.parameterMeasure H) := rfl

theorem momentFunctional_ofStabilizedConfiguration {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V N) (χ : Fin k → ThickenedTargetSpace 𝒜 V N)
    (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (ε₀ : ℝ) (α : MomentFunctionalIndex 𝒜 r s V N) :
    (BubbleTree.ofStabilizedConfiguration B' z χ).momentFunctional M C H ε₀ α = ∫ θ, momentIntegrand (BubbleTree.ofStabilizedConfiguration B' z χ) M C ε₀ α (fun _ => none) θ ∂(α.shape.parameterMeasure H) := by
  rw [momentFunctional_eq_sum_integral]
  refine Finset.sum_eq_single _ (fun as _ h => absurd (funext fun i => ?_) h) (by simp)
  cases as i with
  | none => rfl
  | some v => exact v.elim0

end MonopoleEquations.MomentIntegralContinuity
namespace MonopoleEquations
open MomentIntegralContinuity

theorem tendstoMoments [Fact TendstoIntegralOfContinuousConvergence] [Fact ContinuousWeightDensityOnTree] [Fact SampleFunctionalsBounded] [Fact TendstoWeightDensity] [Fact TendstoCoordinates] [Fact TendstoLinkCoordinates]
    [Fact TendstoSampleFunctionals] [Fact SpreadEnergyTight] [Fact VertexRegionsEventuallyDisjoint] [Fact ExistsInvariantMeasuresAndCutoffs] [Fact LeftRightMulIsDoubleCover] : TendstoMoments := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA H α
  have hTC := fun T' h => (Fact.out : ContinuousWeightDensityOnTree) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C T' hA.threshold_pos h α.shape α.well_formed.1
  have hCB := fun c R h => (Fact.out : SampleFunctionalsBounded) r s V X P 𝒜 B hB 𝒟 hS p C α.shape c R h
  have hW := (Fact.out : TendstoWeightDensity) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA α.shape α.well_formed.1
  have hCo := (Fact.out : TendstoCoordinates) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA α.shape α.well_formed.1
  have hL := (Fact.out : TendstoLinkCoordinates) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA α.shape α.well_formed.1
  have hCl := (Fact.out : TendstoSampleFunctionals) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA α.shape α.well_formed.1
  have hTi := (Fact.out : SpreadEnergyTight) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA
  have hAp := (Fact.out : VertexRegionsEventuallyDisjoint) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv hA
  obtain ⟨-, i1, i2⟩ := (Fact.out : ExistsInvariantMeasuresAndCutoffs).1 r s
  obtain ⟨-, i3, i4⟩ := (Fact.out : ExistsInvariantMeasuresAndCutoffs).1 1 0
  have hN : 0 < α.shape.bound := one_pos.trans_le α.well_formed.1.1
  have ht : ∀ᶠ n in (l : Filter ι), |(z n).time| ≤ |T.configuration.time| + 1 := by
    have : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (hA.tendsto_changeCharts (𝒜.chartIndex (Classical.arbitrary X))).tendsto_base.tendsto_time
    exact (this.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun n h => h.le
  choose b hb using fun j => hCB (α.sampleFunctional j) (|T.configuration.time| + 1) (α.well_formed.2.2.2.2 j)
  obtain ⟨D, hD0, hD⟩ := exists_norm_momentIntegrand_le_mul_abs_weightDensity (ε₀ := ε₀) 𝒟.metric C α k b
  have hF : ∀ᶠ n in (l : Filter ι), ∀ θ : α.shape.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) →
      ‖momentIntegrand (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C ε₀ α (fun _ => none) θ‖ ≤
        D * |(BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).weightDensity 𝒟.metric C α.shape (fun _ => none) θ ε₀| := by
    filter_upwards [ht, hA.eventually_trivialTree_isAdmissible] with n h1 h2 θ hθ
    exact hD _ _ _ fun h j q => hb q ε₀ k _ h2 h1 _ θ j hθ h
  choose K hK hKp hKs using fun as => (hTC T hA.tree_isAdmissible as).1
  choose Ra hRa hRt using fun a => hTi a α.shape.bound⁻¹ (inv_pos.2 hN)
  obtain ⟨R, ⟨hR2, hRρ⟩, hRK, hRR⟩ := ((eventually_norm_le_of_innerCutoff_ne_zero C).and ((eventually_all.2 fun as =>
    eventually_subset_parameterBox (hK as) (hKp as)).and (eventually_all.2 fun a => eventually_ge_atTop (Ra a)))).exists
  have hR : 0 < R := by linarith
  have hKP : parameterBox α.shape r s R ⊆ {θ | ∀ i, 0 < (θ.2 i).2.1} := fun θ hθ i =>
    (inv_pos.2 hR).trans_le ((mem_parameterBox.1 hθ).2 i).2.1
  have hΦP : ∀ (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) n, ∀ θ ∈ parameterBox α.shape r s R, ∀ i, 0 < ((transformParameters α.shape (g n)
      (fun i => vertexNodeTransform 𝒟 z T g lam ch zv gv n (α.shape.chartIndex i) (as i)) θ).2 i).2.1 := fun as n θ hθ i =>
    mul_pos (vertexNodeTransform_scale_pos hA n _ _) (hKP hθ i)
  have hj : ∀ as : Fin α.shape.numNodes → Option (Fin T.numVertices), (∀ i, BasePointInChartSource T (α.shape.chartIndex i) (as i)) → ∀ᶠ n in (l : Filter ι), 0 < rescalingVolumeFactor 𝒟 z T lam zv α.shape as n ∧
      ∀ i, (vertexNodeTransform 𝒟 z T g lam ch zv gv n (α.shape.chartIndex i) (as i)).linearPart.det ≠ 0 := fun as ho => by
    choose d hd0 hd using fun i => exists_tendsto_det_vertexNodeTransform_ne_zero hA (ho i)
    filter_upwards [eventually_all.2 fun i => (hd i).eventually_ne (hd0 i)] with n hn
    refine ⟨?_, hn⟩
    rw [← prod_volumeFactor_vertexNodeTransform hA]
    exact Finset.prod_pos fun i _ => mul_pos (pow_pos (vertexNodeTransform_scale_pos hA n _ _) 5) (abs_pos.2 (hn i))
  simp only [momentFunctional_ofStabilizedConfiguration]
  rw [momentFunctional_eq_sum_integral]
  refine tendsto_integral_of_rescaled_convergence Fact.out (α.shape.parameterMeasure H) l (parameterBox α.shape r s R) (avoidingParameters α.shape r s (unionLinesThroughPairs (specialPoints T))) (isCompact_parameterBox _ _)
    (isOpen_avoidingParameters _ (isClosed_unionLinesThroughPairs specialPoints_finite))
    (measure_mono_null (fun _ h => h.2) (ae_mem_avoidingParameters H α.shape (volume_unionLinesThroughPairs specialPoints_finite)))
    (fun as : Fin α.shape.numNodes → Option (Fin T.numVertices) => ∀ i, BasePointInChartSource T (α.shape.chartIndex i) (as i)) _ _
    (fun as n => transformParameters α.shape (g n) fun i => vertexNodeTransform 𝒟 z T g lam ch zv gv n (α.shape.chartIndex i) (as i))
    (fun as n => rescalingVolumeFactor 𝒟 z T lam zv α.shape as n)
    (fun as n => MomentIntegralContinuity.parameterImageRegion α.shape (fun i => vertexNodeTransform 𝒟 z T g lam ch zv gv n (α.shape.chartIndex i) (as i)) R)
    (fun as => (continuousOn_momentIntegrand T _ C (hTC T hA.tree_isAdmissible as).2.1 (hTC T hA.tree_isAdmissible as).2.2.2).mono hKP)
    (fun as => (ae_scale_pos H α.shape).mono fun θ h1 h2 => momentIntegrand_eq_zero_of_weightDensity_eq_zero T _ C
      (by by_contra h; exact h2 (hRK as (hKs as θ h1 h))))
    (fun as h θ => momentIntegrand_eq_zero_of_weightDensity_eq_zero T _ C ?_) ?_ (fun as ho => ?_) (fun as as' ho ho' h => ?_) ?_
    (fun as ho => ?_) fun as ho θ θ₀ h0 hθ hl => ?_
  · by_contra h'
    refine h fun i v hv => ?_
    have := ((factors_ne_zero_of_weightDensity_ne_zero T _ C h').2 i).1
    rw [hv] at this
    by_contra h2
    exact this (if_neg h2)
  · filter_upwards [hA.eventually_trivialTree_isAdmissible] with n hn
    obtain ⟨⟨K', k1, k2, k3⟩, k4, -, k5⟩ := hTC _ hn fun _ => none
    exact (((continuousOn_momentIntegrand _ _ C k4 k5).mono k2).integrableOn_compact k1).integrable_of_ae_notMem_eq_zero
      ((ae_scale_pos H α.shape).mono fun θ h1 h2 => momentIntegrand_eq_zero_of_weightDensity_eq_zero _ _ C (by by_contra h; exact h2 (k3 θ h1 h)))
  · filter_upwards [hj as ho] with n hn
    refine ⟨hn.1, (isClosed_parameterImageRegion _ _ _).measurableSet, ?_, preimage_transformParameters_parameterImageRegion _ _ _ (fun i => vertexNodeTransform_scale_pos hA n _ _) hn.2 R⟩
    rw [← prod_volumeFactor_vertexNodeTransform hA]
    exact measurePreserving_transformParameters H _ _ _ (fun i => vertexNodeTransform_scale_pos hA n _ _) hn.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    filter_upwards [eventually_disjoint_region_vertexNodeTransform hA hR (hAp (α.shape.chartIndex i) R) hi (ho i) (ho' i)] with n hn
    exact Set.disjoint_left.2 fun θ h1 h2 => Set.disjoint_left.1 hn (h1.2 i) (h2.2 i)
  · filter_upwards [eventually_all.2 hRt] with n hn
    filter_upwards [ae_scale_pos H α.shape] with θ hp hne
    obtain ⟨w1, w2⟩ := factors_ne_zero_of_weightDensity_ne_zero _ 𝒟.metric C (fun h => hne (momentIntegrand_eq_zero_of_weightDensity_eq_zero _ _ C h))
    have hle := scale_le_one_of_scaleRatio_lt _ α.well_formed.1 hp fun i => (w2 i).2.2
    have : ∀ i, ∃ o, BasePointInChartSource T (α.shape.chartIndex i) o ∧ θ.2 i ∈ (vertexNodeTransform 𝒟 z T g lam ch zv gv n (α.shape.chartIndex i) o).imageRegion R := fun i => by
      have hinv : R⁻¹ ≤ (Ra (α.shape.chartIndex i))⁻¹ := inv_anti₀ (one_pos.trans (hRa _)) (hRR _)
      rcases hn (α.shape.chartIndex i) _ _ (hp i) (w2 i).1 ((inv_le_iff_one_le_mul₀' hN).2 (w2 i).2.1.le) with
        h | ⟨v, h1, h2, Y, h3, h4⟩
      · refine ⟨none, fun v h => by simp at h, ⟨?_, ?_⟩, (θ.2 i).1, by simpa using hRρ _ _ (w2 i).1, by simp [vertexNodeTransform]⟩
        · simpa [vertexNodeTransform] using hinv.trans h
        · simpa [vertexNodeTransform] using (hle i).trans (by linarith)
      · exact ⟨some v, fun w h => by cases h; exact h1, ⟨hinv.trans h2.1, h2.2.trans (hRR _)⟩, Y,
          closedBall_subset_closedBall (hRR _) h3, h4⟩
    choose as h1 h2 using this
    refine ⟨as, h1, fun a => ?_, h2⟩
    have := w1 a
    split_ifs at this
    · exact hRρ a _ this
    · exact (norm_le_two_of_unitBallBump_ne_zero this).trans hR2
  · obtain ⟨D', hD'⟩ := exists_rescalingVolumeFactor_mul_weightDensity_le hA C ho hR ht
    refine ⟨D * D', ?_⟩
    filter_upwards [hD', hF, hj as ho] with n h1 h2 h3 θ hθ
    rw [norm_smul, Real.norm_of_nonneg h3.1.le]
    refine (mul_le_mul_of_nonneg_left (h2 _ (hΦP as n θ hθ)) h3.1.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 θ hθ) hD0
  · by_cases hU : ∀ i, as i = none → (θ₀.2 i).1 ∈ 𝒜.chartTarget (α.shape.chartIndex i)
    · have hc := convergesInParameters_transformParameters hA ho hl (hKP h0.1) h0.2 hU
      have hw := hW as _ θ₀ hc
      by_cases hz : T.weightDensity 𝒟.metric C α.shape as θ₀ ε₀ = 0
      · rw [momentIntegrand_eq_zero_of_weightDensity_eq_zero T _ C hz]
        rw [hz] at hw
        have := hw.abs.const_mul D
        rw [abs_zero, mul_zero] at this
        refine squeeze_zero_norm' ?_ this
        filter_upwards [hF] with n h2
        rw [norm_smul, abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h2 _ (hΦP as n _ (hθ n))) (abs_nonneg _)
      · have hg := goodParameter_of_mem_avoidingParameters as h0.2
        refine tendsto_smul_momentIntegrand T 𝒟.metric C (T' := fun n => BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) (as' := fun _ _ => none) hw
          (fun c hc' => ?_) (hCl as _ θ₀ hc hg hz)
        by_cases hk : ∀ i φ ℓ, c ≠ .gluingPairing i φ ℓ
        · exact hCo as _ θ₀ hc hg hz c hc' hk
        · push Not at hk
          obtain ⟨i, φ, ℓ, rfl⟩ := hk
          exact hL as _ θ₀ hc hg hz i φ ℓ hc'
    · push Not at hU
      obtain ⟨i, hi, hU⟩ := hU
      have hs : (θ₀.2 i).1 ∉ tsupport (C.innerCutoff (α.shape.chartIndex i)) := fun h => hU ((C.hasCompactSupport_outerCutoff _).2 (tsupport_innerCutoff_subset C _ h))
      have hz : T.weightDensity 𝒟.metric C α.shape as θ₀ ε₀ = 0 := by
        by_contra h'
        have := ((factors_ne_zero_of_weightDensity_ne_zero T _ C h').2 i).1
        rw [hi] at this
        exact hs (subset_tsupport _ this)
      rw [momentIntegrand_eq_zero_of_weightDensity_eq_zero T _ C hz]
      refine tendsto_const_nhds.congr' ?_
      have hy : Tendsto (fun n => ((θ n).2 i).1) l (𝓝 (θ₀.2 i).1) :=
        (tendsto_pi_nhds.1 hl.snd_nhds i).fst_nhds
      filter_upwards [hy ((isClosed_tsupport _).isOpen_compl.mem_nhds hs)] with n hn
      rw [momentIntegrand_eq_zero_of_weightDensity_eq_zero, smul_zero]
      by_contra h'
      have : C.innerCutoff (α.shape.chartIndex i) _ ≠ 0 := ((factors_ne_zero_of_weightDensity_ne_zero _ _ C h').2 i).1
      refine hn (subset_tsupport _ ?_)
      simpa [transformParameters, hi, vertexNodeTransform, NodeTransform.map] using this

instance instFactTendstoMoments
    [Fact TendstoIntegralOfContinuousConvergence] [Fact ContinuousWeightDensityOnTree] [Fact SampleFunctionalsBounded] [Fact TendstoWeightDensity] [Fact TendstoCoordinates] [Fact TendstoLinkCoordinates]
    [Fact TendstoSampleFunctionals] [Fact SpreadEnergyTight] [Fact VertexRegionsEventuallyDisjoint] [Fact ExistsInvariantMeasuresAndCutoffs] [Fact LeftRightMulIsDoubleCover] : Fact TendstoMoments := ⟨tendstoMoments⟩

end MonopoleEquations
