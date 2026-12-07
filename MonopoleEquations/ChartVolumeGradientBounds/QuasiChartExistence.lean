import MonopoleEquations.ChartVolumeGradientBounds.QuasiChartCutoffEventualValues
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.QuasiChartCutoffs
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem apply_eq_of_const_on_Icc {f : ℝ → ℝ} {t₀ c : ℝ} (ht : 0 < t₀) (h : ∀ t ∈ Icc (t₀ / 2) (2 * t₀), f t = c) :
    ∀ t ∈ Icc (t₀ / 2) (2 * t₀), f t = f t₀ := by
  intro t ht'; rw [h t ht', h t₀ ⟨by linarith, by linarith⟩]

theorem exists_hasQuasiChart_of_timeFunction_le (a : DeformationData) {C₁ C₂ : ℝ} (hok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hT : DepthMapProperties a) (hLc : TimeFunctionLocalization a C₂)
    (hN : LargeScaleInequalities a.depth) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion, a.timeFunction s x ≤ a.capRadius ∨ s = 0 →
    ∃ kv, a.constantData.HasQuasiChart (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv ∧ ((∃ᶠ y in 𝓝 x, a.cutoff s y ≠ 0) →
      kv ∧ ∀ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.interpolationWeight (DeformationData.widthParameter s) y = 1) := by
  intro s _ x hx hτ
  obtain ⟨hL1, hn2, hn3, hn4, hn5⟩ := hN
  obtain ⟨-, -, -, -, -, -, hsgsm, -, hsst0, hSs⟩ := hS
  obtain ⟨-, -, hsgt, -, hpp46, -⟩ := hSs s
  have hxU : x ∈ a.domainAwayFromTube := (hok.domain_estimate a.collar hok.isAdaptedExtendedCollar).2.1 hx
  obtain ⟨-, hsmooth, -, hahl, -, -⟩ := (hT s).1 x hxU
  obtain ⟨hah2, hXX⟩ := (hT s).2 x hx
  have hΘ : ContinuousAt (a.pathGeometricChart s) x := hsmooth.self_of_nhds.continuousAt
  have hzx : secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x := secondComplexCoord_geometricChart _ _ _ _ _ _ x
  have hZB' : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplementBoundedLog := hx.1
  have hZB'0 : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 ∈ a.constantData.gluing.cuspComplementBoundedLog := by show secondComplexCoordinate (a.pathGeometricChart s x) ∈ _; rw [hzx]; exact hZB'
  have hZB0 : secondComplexCoordinate (a.pathGeometricChart s x) ∈ a.constantData.gluing.cuspComplement := hZB'0.1
  have hL0 : 0 < a.depth := by linarith
  have hM := widthAt_pos a hok hL1 (DeformationData.widthParameter s) (a.pathGeometricChart s x)
  have ht0 : 0 < BubblingData.height (a.pathGeometricChart s x) := lt_of_lt_of_le (mul_pos two_pos (Real.rpow_pos_of_pos hL0 _)) hah2
  have hsm : ContDiff ℝ ∞ (a.schedule s) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((s, t) : ℝ × ℝ)) := contDiff_const.prodMk contDiff_id
    have e : a.schedule s = (fun z : ℝ × ℝ => a.schedule z.1 z.2) ∘ (fun t : ℝ => ((s, t) : ℝ × ℝ)) := by
      funext t; rfl
    rw [e]; exact hsgsm.comp h1
  obtain ⟨hq1, hq2⟩ := hok.geometricChartProperties.exists_quasiChart (DeformationData.widthParameter s) (a.schedule s) hsm (fun t => (hsgt t).1) (a.pathGeometricChart s x) hZB'0 hah2
    (by linarith)
  have hze : (∃ᶠ y in 𝓝 x, a.cutoff s y ≠ 0) → ∀ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.interpolationWeight (DeformationData.widthParameter s) y = 1 :=
    interpolationWeight_eventually_eq_one_of_frequently_ne a hok hL1 s x hΘ hZB0 (fun h => (hpp46 h).1)
  by_cases hC : a.depthThreshold ≤ a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s x) ∨
      ∀ t ∈ Icc (BubblingData.height (a.pathGeometricChart s x) / 2) (2 * BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.schedule s (BubblingData.height (a.pathGeometricChart s x))
  · exact ⟨True, hq1 hC, fun h => ⟨trivial, hze h⟩⟩
  have hB2 : a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s x) < a.depthThreshold := lt_of_not_ge (fun h => hC (Or.inl h))
  have hnc : ∀ c, ¬ ∀ t ∈ Icc (BubblingData.height (a.pathGeometricChart s x) / 2) (2 * BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = c :=
    fun c h => hC (Or.inr (apply_eq_of_const_on_Icc ht0 h))
  set t₀ := BubblingData.height (a.pathGeometricChart s x) with ht₀
  have hA_ : a.depth ^ (1 / 5 : ℝ) < 2 * t₀ := by
    by_contra h; push_neg at h
    exact hnc 0 fun t ht => (hsgt t).2.1 (by linarith [ht.2]) (by linarith [ht.1])
  have hB_ : 2 * a.depth ^ (1 / 5 : ℝ) ≤ t₀ / 2 := by
    by_contra hlt; push_neg at hlt
    have heq : t₀ = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := hahl (Or.inr (by linarith))
    have hbe : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := by
      show a.constantData.baseData.depth (secondComplexCoordinate (a.pathGeometricChart s x)) = _; rw [hzx]
    have hloc := (hLc x hxU).2.1 (by linarith) (by linarith) (by rw [← hbe]; exact hB2.le)
    have hτv : a.timeFunction s x = a.capRadius + 2 := by simp only [DeformationData.timeFunction, hloc.1, hloc.2]; ring
    have hs0 : s = 0 := hτ.resolve_left (by linarith)
    apply hnc 0
    intro t ht
    have htp : 0 < t := by linarith [ht.1]
    have htL : t ≤ a.depth ^ 3 := by linarith [ht.2]
    rw [hs0]
    unfold DeformationData.schedule; rw [hsst0, zero_mul, zero_add]
    have hk : a.upperScaleCutoff t = 0 := by
      unfold DeformationData.upperScaleCutoff; apply smoothStep_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (Real.log_nonneg hL1.le)
      have := Real.log_nonpos (div_pos htp (by positivity)).le ((div_le_one (by positivity)).mpr htL)
      linarith
    rw [hk, mul_zero]
  have hsixth : s < 1 / 6 := by
    by_contra h; push_neg at h
    exact hnc (a.foldValue s) fun t ht => (hsgt t).2.2.1 (Or.inr ⟨h, by linarith [ht.1]⟩)
  have hseam1 : a.depth ^ 3 / 2 < t₀ := by
    by_contra h; push_neg at h
    exact hnc (a.deformationSchedule s) fun t ht => (hsgt t).2.2.2.2.1 (by linarith [ht.1]) (by linarith [ht.2])
  have hseam2 : t₀ < 2 * a.depth ^ (7 / 2 : ℝ) := by
    by_contra h; push_neg at h
    exact hnc (a.foldValue s) fun t ht => (hsgt t).2.2.1 (Or.inl (by linarith [ht.1]))
  have hz0 : ∀ᶠ y in 𝓝 x, a.cutoff s y = 0 := by
    apply cutoff_eventually_eq_zero_of_geometricCutoff a s x hΘ
    filter_upwards [seamCutoff_eventually_eq_one a hok hL1 hZB0 hseam1 hseam2 hB2] with z hz
    simp only [DeformationData.geometricCutoff, if_pos hsixth.le, hz, sub_self, zero_mul]
  refine ⟨False, hq2 (fun t _ => (hsgt t).2.2.2.2.2 hsixth.le) ?_, fun h => absurd (hz0.mono fun y hy h' => h' hy) h⟩
  intro t ht j hj1 hj2
  have hlt : 2 * a.depth ^ (1 / 5 : ℝ) / t₀ < t := by
    have : 2 * a.depth ^ (1 / 5 : ℝ) / t₀ < 1 / 2 := by rw [div_lt_iff₀ ht0]; linarith
    linarith [ht.1]
  have hev : (fun t => a.schedule s (t₀ * t)) =ᶠ[𝓝 t]
      fun t => a.deformationSchedule s + a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff (t₀ * t) := by
    filter_upwards [lt_mem_nhds hlt] with u hu
    apply (hsgt (t₀ * u)).2.2.2.1
    have := (div_lt_iff₀ ht0).mp hu
    rw [mul_comm] at this; linarith
  rw [(hev.iteratedDeriv j).eq_of_nhds,
    iteratedDeriv_const_add (f := fun t => a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff (t₀ * t)) (by omega)]
  exact hok.abs_iteratedDeriv_le s t₀ ht0 t ht j hj1 hj2

end MonopoleEquations.QuasiChartCutoffs

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.QuasiChartCutoffs

theorem existsQuasiChartBelowCapRadius_of_localization [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact TimeFunctionLocalizationHolds] : ExistsQuasiChartBelowCapRadius := by
  have hnum : HoldsForAdmissibleData fun a _ => ∃ C₁, a.IsAdmissible C₁ ∧ LargeScaleInequalities a.depth :=
    HoldsForAdmissibleData.of_eventually_large (N := fun _ _ _ _ _ _ _ _ _ _ _ L => LargeScaleInequalities L)
      (fun _ _ _ _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => eventually_largeScaleInequalities)
  have h := HoldsForAdmissibleData.and (HoldsForAdmissibleData.and_const (HoldsForAdmissibleData.and_const (Fact.out : SchedulePropertiesHold) (Fact.out : GeometricChartPropertiesHold)) hnum) (Fact.out : TimeFunctionLocalizationHolds)
  refine HoldsForAdmissibleData.mono h ?_
  rintro a C' C₁ - hok ⟨-, C₂, -, -, -, -, ⟨⟨hS, hT⟩, -, -, hN⟩, hL⟩
  exact exists_hasQuasiChart_of_timeFunction_le a hok hS hT hL hN

instance instFactConstantChoiceAdmissible [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact TimeFunctionLocalizationHolds] : Fact ExistsQuasiChartBelowCapRadius :=
  ⟨existsQuasiChartBelowCapRadius_of_localization⟩

end MonopoleEquations.BubbleGluing
