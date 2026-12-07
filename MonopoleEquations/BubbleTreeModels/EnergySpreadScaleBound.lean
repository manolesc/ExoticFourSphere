import MonopoleEquations.BubbleTreeModels.BoundedContinuousTestFunctions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type}

theorem continuous_rescaledCoord (Λ : ChartPotentialData r s V k) (y : RealFourSpace) (l : ℝ) : Continuous (Λ.rescaledCoord y l) := by
  unfold ChartPotentialData.rescaledCoord; fun_prop

theorem energySpread_eq_weightedVariance (Λ : ChartPotentialData r s V k) {μ : Measure RealFourSpace} (hν : ∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = ∫ u, φ u ∂μ) (y : RealFourSpace) (l : ℝ) :
    Λ.energySpread y l = (∫ u, unitBallBump (Λ.rescaledCoord y l u) ∂μ) * (∫ u, unitBallBump (Λ.rescaledCoord y l u) * ‖Λ.rescaledCoord y l u‖ ^ 2 ∂μ) -
      ∑ m, (∫ u, unitBallBump (Λ.rescaledCoord y l u) * Λ.rescaledCoord y l u m ∂μ) ^ 2 := by
  have hz := continuous_rescaledCoord Λ y l
  unfold ChartPotentialData.energySpread ChartPotentialData.localMass
  rw [hν _ (isBoundedContinuous_unitBallBump.comp_continuous hz), hν _ ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => ‖w‖ ^ 2) (by fun_prop)).comp_continuous hz)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hν _ ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => w m) (by fun_prop)).comp_continuous hz)]

theorem exists_pos_le_scale_of_le_energySpread (Λ : ChartPotentialData r s V k) (h : IsBoundedDensityPlusAtoms Λ.energyFunctional) (D : ℝ) (hD : 0 ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l0 > 0, ∀ y l, 0 < l → (Λ.frame y).IsInvertible → ‖Λ.frame y‖ ≤ D → δ ≤ Λ.energySpread y l → l0 ≤ l := by
  obtain ⟨μ, _, F, C, hF, hν, hC⟩ := h
  have e1 : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 4 * D * l < dist a b := by
    refine hF.eventually_all.2 fun a _ => hF.eventually_all.2 fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · have : ∀ᶠ l in 𝓝 (0 : ℝ), 4 * D * l < dist a b :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hab)
      exact this.mono fun l hl _ => hl
  have e2 : ∀ᶠ l in 𝓝 (0 : ℝ), μ.real univ * (μ.real univ * 0 ^ 2 + 16 * (C * ((2 * D * l) ^ 4 *
      (volume : Measure RealFourSpace).real (closedBall 0 1)))) < δ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hδ)
  obtain ⟨l0, h0, hl0⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨l0, h0, fun y l hl hi hy hs => ?_⟩
  by_contra hlt
  obtain ⟨h1, h2⟩ := hl0 (y := l) (by rw [Real.dist_eq, sub_zero, abs_of_pos hl]; linarith)
  have hb : ∀ u, ‖Λ.rescaledCoord y l u‖ < 2 → dist u y ≤ 2 * D * l := fun u hu => by
    have : u - y = l • Λ.frame y (Λ.rescaledCoord y l u) := by
      rw [ChartPotentialData.rescaledCoord, map_smul, hi.self_apply_inverse, smul_inv_smul₀ hl.ne']
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hl.le]
    have := (Λ.frame y).le_of_opNorm_le hy (Λ.rescaledCoord y l u)
    have h3 : D * ‖Λ.rescaledCoord y l u‖ ≤ D * 2 := mul_le_mul_of_nonneg_left hu.le hD
    nlinarith
  have hE : MeasurableSet (closedBall y (2 * D * l) \ F) := measurableSet_closedBall.diff hF.measurableSet
  have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := F) hE le_rfl (fun u hu u' hu' a b => by
    by_cases huu : u = u'
    · simp [huu]
    · have := h1 u hu u' hu' huu
      have := dist_triangle_right u u' y
      linarith [hb u a, hb u' b]) (fun u hu => by
    by_cases hf : u ∈ F
    · exact .inl hf
    · exact .inr ⟨hb u hu, hf⟩)
  rw [← energySpread_eq_weightedVariance Λ hν] at this
  have h3 : μ.real (closedBall y (2 * D * l) \ F) ≤ C * ((2 * D * l) ^ 4 *
      (volume : Measure RealFourSpace).real (closedBall 0 1)) := by
    have h4 := Measure.addHaar_real_closedBall' (volume : Measure RealFourSpace) y (r := 2 * D * l) (by positivity)
    rw [finrank_euclideanSpace_fin] at h4
    rw [← h4]
    have h5 : μ (closedBall y (2 * D * l) \ F) ≤ C * volume (closedBall y (2 * D * l)) :=
      (hC _ hE disjoint_sdiff_left).trans (by gcongr; exact sdiff_subset)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne) h5
    simpa [measureReal_def] using this
  have h6 : μ.real univ * (μ.real univ * 0 ^ 2 + 16 * μ.real (closedBall y (2 * D * l) \ F)) ≤
      μ.real univ * (μ.real univ * 0 ^ 2 + 16 * (C * ((2 * D * l) ^ 4 *
      (volume : Measure RealFourSpace).real (closedBall 0 1)))) := by gcongr
  linarith

theorem exists_bound_of_le_energySpread (Λ : ChartPotentialData r s V k) (h : IsBoundedDensityPlusAtoms Λ.energyFunctional) (hi : ∀ y v, ‖(Λ.frame y).inverse v‖ = ‖v‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ y l, 0 < l → δ ≤ Λ.energySpread y l → ‖y‖ ≤ R ∧ l ≤ R := by
  obtain ⟨μ, _, F, C, hF, hν, hC⟩ := h
  have t1 : Tendsto (fun ρ : ℝ => μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_compl_closedBall_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := μ)) (0 : RealFourSpace)
    simp only [mem_singleton_iff, iSup_iSup_eq_left] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have t2 : Tendsto (fun ρ : ℝ => μ.real univ * (μ.real univ * 0 ^ 2 + 16 * μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ))
      atTop (𝓝 (μ.real univ * (μ.real univ * 0 ^ 2 + 16 * 0))) :=
    ((t1.const_mul _).const_add _).const_mul _
  obtain ⟨ρ, hρ, hρ0⟩ := ((t2.eventually (gt_mem_nhds (by simpa using hδ))).and (eventually_ge_atTop 0)).exists
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), μ.real univ * (μ.real univ * (2 * ρ * d) ^ 2 +
      16 * μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ) < δ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hρ)
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually e2)
  have hE : MeasurableSet (closedBall (0 : RealFourSpace) ρ)ᶜ := measurableSet_closedBall.compl
  have hl : ∀ y l, 0 < l → δ ≤ Λ.energySpread y l → l ≤ L := fun y l hl hs => by
    by_contra hlt
    have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := closedBall 0 ρ) hE (d := 2 * ρ * l⁻¹) (by positivity)
      (fun u hu u' hu' _ _ => by
        rw [ChartPotentialData.rescaledCoord, ChartPotentialData.rescaledCoord, ← smul_sub, ← map_sub, norm_smul, hi, sub_sub_sub_cancel_right,
          Real.norm_of_nonneg (by positivity), mul_comm]
        have := norm_sub_le u u'
        rw [mem_closedBall_zero_iff] at hu hu'
        gcongr; linarith) (fun u _ => em _)
    rw [← energySpread_eq_weightedVariance Λ hν] at this
    linarith [hL l (not_le.1 hlt).le]
  refine ⟨max L (ρ + 2 * L), fun y l h0 hs => ⟨le_max_of_le_right ?_, le_max_of_le_left (hl y l h0 hs)⟩⟩
  by_contra hlt
  have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := ∅) hE le_rfl (fun _ h => h.elim) (fun u hu => .inr fun hu' => by
    rw [ChartPotentialData.rescaledCoord, norm_smul, hi, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ h0] at hu
    rw [mem_closedBall_zero_iff] at hu'
    have := norm_sub_norm_le y u
    rw [norm_sub_rev] at this
    linarith [hl y l h0 hs])
  rw [← energySpread_eq_weightedVariance Λ hν] at this
  linarith

theorem continuous_leftRightMulCLM_one : Continuous fun p : ℍ => leftRightMulCLM p 1 := by
  rw [continuous_clm_apply]
  intro v
  have : (fun p : ℍ => leftRightMulCLM p 1 v) = fun p => WithLp.toLp 2 fun m => ∑ n, quaternionCoords (p * quaternionBasis n * star 1) m * v n := by
    funext p; ext m; simp [leftRightMulCLM, leftRightMulMatrix]
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => continuous_finsetSum _ fun n _ => ?_)
  refine Continuous.mul ?_ continuous_const
  have hq : Continuous fun p : ℍ => quaternionCoords p m := by
    fin_cases m
    exacts [Quaternion.continuous_re, Quaternion.continuous_imI, Quaternion.continuous_imJ,
      Quaternion.continuous_imK]
  exact hq.comp (f := fun p : ℍ => p * quaternionBasis n * star 1) ((continuous_id.mul continuous_const).mul continuous_const)

theorem isInvertible_of_injective {f : RealFourSpace →L[ℝ] RealFourSpace} (h : Function.Injective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap h).toContinuousLinearEquiv, by ext; rfl⟩
theorem isInvertible_of_norm_map_eq {f : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖f v‖ = ‖v‖) : f.IsInvertible :=
  isInvertible_of_injective ((injective_iff_map_eq_zero f).2 fun v hv => by simpa [hv] using (h v).symm)
theorem norm_eq_one_of_star_mul_self_eq_one {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  have : ‖star q * q‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_star] at this
  nlinarith [norm_nonneg q]
theorem gaugeGroup_one_zero_norm_eq_one (h : GaugeGroup 1 0) : ‖h.1.1 0‖ = 1 :=
  norm_eq_one_of_star_mul_self_eq_one (congrFun (congrArg Prod.fst h.2.1) 0)

theorem continuousAt_comp_smul_of_mem_tsupport {T E F : Type*} [TopologicalSpace T] [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : E → ℝ} (hc : Continuous c) {u : T → E} {t : T} (hu : ContinuousAt u t) {G : T → F}
    (hG : u t ∈ tsupport c → ContinuousAt G t) : ContinuousAt (fun t => c (u t) • G t) t := by
  by_cases h : u t ∈ tsupport c
  · exact (hc.continuousAt.comp hu).smul (hG h)
  · have := hu.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.1 h)
    exact (continuousAt_const (y := (0 : F))).congr (this.mono fun t ht => by simp [show c (u t) = 0 from ht])

theorem continuous_integral_mul_of_hasCompactSupport {T W : Type*} [TopologicalSpace T] [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {μ : Measure W} [IsFiniteMeasureOnCompacts μ] {φ : W → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {G : T → W → ℝ}
    (hG : ∀ p : T × W, p.2 ∈ tsupport φ → ContinuousAt (fun p : T × W => G p.1 p.2) p) :
    Continuous fun t => ∫ w, φ w * G t w ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support hc (continuous_iff_continuousAt.2 fun p =>
    continuousAt_comp_smul_of_mem_tsupport hφ continuousAt_snd (hG p)).continuousOn ?_
  intro p x _ hx
  simp [image_eq_zero_of_notMem_tsupport hx]

end BubbleTreeContinuity
end MonopoleEquations
