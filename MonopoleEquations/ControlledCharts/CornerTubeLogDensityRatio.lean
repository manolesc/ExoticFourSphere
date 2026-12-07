import MonopoleEquations.ControlledCharts.CornerChartPullbackPotential
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem cornerLogPotential_horizontal_eq_vertical (j : Fin 3) (hj : j ≠ 2) (z : ComplexTwoSpace) :
    cornerLogPotential false j z = cornerLogPotential true (neighborCornerIndex j) (neighborCornerCoordMap false j z) ∧ cornerLogPotentialConst false j = cornerLogPotentialConst true (neighborCornerIndex j) := by
  fin_cases j
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl hj

theorem isVertical_neighborFace_of_not_isVertical (D : TubeFace) (j : Fin 3) (hj : j ≠ 2) (hD : isVertical D = false) : isVertical (neighborFace D j) = true := by
  cases D <;> fin_cases j <;> simp_all [neighborFace, isVertical]

theorem eventually_pullbackPotential_cornerChart_horizontal_of_ne_two [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) (hD : isVertical D = false)
    (hj : j ≠ 2) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → IsHolomorphicWithSignAt (cornerChart k D j) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k D j) z = cornerLogPotential (isVertical D) j z + cornerLogPotentialConst (isVertical D) j - 2 * logNorm z.1 - 2 * logNorm z.2 := by
  have hE := isVertical_neighborFace_of_not_isVertical D j hj hD
  have hc := eventually_eventually_nhds_of_coords_ne_zero (P := fun y => cornerChart k D j y = cornerChart k (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j y))
    (by filter_upwards [eventually_cornerChart_eq_neighborFace k hk D j] with z hz h1 h2 using (hz h1 h2).1)
  have hA := eventually_comp_neighborCornerCoordMap (isVertical D) j (eventually_pullbackPotential_cornerChart_of_vertical_or_node k hk (neighborFace D j) (neighborCornerIndex j) (Or.inl hE))
  filter_upwards [hc, hA] with z hcz hAz h1 h2
  obtain ⟨hholE, hpbE⟩ := hAz h1 h2
  have heq : cornerChart k D j =ᶠ[𝓝 z] cornerChart k (neighborFace D j) (neighborCornerIndex j) ∘ neighborCornerCoordMap (isVertical D) j := hcz h1 h2
  obtain ⟨hs, hls⟩ := neighborCornerCoordMap_isHolomorphic_and_logAbsDetFDeriv_eq_zero (isVertical D) j z
  have hcomp : IsHolomorphicWithSignAt (cornerChart k (neighborFace D j) (neighborCornerIndex j) ∘ neighborCornerCoordMap (isVertical D) j) 1 z := by
    have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp _ _ 1 1 z hs hholE; rw [mul_one] at this; exact this
  refine ⟨isHolomorphicWithSignAt_one_congr hcomp heq, ?_⟩
  have hlj := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (cornerChart k (neighborFace D j) (neighborCornerIndex j)) (neighborCornerCoordMap (isVertical D) j) z (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hs).1
    (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hholE).1).1
  have hpt : cornerChart k D j z = cornerChart k (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z) := heq.eq_of_nhds
  simp only [volumeFormPullback] at hpbE ⊢
  rw [logAbsDetFDeriv_congr_of_eventuallyEq heq, hlj, hls, hpt, add_zero, hpbE, hE, hD]
  obtain ⟨e1, e2⟩ := cornerLogPotential_horizontal_eq_vertical j hj z
  rw [e1, e2]
  have := logNorm_add_logNorm_neighborCornerCoordMap false j z
  linarith

theorem eventually_pullbackPotential_cornerChart [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → IsHolomorphicWithSignAt (cornerChart k D j) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k D j) z = cornerLogPotential (isVertical D) j z + cornerLogPotentialConst (isVertical D) j - 2 * logNorm z.1 - 2 * logNorm z.2 := by
  by_cases h : isVertical D = true ∨ j = 2
  · exact eventually_pullbackPotential_cornerChart_of_vertical_or_node k hk D j h
  · push_neg at h
    exact eventually_pullbackPotential_cornerChart_horizontal_of_ne_two k hk D j (by simpa using h.1) h.2

theorem tubeLogDensityRatio_cornerCoordinates_of_pullbackPotential [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (B : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (Rz κ : ℝ)
    (h1 : IsSmoothLocalDiffeomorphAt (tubeChart k B) (cornerCoordinates B j z)) (h2 : IsSmoothLocalDiffeomorphAt (cornerCoordinates B j) z)
    (hpb : volumeFormPullback logVolumeDensity (cornerChart k B j) z = Rz + κ - 2 * logNorm z.1 - 2 * logNorm z.2)
    (hbz : 2 * logNorm (deriv (endCoordinate B j) (cornerCoordinates B j z).2 / endCoordinate B j (cornerCoordinates B j z).2) =
      κ - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates B j) z + 2 * logNorm (cornerCoordinates B j z).1) :
    tubeLogDensityRatio k B (cornerCoordinates B j z) = Rz - pantsEndLogDensity B j (cornerCoordinates B j z).2 := by
  have hlj := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (tubeChart k B) (cornerCoordinates B j) z h2 h1).1
  simp only [volumeFormPullback, cornerChart, Function.comp_apply] at hpb hlj
  simp only [tubeLogDensityRatio, pantsEndLogDensity]
  rw [hlj] at hpb
  linarith

theorem isHolomorphicWithSignAt_identityCornerChange_and_complexDerivDet (z : ComplexTwoSpace) : IsHolomorphicWithSignAt identityCornerChange 1 z ∧ complexDerivDet identityCornerChange z = 1 := by
  have han : AnalyticAt ℂ identityCornerChange z := analyticAt_fst.prod analyticAt_snd
  have hJ : complexDerivDet identityCornerChange z = 1 := by
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (d := 1) (by simpa [identityCornerChange] using hasDerivAt_id' z.1)
      (by simpa [identityCornerChange] using hasDerivAt_const z.2 z.1) (by simpa [identityCornerChange] using hasDerivAt_id' z.2)]
    ring
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; norm_num), hJ⟩

theorem isHolomorphicWithSignAt_productInvCornerChange_and_complexDerivDet (z : ComplexTwoSpace) (h2 : z.2 ≠ 0) : IsHolomorphicWithSignAt productInvCornerChange 1 z ∧ complexDerivDet productInvCornerChange z = -1 / z.2 := by
  have han : AnalyticAt ℂ productInvCornerChange z := (analyticAt_fst.mul analyticAt_snd).prod (analyticAt_snd.inv h2)
  have hJ : complexDerivDet productInvCornerChange z = -1 / z.2 := by
    have ha : HasDerivAt (fun t => (productInvCornerChange (t, z.2)).1) z.2 z.1 := by
      simpa [productInvCornerChange] using (hasDerivAt_id' z.1).mul_const z.2
    have hc : HasDerivAt (fun t => (productInvCornerChange (t, z.2)).2) 0 z.1 := by
      simpa [productInvCornerChange] using hasDerivAt_const z.1 z.2⁻¹
    have hd : HasDerivAt (fun t => (productInvCornerChange (z.1, t)).2) (-(z.2 ^ 2)⁻¹) z.2 := by
      simpa [productInvCornerChange] using hasDerivAt_inv h2
    rw [complexDerivDet_eq_mul_of_lowerLeft_zero han.differentiableAt ha hc hd]
    field_simp
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; exact div_ne_zero (by norm_num) h2), hJ⟩

theorem endCoordinate_zero_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : endCoordinate D 0 = fun w => w := by funext w; simp [endCoordinate, h]
theorem endCoordinate_one_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : endCoordinate D 1 = fun w => w⁻¹ := by funext w; simp [endCoordinate, h]

theorem pantsEndLogDensity_baseFace (D : TubeFace) (j : Fin 3) : pantsEndLogDensity D j = pantsEndLogDensity (baseFace D) j := by cases D <;> rfl
theorem isVertical_baseFace (D : TubeFace) : isVertical (baseFace D) = isVertical D := by cases D <;> rfl

theorem eventually_tubeLogDensityRatio_cornerCoordinates_baseFace [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (B : TubeFace) (hB : B = .vertical ∨ B = .horizontal)
    (j : Fin 3) : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      tubeLogDensityRatio k B (cornerCoordinates B j z) = cornerLogPotential (isVertical B) j z - pantsEndLogDensity B j (cornerCoordinates B j z).2 := by
  rcases hB with rfl | rfl
  · filter_upwards [eventually_cornerChart_pullback_vertical k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four j] with z hz h1 h2
    obtain ⟨t1, t2, t3, hw⟩ := hz h1 h2
    exact tubeLogDensityRatio_cornerCoordinates_eq k _ j z _ _ t1 t2 t3 hw
  · have hd := eventually_cornerCoordinates_mem_tubeDomain_horizontal k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four j
    fin_cases j
    · filter_upwards [eventually_pullbackPotential_cornerChart k hk .horizontal 0, hd] with z hz hdz h1 h2
      have hloc := (hk.tubeAtlas.tubesAreOpenCharts .horizontal).2.2.2 _ (hdz h1 h2)
      have hc := isHolomorphicWithSignAt_identityCornerChange_and_complexDerivDet z
      refine tubeLogDensityRatio_cornerCoordinates_of_pullbackPotential k .horizontal 0 z _ (cornerLogPotentialConst false 0) hloc ?_ (hz h1 h2).2 ?_
      · rw [cornerCoordinates_zero_eq_identityCornerChange_of_not_isVertical _ rfl]; exact (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hc.1).1
      · rw [endCoordinate_zero_of_not_isVertical _ rfl, cornerCoordinates_zero_eq_identityCornerChange_of_not_isVertical _ rfl, (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hc.1).2, hc.2]
        have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv (fun w : ℂ => w) (identityCornerChange z).2 / (identityCornerChange z).2) (x1 := (identityCornerChange z).1) (c := 1)
          (Jc := 1) ?_ one_ne_zero h1 h1 h2 one_ne_zero
        · rw [this]; simp [logNorm, cornerLogPotentialConst]
        · simp [identityCornerChange]; field_simp
    · filter_upwards [eventually_pullbackPotential_cornerChart k hk .horizontal 1, hd] with z hz hdz h1 h2
      have hloc := (hk.tubeAtlas.tubesAreOpenCharts .horizontal).2.2.2 _ (hdz h1 h2)
      have hc := isHolomorphicWithSignAt_productInvCornerChange_and_complexDerivDet z h2
      refine tubeLogDensityRatio_cornerCoordinates_of_pullbackPotential k .horizontal 1 z _ (cornerLogPotentialConst false 1) hloc ?_ (hz h1 h2).2 ?_
      · rw [cornerCoordinates_one_eq_productInvCornerChange_of_not_isVertical _ rfl]; exact (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hc.1).1
      · rw [endCoordinate_one_of_not_isVertical _ rfl, cornerCoordinates_one_eq_productInvCornerChange_of_not_isVertical _ rfl, (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hc.1).2, hc.2]
        have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv (fun w : ℂ => w⁻¹) (productInvCornerChange z).2 / (productInvCornerChange z).2⁻¹) (x1 := (productInvCornerChange z).1) (c := 1)
          (Jc := -1 / z.2) ?_ one_ne_zero (mul_ne_zero h1 h2) h1 h2 (div_ne_zero (by norm_num) h2)
        · rw [this]; simp [logNorm, cornerLogPotentialConst]
        · rw [deriv_inv]; simp only [productInvCornerChange]; field_simp
    · filter_upwards [eventually_cornerChart_pullback_horizontal_node k hk.cutoffRadius_pos] with z hz h1 h2
      obtain ⟨t1, t2, t3, hw⟩ := hz h1 h2
      exact tubeLogDensityRatio_cornerCoordinates_eq k _ 2 z _ _ t1 t2 t3 hw

theorem eventually_tubeLogDensityRatio_cornerCoordinates [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      tubeLogDensityRatio k D (cornerCoordinates D j z) = cornerLogPotential (isVertical D) j z - pantsEndLogDensity D j (cornerCoordinates D j z).2 := by
  have hB : baseFace D = .vertical ∨ baseFace D = .horizontal := by cases D <;> simp [baseFace, isVertical]
  filter_upwards [eventually_tubeLogDensityRatio_cornerCoordinates_baseFace k hk (baseFace D) hB j, eventually_cornerCoordinates_mem_tubeDomain k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four D j] with z hz hdz h1 h2
  rw [((Fact.out : FaceSymmetryProperties).tubeLogDensityRatio_eq_baseFace k hk.tubeAtlas D _ (hdz h1 h2)).1, cornerCoordinates_baseFace D j, hz h1 h2, isVertical_baseFace, ← pantsEndLogDensity_baseFace]

end MonopoleEquations.CornerCoordinateChanges
