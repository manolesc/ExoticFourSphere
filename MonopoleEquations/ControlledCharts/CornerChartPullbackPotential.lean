import MonopoleEquations.ControlledCharts.CornerCoordinatesTubeDomain
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

structure AdmissibleParameters (k : Parameters) : Prop where
  tubeAtlas : TubeAtlas k
  cutoffRadius_pos : 0 < k.cutoffRadius
  cutoffRadius_lt_one_div_four : k.cutoffRadius < 1 / 4

theorem eventually_eventually_nhds_of_coords_ne_zero {P : ComplexTwoSpace → Prop} (h : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → P z) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → ∀ᶠ y in 𝓝 z, P y := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds (0 : ComplexTwoSpace) hr] with z hz h1 h2
  have hU : IsOpen (ball (0 : ComplexTwoSpace) r ∩ ({y : ComplexTwoSpace | y.1 ≠ 0} ∩ {y : ComplexTwoSpace | y.2 ≠ 0})) :=
    isOpen_ball.inter ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  filter_upwards [hU.mem_nhds ⟨hz, h1, h2⟩] with y hy
  exact hb y hy.1 hy.2.1 hy.2.2

theorem eventually_comp_neighborCornerCoordMap {P : ComplexTwoSpace → Prop} (b : Bool) (j : Fin 3) (h : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → P z) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → P (neighborCornerCoordMap b j z) := by
  filter_upwards [(tendsto_neighborCornerCoordMap_zero b j).eventually h] with z hz h1 h2
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with e | e <;> rw [e] at hz ⊢ <;> simp only [prodSwap, negSwap] at hz ⊢
  · exact hz h2 h1
  · exact hz (neg_ne_zero.mpr h2) (neg_ne_zero.mpr h1)

theorem eventually_cornerChart_pullback_vertical [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .vertical) 1 (cornerCoordinates .vertical j z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .vertical j) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .vertical j) z = cornerLogPotential true j z + cornerLogPotentialConst true j - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .vertical j) (cornerCoordinates .vertical j z).2 / endCoordinate .vertical j (cornerCoordinates .vertical j z).2) =
        cornerLogPotentialConst true j - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .vertical j) z + 2 * logNorm (cornerCoordinates .vertical j z).1 := by
  fin_cases j
  · exact eventually_pullbackPotential_cornerChart_vertical_zero k hc hc'
  · exact eventually_pullbackPotential_cornerChart_vertical_one k hc hc'
  · exact eventually_pullbackPotential_cornerChart_vertical_two k hc

theorem eventually_cornerChart_pullback_horizontal_node [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .horizontal) 1 (cornerCoordinates .horizontal 2 z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .horizontal 2) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .horizontal 2) z = cornerLogPotential false 2 z + cornerLogPotentialConst false 2 - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .horizontal 2) (cornerCoordinates .horizontal 2 z).2 / endCoordinate .horizontal 2 (cornerCoordinates .horizontal 2 z).2) =
        cornerLogPotentialConst false 2 - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .horizontal 2) z + 2 * logNorm (cornerCoordinates .horizontal 2 z).1 :=
  eventually_horizontal_cornerChart_pullback_eq k hc

theorem isHolomorphicWithSignAt_cornerChart [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (B : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (h1 : IsHolomorphicWithSignAt (tubeChart k B) 1 (cornerCoordinates B j z))
    (h2 : IsHolomorphicWithSignAt (cornerCoordinates B j) 1 z) : IsHolomorphicWithSignAt (cornerChart k B j) 1 z := by
  have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp (tubeChart k B) (cornerCoordinates B j) 1 1 z h2 h1
  rw [mul_one] at this
  exact this

theorem cornerChart_eq_faceSymmetry_comp [Fact FaceSymmetryProperties] (k : Parameters) (D : TubeFace) (j : Fin 3) : cornerChart k D j = BubbleGluing.faceSymmetry D ∘ cornerChart k (baseFace D) j := by
  have := ((Fact.out : FaceSymmetryProperties).tubeChart_eq_faceSymmetry_comp k D).1
  funext z; simp only [cornerChart, Function.comp_apply]; rw [cornerCoordinates_baseFace D j, this]; rfl

theorem pullbackPotential_cornerChart_eq_baseFace [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace)
    (hdom : cornerCoordinates (baseFace D) j z ∈ tubeDomain k (baseFace D)) (hh : IsHolomorphicWithSignAt (cornerChart k (baseFace D) j) 1 z) :
    IsHolomorphicWithSignAt (cornerChart k D j) 1 z ∧ volumeFormPullback logVolumeDensity (cornerChart k D j) z = volumeFormPullback logVolumeDensity (cornerChart k (baseFace D) j) z := by
  have hM : cornerChart k (baseFace D) j z ∈ genericLocus := (hk.tubeAtlas.tubesAreOpenCharts (baseFace D)).2.1 hdom
  obtain ⟨-, hs, hpb, -⟩ := (Fact.out : FaceSymmetryProperties).faceSymmetry_holomorphic_invariant D _ hM
  rw [cornerChart_eq_faceSymmetry_comp]
  refine ⟨by have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp _ _ 1 1 z hh hs; rw [mul_one] at this; exact this, ?_⟩
  have h1 := (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hh).1
  have h2 := (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hs).1
  rw [((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (BubbleGluing.faceSymmetry D) (cornerChart k (baseFace D) j) z h1 h2).2 logVolumeDensity]
  simp only [volumeFormPullback] at hpb ⊢; rw [hpb]

theorem eventually_pullbackPotential_cornerChart_of_vertical_or_node [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3)
    (h : isVertical D = true ∨ j = 2) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → IsHolomorphicWithSignAt (cornerChart k D j) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k D j) z = cornerLogPotential (isVertical D) j z + cornerLogPotentialConst (isVertical D) j - 2 * logNorm z.1 - 2 * logNorm z.2 := by
  have hd := eventually_cornerCoordinates_mem_tubeDomain k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four (baseFace D) j
  cases hv : isVertical D
  · have hj : j = 2 := by simpa [hv] using h
    subst hj
    have hb := baseFace_eq_horizontal_of_not_isVertical D hv
    filter_upwards [eventually_cornerChart_pullback_horizontal_node k hk.cutoffRadius_pos, hd] with z hz hdz h1 h2
    obtain ⟨t1, t2, t3, -⟩ := hz h1 h2
    replace hdz := hdz h1 h2
    rw [hb] at hdz
    have hh := isHolomorphicWithSignAt_cornerChart k _ _ z t1 t2
    have := pullbackPotential_cornerChart_eq_baseFace k hk D 2 z (by rw [hb]; exact hdz) (by rw [hb]; exact hh)
    rw [hb] at this
    exact ⟨this.1, by rw [this.2, t3]⟩
  · have hb := baseFace_eq_vertical_of_isVertical D hv
    filter_upwards [eventually_cornerChart_pullback_vertical k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four j, hd] with z hz hdz h1 h2
    obtain ⟨t1, t2, t3, -⟩ := hz h1 h2
    replace hdz := hdz h1 h2
    rw [hb] at hdz
    have hh := isHolomorphicWithSignAt_cornerChart k _ _ z t1 t2
    have := pullbackPotential_cornerChart_eq_baseFace k hk D j z (by rw [hb]; exact hdz) (by rw [hb]; exact hh)
    rw [hb] at this
    exact ⟨this.1, by rw [this.2, t3]⟩

theorem eventually_norm_cornerCoordinates_snd_sub_one_lt (k : Parameters) (hc : 0 < k.cutoffRadius) (D : TubeFace) : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), ‖(cornerCoordinates D 2 z).2 - 1‖ < k.cutoffRadius := by
  cases hv : isVertical D
  · rw [cornerCoordinates_two_of_not_isVertical D hv]
    have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (fractionalLinearCoordChange z).2) 0 := by
      simp only [fractionalLinearCoordChange]; fun_prop (disch := norm_num)
    exact eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [fractionalLinearCoordChange] using hc)
  · rw [cornerCoordinates_two_of_isVertical D hv]
    have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (quadraticCoordChange z).2) 0 := by
      simp only [quadraticCoordChange]; fun_prop (disch := norm_num)
    exact eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [quadraticCoordChange] using hc)

theorem neighborFace_ne (D : TubeFace) (j : Fin 3) : neighborFace D j ≠ D := by cases D <;> fin_cases j <;> decide

theorem eventually_cornerChart_eq_neighborFace (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      cornerChart k D j z = cornerChart k (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z) ∧ cornerCoordinates D j z ∈ tubeDomain k D ∧
      cornerCoordinates (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z) ∈ tubeDomain k (neighborFace D j) := by
  have hd := eventually_cornerCoordinates_mem_tubeDomain k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four D j
  have hd' := eventually_comp_neighborCornerCoordMap (isVertical D) j (eventually_cornerCoordinates_mem_tubeDomain k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four (neighborFace D j) (neighborCornerIndex j))
  have hn := eventually_norm_cornerCoordinates_snd_sub_one_lt k hk.cutoffRadius_pos D
  have hn' := (tendsto_neighborCornerCoordMap_zero (isVertical D) j).eventually (eventually_norm_cornerCoordinates_snd_sub_one_lt k hk.cutoffRadius_pos (neighborFace D j))
  have e1 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 - z.1) (by fun_prop) (by simp)
  have e2 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 - z.2) (by fun_prop) (by simp)
  have e3 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.1) (by fun_prop) (by simp)
  have e4 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.2) (by fun_prop) (by simp)
  have e5 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.1 ^ 2) (by fun_prop) (by simp)
  have e6 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.2 ^ 2) (by fun_prop) (by simp)
  filter_upwards [hd, hd', hn, hn', e1, e2, e3, e4, e5, e6] with z hdz hdz' hnz hnz' h3 h4 h5 h6 h7 h8 h1 h2
  have hp := hdz h1 h2
  have hp' := hdz' h1 h2
  refine ⟨?_, hp, hp'⟩
  have hrel := isCornerGluing_cornerCoordinates_neighborFace k D j z h1 h2 h3 h4 h5 h6 h7 h8 (fun hj => by subst hj; exact ⟨hnz, by simpa [neighborCornerIndex] using hnz'⟩)
  exact (hk.tubeAtlas.tubeOverlapsAtCorners D (neighborFace D j) (neighborFace_ne D j).symm _ hp _ hp').mpr hrel

end MonopoleEquations.CornerCoordinateChanges
