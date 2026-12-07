import MonopoleEquations.ControlledCharts.CornerTubeLogDensityRatio
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem fst_ne_zero_and_snd_ne_of_mem_tubeDomain (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (h : p ∈ tubeDomain k D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> exact ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem cornerCoordinates_mk_snd_eq (D : TubeFace) (j : Fin 3) (a b s : ℂ) : (cornerCoordinates D j (a, s)).2 = (cornerCoordinates D j (b, s)).2 := by
  cases D <;> fin_cases j <;> simp [cornerCoordinates, isVertical]

theorem cornerCoordinates_zero_fst (D : TubeFace) (j : Fin 3) (s : ℂ) : (cornerCoordinates D j (0, s)).1 = 0 := by
  cases D <;> fin_cases j <;> simp [cornerCoordinates, isVertical]

theorem cornerCoordinates_fst_ne_zero (D : TubeFace) (j : Fin 3) (t s : ℂ) (ht : t ≠ 0) (hs : s ≠ 0) : (cornerCoordinates D j (t, s)).1 ≠ 0 := by
  cases D <;> fin_cases j <;> simp [cornerCoordinates, isVertical, ht, hs]

theorem continuous_cornerCoordinates_left (D : TubeFace) (j : Fin 3) (s : ℂ) : Continuous (fun t : ℂ => cornerCoordinates D j (t, s)) := by
  cases D <;> fin_cases j <;> simp only [cornerCoordinates, isVertical] <;> simp <;> constructor <;> fun_prop

theorem eventually_pantsEndLogDensity_eq_cornerLogPotential [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k)
    (hR : ∀ D : TubeFace, ∃ R : ComplexTwoSpace → ℝ, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear R (0, w) ∧ R (0, w) = 0 ∧
      ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → R p = tubeLogDensityRatio k D p) (D : TubeFace) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → pantsEndLogDensity D j (cornerCoordinates D j z).2 = cornerLogPotential (isVertical D) j (0, z.2) := by
  have hE := (eventually_tubeLogDensityRatio_cornerCoordinates k hk D j).and ((eventually_cornerCoordinates_mem_tubeDomain k hk.cutoffRadius_pos hk.cutoffRadius_lt_one_div_four D j).and (cornerLogPotential_isSmoothNear_zero_and_eq_zero (isVertical D) j).1)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hE
  filter_upwards [ball_mem_nhds (0 : ComplexTwoSpace) hr] with z hz h1 h2
  have hz2r : ‖z.2‖ < r := by
    have := mem_ball_zero_iff.mp hz; exact lt_of_le_of_lt (norm_snd_le z) this
  have hline : ∀ t : ℂ, ‖t‖ < r → ((t, z.2) : ComplexTwoSpace) ∈ ball (0 : ComplexTwoSpace) r := by
    intro t ht; rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt ht hz2r
  set w := (cornerCoordinates D j z).2 with hw
  obtain ⟨-, hw0, hw1⟩ := fst_ne_zero_and_snd_ne_of_mem_tubeDomain k D _ ((hb z hz).2.1 h1 h2)
  obtain ⟨R, hRw⟩ := hR D
  obtain ⟨hsm, h0, hev⟩ := hRw w hw0 hw1
  have hwt : ∀ t : ℂ, (cornerCoordinates D j (t, z.2)).2 = w := fun t => by rw [hw]; exact cornerCoordinates_mk_snd_eq D j t z.1 z.2
  have hcm0 : cornerCoordinates D j (0, z.2) = (0, w) := Prod.ext (cornerCoordinates_zero_fst D j z.2) (hwt 0)
  have htend : Tendsto (fun t : ℂ => cornerCoordinates D j (t, z.2)) (𝓝[≠] 0) (𝓝 ((0, w) : ComplexTwoSpace)) := by
    rw [← hcm0]; exact ((continuous_cornerCoordinates_left D j z.2).tendsto 0).mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun t : ℂ => R (cornerCoordinates D j (t, z.2))) (𝓝[≠] 0) (𝓝 0) := by
    rw [← h0]; exact (hsm.self_of_nhds.continuousAt).tendsto.comp htend
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < r := by
    have : ContinuousAt (fun t : ℂ => ‖t‖) 0 := continuous_norm.continuousAt
    exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by simpa using lt_of_le_of_lt (norm_nonneg _) hz2r)))
  have heq : (fun t : ℂ => R (cornerCoordinates D j (t, z.2))) =ᶠ[𝓝[≠] 0] (fun t => cornerLogPotential (isVertical D) j (t, z.2) - pantsEndLogDensity D j w) := by
    filter_upwards [htend.eventually hev, hball, self_mem_nhdsWithin] with t ht1 ht2 ht3
    rw [ht1 (cornerCoordinates_fst_ne_zero D j t z.2 ht3 h2), ((hb _ (hline t ht2)).1 ht3 h2), hwt t]
  have hc0 : ContinuousAt (cornerLogPotential (isVertical D) j) (0, z.2) :=
    ((hb _ (hline 0 (by simpa using lt_of_le_of_lt (norm_nonneg _) hz2r))).2.2).continuousAt
  have t2 : Tendsto (fun t : ℂ => cornerLogPotential (isVertical D) j (t, z.2) - pantsEndLogDensity D j w) (𝓝[≠] 0)
      (𝓝 (cornerLogPotential (isVertical D) j (0, z.2) - pantsEndLogDensity D j w)) := by
    have hl : Tendsto (fun t : ℂ => ((t, z.2) : ComplexTwoSpace)) (𝓝[≠] 0) (𝓝 ((0, z.2) : ComplexTwoSpace)) :=
      ((by fun_prop : Continuous (fun t : ℂ => ((t, z.2) : ComplexTwoSpace))).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hc0.tendsto.comp hl).sub tendsto_const_nhds
  have := tendsto_nhds_unique (t1.congr' heq) t2
  linarith

theorem pullbackPotential_eq_of_eventuallyEq_comp [Fact LogAbsDetFDerivPullbackProperties] {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {b : Bool} {j : Fin 3} {z : ComplexTwoSpace} (heq : Φ =ᶠ[𝓝 z] Ψ ∘ neighborCornerCoordMap b j)
    (hΨ : IsHolomorphicWithSignAt Ψ 1 (neighborCornerCoordMap b j z)) : volumeFormPullback logVolumeDensity Φ z = volumeFormPullback logVolumeDensity Ψ (neighborCornerCoordMap b j z) := by
  obtain ⟨hs, hls⟩ := neighborCornerCoordMap_isHolomorphic_and_logAbsDetFDeriv_eq_zero b j z
  have hlj := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp Ψ (neighborCornerCoordMap b j) z (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hs).1 (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hΨ).1).1
  have hpt : Φ z = Ψ (neighborCornerCoordMap b j z) := heq.eq_of_nhds
  simp only [volumeFormPullback]
  rw [logAbsDetFDeriv_congr_of_eventuallyEq heq, hlj, hls, hpt, add_zero]

theorem cornerLogPotentialConst_neighborFace (D : TubeFace) (j : Fin 3) : cornerLogPotentialConst (isVertical D) j = cornerLogPotentialConst (isVertical (neighborFace D j)) (neighborCornerIndex j) := by
  cases D <;> fin_cases j <;> rfl

theorem exists_cornerLogPotential_eq_neighbor [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] (k : Parameters) (hk : AdmissibleParameters k) (D : TubeFace) (j : Fin 3) :
    ∃ r > 0, ∀ z ∈ ball (0 : ComplexTwoSpace) r,
      cornerLogPotential (isVertical D) j z = cornerLogPotential (isVertical (neighborFace D j)) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z) := by
  have hc := eventually_eventually_nhds_of_coords_ne_zero (P := fun y => cornerChart k D j y = cornerChart k (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j y))
    (by filter_upwards [eventually_cornerChart_eq_neighborFace k hk D j] with z hz h1 h2 using (hz h1 h2).1)
  have hA := eventually_pullbackPotential_cornerChart k hk D j
  have hA' := eventually_comp_neighborCornerCoordMap (isVertical D) j (eventually_pullbackPotential_cornerChart k hk (neighborFace D j) (neighborCornerIndex j))
  have hs := (cornerLogPotential_isSmoothNear_zero_and_eq_zero (isVertical D) j).1
  have hs' := (tendsto_neighborCornerCoordMap_zero (isVertical D) j).eventually (cornerLogPotential_isSmoothNear_zero_and_eq_zero (isVertical (neighborFace D j)) (neighborCornerIndex j)).1
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp ((hc.and hA).and (hA'.and (hs.and hs')))
  refine ⟨r, hr, ?_⟩
  apply eqOn_ball_of_eq_off_axes (f := cornerLogPotential (isVertical D) j) (g := fun z => cornerLogPotential (isVertical (neighborFace D j)) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z))
  · intro y hy; exact (hb y hy).2.2.1.continuousAt
  · intro y hy
    exact ((hb y hy).2.2.2.continuousAt).comp (continuous_neighborCornerCoordMap (isVertical D) j).continuousAt
  · intro z hz h1 h2
    obtain ⟨⟨hcz, hAz⟩, hA'z, -⟩ := hb z hz
    obtain ⟨-, hpb⟩ := hAz h1 h2
    obtain ⟨hhol', hpb'⟩ := hA'z h1 h2
    have e := pullbackPotential_eq_of_eventuallyEq_comp (Φ := cornerChart k D j) (Ψ := cornerChart k (neighborFace D j) (neighborCornerIndex j)) (b := isVertical D) (j := j) (hcz h1 h2) hhol'
    rw [hpb, hpb', ← cornerLogPotentialConst_neighborFace] at e
    have := logNorm_add_logNorm_neighborCornerCoordMap (isVertical D) j z
    linarith

theorem neighborCornerCoordMap_mk_zero (b : Bool) (j : Fin 3) (z : ComplexTwoSpace) : neighborCornerCoordMap b j (z.1, 0) = (0, (neighborCornerCoordMap b j z).2) := by
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with h | h <;> rw [h] <;> simp [prodSwap, negSwap]

theorem eq_neighborCornerIndex_of_neighborFace_eq (D : TubeFace) (j j' : Fin 3) (h : neighborFace (neighborFace D j) j' = D) : j' = neighborCornerIndex j := by
  revert h; cases D <;> fin_cases j <;> fin_cases j' <;> decide

end MonopoleEquations.CornerCoordinateChanges
