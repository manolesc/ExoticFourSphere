import MonopoleEquations.ControlledCharts.CornerLogPotentialNeighbor
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CornerCoordinateChanges

theorem cornerErrorTermExpansion [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact TubeLogDensityRatioExtends] [Fact EventuallyTubeAtlas] : CornerErrorTermExpansion := by
  have hc : ∀ᶠ k in smallRadiusThenLargeLength, 0 < k.cutoffRadius ∧ k.cutoffRadius < 1 / 4 := by
    simp only [smallRadiusThenLargeLength]
    rw [Filter.eventually_bind]
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with c hc
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall fun _ => hc
  filter_upwards [hc, (Fact.out : EventuallyTubeAtlas), (Fact.out : TubeLogDensityRatioExtends)] with k hck hpk hR
  have hk : AdmissibleParameters k := ⟨hpk, hck.1, hck.2⟩
  intro D j
  refine ⟨cornerLogPotential (isVertical D) j, cornerLogPotentialConst (isVertical D) j, (cornerLogPotential_isSmoothNear_zero_and_eq_zero _ _).1, (cornerLogPotential_isSmoothNear_zero_and_eq_zero _ _).2, ?_⟩
  obtain ⟨r, hr, hpair⟩ := exists_cornerLogPotential_eq_neighbor k hk D j
  have hA := eventually_pullbackPotential_cornerChart k hk D j
  have hB := eventually_pantsEndLogDensity_eq_cornerLogPotential k hk hR D j
  have hC := eventually_tubeLogDensityRatio_cornerCoordinates k hk D j
  have hP := eventually_cornerChart_eq_neighborFace k hk D j
  have hC' := eventually_comp_neighborCornerCoordMap (isVertical D) j (eventually_tubeLogDensityRatio_cornerCoordinates k hk (neighborFace D j) (neighborCornerIndex j))
  have hB' := eventually_comp_neighborCornerCoordMap (isVertical D) j (eventually_pantsEndLogDensity_eq_cornerLogPotential k hk hR (neighborFace D j) (neighborCornerIndex j))
  filter_upwards [ball_mem_nhds (0 : ComplexTwoSpace) hr, hA, hB, hC, hP, hC', hB'] with z hz hAz hBz hCz hPz hC'z hB'z h1 h2
  obtain ⟨-, a⟩ := hAz h1 h2
  have b := hBz h1 h2
  have c := hCz h1 h2
  obtain ⟨hco, -, hdom'⟩ := hPz h1 h2
  have c' := hC'z h1 h2
  have b' := hB'z h1 h2
  have hz0 : ((z.1, 0) : ComplexTwoSpace) ∈ ball (0 : ComplexTwoSpace) r := by
    rw [mem_ball_zero_iff, Prod.norm_def]; simp only [norm_zero]
    exact lt_of_le_of_lt (max_le (norm_fst_le z) (norm_nonneg _)) (mem_ball_zero_iff.mp hz)
  have p1 := hpair z hz
  have p2 := hpair _ hz0
  rw [neighborCornerCoordMap_mk_zero] at p2
  have hext : ∀ g : ComplexTwoSpace → ℝ, extendByZero k (neighborFace D j) g (cornerChart k D j z) = g (cornerCoordinates (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z)) := by
    intro g; rw [hco]; exact extendByZero_tubeChart_of_mem_tubeDomain k hk.tubeAtlas _ g _ hdom'
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [c, b]
  · rw [hext, c', b', ← p1, ← p2]
  · intro j' hj'
    have := eq_neighborCornerIndex_of_neighborFace_eq D j j' hj'
    subst this
    rw [hext, b', ← p2]

instance instFactCornerDensityDecomposition [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact TubeLogDensityRatioExtends] [Fact EventuallyTubeAtlas] : Fact CornerErrorTermExpansion := ⟨cornerErrorTermExpansion⟩

end MonopoleEquations.BubbleGluing
