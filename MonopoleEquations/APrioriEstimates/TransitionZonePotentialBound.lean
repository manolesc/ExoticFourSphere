import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.APrioriEstimates.UniformContDiffBounds
import MonopoleEquations.APrioriEstimates.UniformCovariantDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

open UniformFrameBounds in
theorem potentialBoundOnTransitionZone_holds [Fact NearSeedJetBounds] [Fact QuasiChartPullbackExists] [Fact UnitaryGaugeNormComparison] [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : PotentialBoundOnTransitionZone := by
  obtain ⟨δG, hδG, hG⟩ := (Fact.out : NearSeedJetBounds)
  obtain ⟨δU, hδU, KU, hKU, hUN⟩ := (Fact.out : UnitaryGaugeNormComparison)
  refine ⟨min δG δU, lt_min hδG hδU, fun δ₀ n hT C => ?_⟩
  obtain ⟨r₀, hr₀, -, hGr⟩ := hG δ₀ n hT (max C 1) 1 one_pos
  obtain ⟨t, ht⟩ := hGr 2 (max C 1)
  obtain ⟨Sg, hSg⟩ := exists_norm_connectionFormICoeff_zero_le (max C 1)
  refine ⟨KU * (4 * (t ^ 2 + (|Sg| + max C 1 ^ 2) * ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)‖ * |t|)) + 1, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε j lam c α φ hjR hlam hlam1 hU hSol a x hx
  have hC1 : C ≤ max C 1 := le_max_left _ _
  have hK1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hxU : x ∈ 𝒜.chartTarget a := hx.1
  have hτp : 1 ≤ S.depth ((𝒜.chart a).symm x) ∧ S.depth ((𝒜.chart a).symm x) ≤ j + 3 := hx.2
  have hpY : (𝒜.chart a).symm x ∈ Y := hA.sublevel_subset _ (by linarith)
  obtain ⟨Q, hQB, hQ⟩ := hA.exists_boundedChart _ hpY
  obtain ⟨-, hQτ⟩ := hQ (by linarith)
  have hball : ∀ y ∈ ball (0 : RealFourSpace) 1, 1 / 2 ≤ S.depth (Q.map y) ∧ S.depth (Q.map y) ≤ j + 7 / 2 := by
    intro y hy
    have h := hQτ y hy
    rw [min_eq_left (show S.depth ((𝒜.chart a).symm x) ≤ R by linarith)] at h
    rcases le_total (S.depth (Q.map y)) R with h1 | h1
    · rw [min_eq_left h1] at h
      have := abs_le.1 h
      constructor <;> linarith
    · rw [min_eq_right h1] at h
      have := (abs_le.1 h).2
      exfalso; linarith
  have hρ1 : ∀ q, -1 ≤ S.depth q → S.cutoff q = 1 := hA.qualitative.cutoff_eq_one_of_neg_one_le_depth
  have hΩ : ∀ q, S.cutoff q = 1 → q ∈ Ω := fun q hq =>
    hA.qualitative.tsupport_cutoff_subset (subset_tsupport _ (by rw [Function.mem_support, hq]; exact one_ne_zero))
  obtain ⟨D, hDU, hfr, hDok, hDsm, hDsol, hDic⟩ :=
    (Fact.out : QuasiChartPullbackExists) δ₀ n hT X 𝒜 B S Ω hA.qualitative _ Q c hU.isSmoothConfiguration
  have hsol' := hDsol 1 lam {q | 0 < S.depth q} (ball 0 1) isOpen_ball
    (fun y hy => ⟨hy, by show 0 < S.depth (Q.map y); linarith [(hball y hy).1]⟩) hlam
    (fun q hq => hΩ q (hρ1 q (by
      by_contra h
      exact hq (hlam1 q (by linarith))))) hSol
  have hsol2 : (D.restrict (ball (0 : RealFourSpace) 1)).IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun _ => 1) (fun _ => 1) :=
    isPinnedSolution_congr hsol'
      (fun y hy => by
        show (1 : ℝ) = 1 * S.cutoff (Q.map y)
        rw [hρ1 _ (by linarith [(hball y hy).1])]; ring)
      (fun y hy => by
        show (1 : ℝ) = lam (Q.map y)
        exact (hlam1 _ (by linarith [(hball y hy).2])).symm)
      contDiffOn_const contDiffOn_const
  have hFB : FrameBoundedOn D.frame (ball 0 1) 12 C := hfr ▸ hQB.1
  have hfB : IteratedFDerivBoundedOn (S.conformalFactor ∘ Q.map) (ball 0 1) 12 C := hQB.2.1
  have hcond : ∀ y ∈ (D.restrict (ball (0 : RealFourSpace) 1)).domain, 1 ≤ (fun _ : RealFourSpace => (1 : ℝ)) y ∧
      distSeedOrbit ((D.restrict (ball (0 : RealFourSpace) 1)).spinor y) < δ₀ ∧ distSeedOrbit ((D.restrict (ball (0 : RealFourSpace) 1)).spinor y) ≤ δG := by
    intro y hy
    obtain ⟨b, hb⟩ := 𝒜.exists_mem_chart_source (Q.map y)
    have hyΩ : Q.map y ∈ Ω := hΩ _ (hρ1 _ (by linarith [(hball y hy).1]))
    obtain ⟨-, -, -, hd⟩ := hDic y hy b hb
    have hd1 := (hd hyΩ).1
    have hy' : 𝒜.chart b (Q.map y) ∈ 𝒜.chartTargetOver {q | 0 < S.depth q} b := by
      show 𝒜.chart b (Q.map y) ∈ 𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' {q | 0 < S.depth q}
      refine ⟨(𝒜.chart b).map_source hb, ?_⟩
      show 0 < S.depth ((𝒜.chart b).symm (𝒜.chart b (Q.map y)))
      rw [(𝒜.chart b).left_inv hb]; linarith [(hball y hy).1]
    obtain ⟨hlt, heq⟩ := hU.isUnitaryGauge.norm_lt_and_norm_eq_distSeedOrbit b _ hy'
    have hle := hU.norm_le b _ hy'
    refine ⟨le_rfl, ?_, ?_⟩
    · show distSeedOrbit (D.spinor y) < δ₀
      rw [hd1, ← heq]; exact hlt
    · show distSeedOrbit (D.spinor y) ≤ δG
      rw [hd1, ← heq]; exact hle.trans (min_le_left _ _)
  have hJ := ht (D.restrict (ball (0 : RealFourSpace) 1)) (S.conformalFactor ∘ Q.map) (fun _ => 1) 0 rfl hsol2 hcond
    (frameBoundedOn_mono hFB (by norm_num) hC1) (iteratedFDerivBoundedOn_mono hfB (by norm_num) hC1) (iteratedFDerivBoundedOn_const_one hK1)
    (frameBoundedOn_mono hFB (by norm_num) hC1) (iteratedFDerivBoundedOn_mono hfB (by norm_num) hC1) (iteratedFDerivBoundedOn_const_one hK1)
    0 (mem_ball_self hr₀)
  have hΦ0 : ‖D.spinor 0‖ ≤ |t| := by
    have h := hJ.spinor_jetLe [] (by simp)
    have h' : ‖D.spinor 0‖ ≤ t ^ 1 := by simpa [iteratedCovariantDerivAlong, LocalConfiguration.restrict] using h
    rw [pow_one] at h'; exact h'.trans (le_abs_self t)
  have hcv : ∀ i, ‖covariantDerivAlong D.frame (bifundamentalDoubletFirstRep.gaugeConnection D.potential) i D.spinor 0‖ ≤ t ^ 2 := fun i => by
    have h := hJ.spinor_jetLe [i] (by simp)
    simpa [iteratedCovariantDerivAlong, LocalConfiguration.restrict] using h
  have hDsm' : D.frame.IsSmoothOn (ball 0 1) := hDU ▸ hDok.frame_isSmoothOn
  have hfsm : ContDiffOn ℝ ∞ (S.conformalFactor ∘ Q.map) (ball 0 1) := hDsm S.conformalFactor hA.qualitative.contMDiff_conformalFactor
  have hSB := (Fact.out : SeedAndUnitaryGaugeReduction) D.frame (ball 0 1) (S.conformalFactor ∘ Q.map) hDsm' hfsm
  have hth : ‖quarterComplexGradient D.frame (S.conformalFactor ∘ Q.map) 0‖ ≤ max C 1 ^ 2 := by
    rw [(hSB.2.2.2.2.1 0 (mem_ball_self one_pos)).2.2.2]
    have he : ‖D.frame 0‖ ≤ max C 1 := by
      have := (hFB 0 (mem_ball_self one_pos)).2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at this; exact this.trans hC1
    have hf : ‖iteratedFDeriv ℝ 1 (S.conformalFactor ∘ Q.map) 0‖ ≤ max C 1 :=
      (hfB 0 (mem_ball_self one_pos) 1 (by norm_num)).trans hC1
    have h1 := norm_covariantDeriv_zero_le he hf
    nlinarith
  have hsg : ‖D.frame.connectionFormICoeff 0‖ ≤ |Sg| :=
    (hSg D.frame hDsm' (frameBoundedOn_mono hFB (by norm_num) hC1)).trans (le_abs_self _)
  have hcA := norm_twistedCovariantDeriv_le D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor 0 hcv hsg hth hΦ0
  have hp0 : Q.map 0 = (𝒜.chart a).symm x := Q.map_zero
  have hpsrc : Q.map 0 ∈ (𝒜.chart a).source := by rw [hp0]; exact (𝒜.chart a).map_target hxU
  obtain ⟨-, -, -, hd0⟩ := hDic 0 (mem_ball_self one_pos) a hpsrc
  have hd0' := (hd0 (by rw [hp0]; exact hΩ _ (hρ1 _ (by linarith)))).2.2.1
  rw [hp0, (𝒜.chart a).right_inv hxU] at hd0'
  have hx0 : x ∈ 𝒜.chartTargetOver {q | 0 < S.depth q} a := by
    show x ∈ 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' {q | 0 < S.depth q}
    exact ⟨hxU, by show 0 < S.depth ((𝒜.chart a).symm x); linarith⟩
  have hug := hU.isUnitaryGauge.isUnitaryGauge a
  have hok : ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver {q | 0 < S.depth q} a)).IsSmooth :=
    ⟨hug.frame_isSmoothOn, (hU.isSmoothConfiguration.isConnection.smooth a).mono inter_subset_left, (hU.isSmoothConfiguration.isSmoothSection.1 a).mono inter_subset_left⟩
  have hL := (((Fact.out : LocalUnitaryGaugeExistsUnique) δ₀ n hT _ (𝒜.localize S.conformalFactor a) hok hug.contDiffOn_f).2.2 _ _ (hU.isUnitaryGauge.isLocallyGaugeEquivalent a)).2.2 x hx0
  have hcovEq := hL.2.2.2.1
  have hSB2 := ((Fact.out : SeedAndUnitaryGaugeReduction) (S.metric.frame a) _ (𝒜.localize S.conformalFactor a) hug.frame_isSmoothOn hug.contDiffOn_f).2.2.2.2.2.1
    (α a) (φ a) hug x hx0
  have hN := (hUN (α a x) (φ a x) _ _ (hug.mem_normalSlice x hx0) ((hU.norm_le a x hx0).trans (min_le_right _ _))
    hSB2.1 hSB2.2).1
  have hK0 : 0 ≤ KU := hKU.le
  calc ‖α a x‖ ≤ KU * ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + α a y)
        (fun y => firstRepBasePointAtOne + φ a y) x‖ := by linarith [norm_nonneg (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x)]
    _ = KU * ‖twistedCovariantDeriv D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor 0‖ := by rw [hd0']; exact congrArg (KU * ·) hcovEq
    _ ≤ KU * (4 * (t ^ 2 + (|Sg| + max C 1 ^ 2) * ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)‖ * |t|)) :=
        mul_le_mul_of_nonneg_left hcA hK0
    _ ≤ _ := by linarith

instance instFactZoneEstimate
    [Fact NearSeedJetBounds] [Fact QuasiChartPullbackExists] [Fact UnitaryGaugeNormComparison] [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] : Fact PotentialBoundOnTransitionZone := ⟨potentialBoundOnTransitionZone_holds⟩

end MonopoleEquations
