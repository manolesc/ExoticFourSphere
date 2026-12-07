import MonopoleEquations.ControlledCharts.TubeChartNormBounds
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

lemma complexDerivDet_ne_zero [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (ha : AnalyticAt ℂ Φ p)
    (hl : IsSmoothLocalDiffeomorphAt Φ p) : complexDerivDet Φ p ≠ 0 := by
  have hinv := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ p hl).2.2
  have htc : realFourSpaceToComplexPair (complexPairToRealFourSpace p) = p := by ext <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
  have hm := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (Φ := Φ) (x := complexPairToRealFourSpace p) (by rw [htc]; exact ha)
  have hdet := hm.2.2.2.1
  rw [htc] at hdet
  obtain ⟨e, he⟩ := hinv
  have hne : (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).det ≠ 0 := by
    rw [← he]; exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  intro h0
  rw [h0, norm_zero] at hdet
  exact hne (by rw [hdet]; norm_num)

lemma analyticAt_verticalTubeChart {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) (hdel : tubeRadius k ≤ 1 / 1000) {p : ComplexTwoSpace}
    (hp : p ∈ verticalTubeDomain k) (hz : p.2 ∉ transitionAnnuli k) : AnalyticAt ℂ (verticalTubeChart k) p := by
  have hz1 : ¬ (k.cutoffRadius ≤ ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ ≤ 2 * k.cutoffRadius) := fun h => hz (Or.inl h)
  obtain ⟨χ, hχ⟩ := exists_eventually_cutoffNearOne_eq_of_not_mem_annulus hc0 hz1
  have hχp : k.cutoffNearOne p.2 = χ := hχ.self_of_nhds
  have hq : ∀ᶠ q in 𝓝 p, k.cutoffNearOne q.2 = χ := (continuousAt_snd (p := p)).eventually hχ
  have hv := four_mul_add_cutoffNearOne_mul_ne_zero hc0 hc1 hdel hp
  rw [hχp] at hv
  have hden : p.1 * (4 * p.2 + (χ : ℂ) * p.1 * (1 + p.2)) ≠ 0 := mul_ne_zero hp.1 hv
  have hR : AnalyticAt ℂ (fun q : ComplexTwoSpace => ((q.1, -2 * (2 * (1 - q.2) - (χ : ℂ) * q.1 * (1 + q.2)) /
      (q.1 * (4 * q.2 + (χ : ℂ) * q.1 * (1 + q.2)))) : ComplexTwoSpace)) p :=
    analyticAt_fst.prod ((analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.sub analyticAt_snd)).sub
      ((analyticAt_const.mul analyticAt_fst).mul (analyticAt_const.add analyticAt_snd)))).div
      (analyticAt_fst.mul ((analyticAt_const.mul analyticAt_snd).add
        ((analyticAt_const.mul analyticAt_fst).mul (analyticAt_const.add analyticAt_snd)))) hden)
  refine hR.congr ?_
  filter_upwards [hq] with q hq1
  show _ = ((q.1, -2 * (2 * (1 - q.2) - (k.cutoffNearOne q.2 : ℂ) * q.1 * (1 + q.2)) /
      (q.1 * (4 * q.2 + (k.cutoffNearOne q.2 : ℂ) * q.1 * (1 + q.2)))) : ComplexTwoSpace)
  rw [hq1]

def blendedLinear (χ a b : ℂ) (y : ℂ) : ℂ := (1 - χ) * (a + b * y) + χ * (1 - 2 * y)
def blendedCoordinate (χ a b : ℂ) (q : ComplexTwoSpace) : ℂ := 4 * q.2 * q.1 / (2 - q.1 * blendedLinear χ a b q.2)
def blendedTransitionMap (χ a b : ℂ) (q : ComplexTwoSpace) : ComplexTwoSpace := (q.2 * (1 - χ * blendedCoordinate χ a b q / 2), 2 / (2 - blendedCoordinate χ a b q))

lemma analyticAt_horizontalTubeChart {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hdel : tubeRadius k ≤ 1 / 1000) {p : ComplexTwoSpace}
    (hp : p ∈ horizontalTubeDomain k) (hz : p.2 ∉ transitionAnnuli k) : AnalyticAt ℂ (horizontalTubeChart k) p := by
  have hz1 : ¬ (k.cutoffRadius ≤ ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ ≤ 2 * k.cutoffRadius) := fun h => hz (Or.inl h)
  have hz2 : ¬ (1 / 4 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 / 2) := fun h => hz (Or.inr (Or.inl h))
  have hz3 : ¬ (2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4) := fun h => hz (Or.inr (Or.inr h))
  obtain ⟨χ, hχ⟩ := exists_eventually_cutoffNearOne_eq_of_not_mem_annulus hc0 hz1
  obtain ⟨a, b, hab⟩ := exists_eventually_cutoffOneSub_eq_affine hp.2.2.1 hz2 hz3
  have hB : ∀ᶠ y in 𝓝 p.2, horizontalCoefficient k y = blendedLinear (χ : ℂ) a b y := by
    filter_upwards [hχ, hab] with y h1 h2
    rw [horizontalCoefficient_eq, h1, h2]; rfl
  have hq : ∀ᶠ q in 𝓝 p, k.cutoffNearOne q.2 = χ := (continuousAt_snd (p := p)).eventually hχ
  have hqB : ∀ᶠ q in 𝓝 p, horizontalCoefficient k q.2 = blendedLinear (χ : ℂ) a b q.2 := (continuousAt_snd (p := p)).eventually hB
  obtain ⟨d1, d2⟩ := two_sub_ne_zero_of_mem_horizontalTubeDomain hdel hp
  rw [hB.self_of_nhds] at d1
  have hz' : horizontalZCoord k p = blendedCoordinate (χ : ℂ) a b p := by
    show 4 * p.2 * p.1 / (2 - p.1 * horizontalCoefficient k p.2) = _; rw [hB.self_of_nhds]; rfl
  rw [hz'] at d2
  have hBl : AnalyticAt ℂ (fun q : ComplexTwoSpace => blendedLinear (χ : ℂ) a b q.2) p :=
    ((analyticAt_const.sub analyticAt_const).mul (analyticAt_const.add
      (analyticAt_const.mul analyticAt_snd))).add
      (analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_snd)))
  have hzA : AnalyticAt ℂ (blendedCoordinate (χ : ℂ) a b) p :=
    ((analyticAt_const.mul analyticAt_snd).mul analyticAt_fst).div
      (analyticAt_const.sub (analyticAt_fst.mul hBl)) d1
  have hR : AnalyticAt ℂ (blendedTransitionMap (χ : ℂ) a b) p :=
    (analyticAt_snd.mul (analyticAt_const.sub ((analyticAt_const.mul hzA).div analyticAt_const
      two_ne_zero))).prod (analyticAt_const.div (analyticAt_const.sub hzA) d2)
  refine hR.congr ?_
  filter_upwards [hq, hqB] with q h1 h2
  show _ = ((q.2 * (1 - (k.cutoffNearOne q.2 : ℂ) * (4 * q.2 * q.1 / (2 - q.1 * horizontalCoefficient k q.2)) / 2),
    2 / (2 - 4 * q.2 * q.1 / (2 - q.1 * horizontalCoefficient k q.2))) : ComplexTwoSpace)
  rw [h1, h2]; rfl

end MonopoleEquations.HolomorphicTubeCharts
