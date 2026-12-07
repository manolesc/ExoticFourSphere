import MonopoleEquations.ControlledCharts.TubeChartNearAxis
import MonopoleEquations.ControlledCharts.BlendedTransitionMap
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

theorem isHolomorphicWithSignAt_tubeChart_of_not_mem [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] (k : Parameters) (hk : TubeAtlas k) (D : TubeFace) :
    ∀ p ∈ tubeDomain k D, p.2 ∉ transitionAnnuli k → IsHolomorphicWithSignAt (tubeChart k D) 1 p := by
  intro p hp hz
  obtain ⟨hc0, hc1, -, hd⟩ := hk.isSmall
  have hdel : tubeRadius k ≤ 1 / 1000 := by
    have h4 : k.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
    have : tubeRadius k < 1 / 1000 * k.cutoffRadius ^ 4 := hd
    nlinarith
  have fin : ∀ T : ComplexTwoSpace → ComplexTwoSpace, tubeChart k D = MonopoleEquations.BubbleGluing.faceSymmetry D ∘ T → T p ∈ genericLocus → IsHolomorphicWithSignAt T 1 p →
      IsHolomorphicWithSignAt (tubeChart k D) 1 p := by
    intro T hT hm hh
    rw [hT]
    have hs := ((Fact.out : FaceSymmetryProperties).faceSymmetry_holomorphic_invariant D _ hm).2.1
    have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp _ _ 1 1 p hh hs
    rwa [one_mul] at this
  cases hD : isVertical D
  · have hT := hk.tubesAreOpenCharts .horizontal
    have hpH : p ∈ horizontalTubeDomain k := by rw [tubeDomain_eq_ite] at hp; simpa [hD] using hp
    have han := analyticAt_horizontalTubeChart hc0 hdel hpH hz
    exact fin (horizontalTubeChart k) (by rw [tubeChart_eq_faceSymmetry_comp]; simp [hD]) (hT.2.1 hpH)
      (Or.inl ⟨rfl, han, complexDerivDet_ne_zero han (hT.2.2.2 p hpH)⟩)
  · have hT := hk.tubesAreOpenCharts .vertical
    have hpV : p ∈ verticalTubeDomain k := by rw [tubeDomain_eq_ite] at hp; simpa [hD] using hp
    have han := analyticAt_verticalTubeChart hc0 hc1 hdel hpV hz
    exact fin (verticalTubeChart k) (by rw [tubeChart_eq_faceSymmetry_comp]; simp [hD]) (hT.2.1 hpV)
      (Or.inl ⟨rfl, han, complexDerivDet_ne_zero han (hT.2.2.2 p hpV)⟩)

end MonopoleEquations.HolomorphicTubeCharts

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.HolomorphicTubeCharts

theorem tubeChartProperties [Fact EventuallyTubeAtlas] [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] : TubeChartProperties := by
  unfold TubeChartProperties
  filter_upwards [(Fact.out : EventuallyTubeAtlas)] with k hk D
  obtain ⟨hc0, hc1, -, -⟩ := hk.isSmall
  exact ⟨fun w h0 h1 => tubeChart_eq_faceChart_tubeCoordChange_near_axis k hc0 hc1 (Real.exp_pos _) D w h0 h1, isHolomorphicWithSignAt_tubeChart_of_not_mem k hk D,
    fun w hw j => endDepth_lt_depthThreshold hc0 hc1 D hw j⟩

instance instFactTubeChartProperties
    [Fact EventuallyTubeAtlas] [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] : Fact TubeChartProperties := ⟨tubeChartProperties⟩

end MonopoleEquations.BubbleGluing
