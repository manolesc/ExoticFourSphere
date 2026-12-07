import MonopoleEquations.BubbleTreeModels.OrthonormalFrameCardinality
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem tensorMap_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : CotangentTensor W) :
    pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) a = a := by
  ext i
  simp [pullbackTensorMap, EuclideanSpace.single_apply]

theorem pullbackPotential_leftRightMulCLM_one (A : GaugePotential r s) : pullbackPotential A (leftRightMulCLM 1 1) (fun _ => leftRightMulCLM 1 1) = A := by
  funext y
  simp only [pullbackPotential, leftRightMulCLM_one_one]
  exact tensorMap_id _

theorem similarity_zero_one_eq_leftRightMulCLM (hq : ℍ) : similarityMap ((0 : RealFourSpace), (1 : ℝ), hq) = leftRightMulCLM hq 1 := by
  funext y; simp [similarityMap]

def turnFramingThenRotate (v : TwoChartConnection r s) (c : GaugeAmbientAlgebra r s) (hq : ℍ) : TwoChartConnection r s := (v.rotateAndReframe 1 c).rotateAndReframe hq 1

theorem turnFramingThenRotate_properties [Fact RotateAndReframeInvariance] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (c : GaugeAmbientAlgebra r s) (hc : c ∈ unitary (GaugeAmbientAlgebra r s))
    (hq : ℍ) (hhq : ‖hq‖ = 1) :
    (turnFramingThenRotate v c hq).IsSmoothAntiSelfDual ∧ (turnFramingThenRotate v c hq).energy = v.energy ∧ (v.IsCentred → (turnFramingThenRotate v c hq).IsCentred) ∧
    (turnFramingThenRotate v c hq).codiffSelfDualKernelDim = v.codiffSelfDualKernelDim ∧ (turnFramingThenRotate v c hq).potential = pullbackPotential v.potential (leftRightMulCLM hq 1) (fun _ => leftRightMulCLM hq 1) ∧
    (∀ Y θ, ‖θ‖ = 1 → (turnFramingThenRotate v c hq).transportFromInfinity Y θ = v.transportFromInfinity (leftRightMulCLM hq 1 Y) (leftRightMulCLM hq 1 θ) * star c) ∧
    (∀ y, y ≠ 0 → (turnFramingThenRotate v c hq).framedAntiSelfDualFieldStrength y = (v.rotateAndReframe 1 c).framedAntiSelfDualFieldStrength (leftRightMulCLM hq 1 y)) ∧
    (P.IsQuaternionicUnitary → ∀ ψ, ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => ψ (leftRightMulCLM hq 1 y)) ∈ (turnFramingThenRotate v c hq).chiralAdjointL2Kernel P) := by
  have T1 := (Fact.out : RotateAndReframeInvariance) r s v 1 c hv norm_one hc
  obtain ⟨o1, -, m1, c1, d1, i1, -, O1⟩ := T1
  have T2 := (Fact.out : RotateAndReframeInvariance) r s (v.rotateAndReframe 1 c) hq 1 o1 hhq (one_mem _)
  obtain ⟨o2, -, m2, c2, d2, i2, f2, O2⟩ := T2
  refine ⟨o2, m2.trans m1, fun h => c2 (c1 h), d2.trans d1, ?_, fun Y θ hθ => ?_, f2, fun hP ψ => ?_⟩
  · simp only [turnFramingThenRotate, TwoChartConnection.rotateAndReframe, pullbackPotential_leftRightMulCLM_one]
  · rw [turnFramingThenRotate, i2 Y θ hθ, i1 _ _ (by rw [norm_leftRightMulCLM_one_of_norm_eq_one hq hhq]; exact hθ)]
    simp [leftRightMulCLM_one_one_apply]
  · rw [O1 V P hP ψ, O2 V P hP]
    simp only [leftRightMulCLM_one_one_apply]
    rfl

theorem integral_eq_of_frame_eq [MeasurableSpace X] (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rw [h]

theorem frameGeometry_frame (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl
theorem equivalentOffFinite_metric_frame (M : ℝ → CompatibleMetric B) (B1 : B.EquivalentOffFinite) (t : ℝ) : (B1.metric M t).frame = (M t).frame := rfl

theorem integral_equivalentOffFinite_metric_eq [MeasurableSpace X] (M : ℝ → CompatibleMetric B) (B1 B2 : B.EquivalentOffFinite) (t : ℝ) (f : 𝒜.LocalFamily ℝ) :
    (B1.metric M t).frameGeometry.integral f = (B2.metric M t).frameGeometry.integral f :=
  integral_eq_of_frame_eq _ _ (by rw [frameGeometry_frame, frameGeometry_frame, equivalentOffFinite_metric_frame, equivalentOffFinite_metric_frame]) f

section
variable [FiniteDimensional ℝ V]

theorem mem_chiralAdjointL2Kernel_iff_of_basedIsomorphism [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] (hP : P.IsQuaternionicUnitary) (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (c : GaugeAmbientAlgebra r s)
    (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) (hq : ℍ) (hhq : ‖hq‖ = 1) (vc : TwoChartConnection r s) (hvc : vc.IsSmoothAntiSelfDual)
    (h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s) (hI : (turnFramingThenRotate v c hq).BasedIsomorphism vc h0 h1) (ψ : RealFourSpace → V) :
    ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => P.groupAction (h0 y) (ψ (leftRightMulCLM hq 1 y))) ∈ vc.chiralAdjointL2Kernel P := by
  obtain ⟨o1, -, -, -, -, -, -, O1⟩ := turnFramingThenRotate_properties (P := P) v hv c hc hq hhq
  obtain ⟨-, -, -, -, -, -, -, hIso, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP _ o1
  rw [O1 hP ψ, (hIso vc h0 h1 hI hvc).2.2.2]

variable [MeasurableSpace X]

def gaugedChartFrame (P : QuaternionicRepresentation r s V) {N k : ℕ} (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (χ0 : Fin k → ThickenedTargetSpace 𝒜 V N) (i : Fin k) : ThickenedTargetSpace 𝒜 V N :=
  (𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h (χ0 i)).1, (χ0 i).2)
def gaugedVertexFrame (P : QuaternionicRepresentation r s V) {n k : ℕ} (u : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (hq : Fin n → ℍ) (χv : Fin k → Fin n → RealFourSpace → V)
    (i : Fin k) (v : Fin n) (y : RealFourSpace) : V :=
  ((1 : ℝ) ^ 2) • P.groupAction (u v y) (χv i v (similarityMap ((0 : RealFourSpace), (1 : ℝ), hq v) y))

theorem gaugedVertexFrame_eq (P : QuaternionicRepresentation r s V) {n k : ℕ} (u : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (hq : Fin n → ℍ)
    (χv : Fin k → Fin n → RealFourSpace → V) (i : Fin k) (v : Fin n) :
    gaugedVertexFrame P u hq χv i v = fun y => P.groupAction (u v y) (χv i v (leftRightMulCLM (hq v) 1 y)) := by
  funext y; simp [gaugedVertexFrame, similarity_zero_one_eq_leftRightMulCLM]

theorem cut_gauge_sum_smul_eq_sum_gaugedChartFrame (P : QuaternionicRepresentation r s V) {N k : ℕ} (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (χ0 : Fin k → ThickenedTargetSpace 𝒜 V N)
    (c : Fin k → ℝ) : (𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h (∑ i, c i • χ0 i)).1, (∑ i, c i • χ0 i).2) =
      ∑ i, c i • gaugedChartFrame P h χ0 i := by
  refine Prod.ext ?_ ?_
  · funext a x
    simp only [FiniteAtlas.indicatorTarget, ThickenedTargetSpace.gaugeTransform, gaugedChartFrame, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
    by_cases hx : x ∈ 𝒜.chartTarget a
    · simp [Set.indicator_of_mem hx, map_sum, Finset.sum_apply]
    · simp [Set.indicator_of_notMem hx]
  · simp [gaugedChartFrame, Prod.snd_sum]
end

end BubbleTreeCover
end MonopoleEquations
