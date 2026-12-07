import MonopoleEquations.BubbleTreeModels.GaugedOrthonormalFrames
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover

def gaugeAtAttachingPoint {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T' : BubbleTree B N k)
    (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (u : Fin T'.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) (v : Fin T'.numVertices) : GaugeAmbientAlgebra r s :=
  ((T'.parent v).map fun q => u q (T'.attachingPoint v)).getD (h (T'.chartIndex v) (T'.attachingPoint v))

theorem treeIsomorphism_of_basedIsomorphism [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) {N k : ℕ}
    (T' : BubbleTree B N k) (hvx : ∀ v, (T'.bubble v).IsSmoothAntiSelfDual) (hone : ∀ v, (T'.spinFrame v).2 = 1) (B₂ : B.EquivalentOffFinite) (z₂ : StabilizedConfiguration 𝒜 r s V N)
    (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hh : IsBundleIsomorphism T'.bundle.1 B₂.1 h) (hz : z₂.EqOnTargets (T'.configuration.gaugeTransform (T'.bundle.metric M) h))
    (pt0 : Fin T'.numVertices → X) (hpt : ∀ v, pt0 v = T'.basePoint v) (att0 : Fin T'.numVertices → RealFourSpace) (hatt : att0 = T'.attachingPoint)
    (vx2 : Fin T'.numVertices → TwoChartConnection r s) (cv : Fin T'.numVertices → GaugeAmbientAlgebra r s)
    (hq : Fin T'.numVertices → ℍ) (u h1 : Fin T'.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) (hcv : ∀ v, cv v = gaugeAtAttachingPoint T' h u v * T'.gaugeIdentification v)
    (hX : ∀ v, gaugeAtAttachingPoint T' h u v ∈ unitary (GaugeAmbientAlgebra r s)) (hι : ∀ v, T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s))
    (hhq : ∀ v, ‖hq v‖ = 1) (hq1 : ∀ c v, T'.parent c = some v → hq v = 1)
    (hI : ∀ v, (turnFramingThenRotate (T'.bubble v) (cv v) (hq v)).BasedIsomorphism (vx2 v) (u v) (h1 v)) (hvx2 : ∀ v, (vx2 v).IsSmoothAntiSelfDual)
    (χ0 : Fin k → ThickenedTargetSpace 𝒜 V N) (χv : Fin k → Fin T'.numVertices → RealFourSpace → V) :
    BubbleTree.IsIsomorphism M (⟨B₂, z₂, T'.numVertices, T'.parent, pt0, T'.chartIndex, fun _ => (1, 1), att0, vx2, fun _ => 1, χ0, χv⟩ :
      BubbleTree B N k) T' (Equiv.refl _) h (fun v => ((0 : RealFourSpace), (1 : ℝ), hq v)) u := by
  subst hatt
  have hcvu : ∀ v, cv v ∈ unitary (GaugeAmbientAlgebra r s) := fun v => by
    rw [hcv v]; exact Submonoid.mul_mem _ (hX v) (hι v)
  refine ⟨hh, hz, fun v => ?_, fun v => ⟨(hpt v).symm, rfl, hone v⟩,
    fun v => ⟨one_pos, hhq v, (hI v).isSmoothUnitaryOn_chartZero⟩, fun c v hcv' => ?_, fun v y => ?_, fun v Y θ hθ => ?_⟩
  · simp
  · change T'.attachingPoint c = similarityMap ((0 : RealFourSpace), (1 : ℝ), hq v) (T'.attachingPoint c)
    rw [hq1 c v hcv', similarity_zero_one_eq_leftRightMulCLM, leftRightMulCLM_one_one_apply]
  · obtain ⟨-, -, -, -, hA, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) (hvx v) (cv v) (hcvu v) (hq v) (hhq v)
    change (vx2 v).potential y = gaugeTransform Frame.flat (u v) (pullbackPotential (T'.bubble v).potential (similarityMap ((0 : RealFourSpace), (1 : ℝ), hq v))
      fun _ => (1 : ℝ) • leftRightMulCLM (hq v) 1) y
    rw [(hI v).potential_eq, hA, similarity_zero_one_eq_leftRightMulCLM]
    simp only [one_smul]
  · obtain ⟨o2, -, -, -, -, hinf, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) (hvx v) (cv v) (hcvu v) (hq v) (hhq v)
    obtain ⟨-, -, -, -, -, -, -, hIso, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP _ o2
    have e1 := (hIso (vx2 v) (u v) (h1 v) (hI v) (hvx2 v)).1 Y θ hθ
    change (vx2 v).transportFromInfinity Y θ * star (1 : GaugeAmbientAlgebra r s) * gaugeAtAttachingPoint T' h u v =
      u v Y * (T'.bubble v).transportFromInfinity (similarityMap ((0 : RealFourSpace), (1 : ℝ), hq v) Y) (leftRightMulCLM (hq v) 1 θ) * star (T'.gaugeIdentification v)
    rw [e1, hinf Y θ hθ, similarity_zero_one_eq_leftRightMulCLM, hcv v, star_mul]
    have hXX : star (gaugeAtAttachingPoint T' h u v) * gaugeAtAttachingPoint T' h u v = 1 := Unitary.star_mul_self_of_mem (hX v)
    simp only [star_one, mul_one, mul_assoc, hXX]

theorem treeFrameIsomorphism_gauged {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type}
    [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}
    (T' : BubbleTree B N k) (B₂ : B.EquivalentOffFinite) (z₂ : StabilizedConfiguration 𝒜 r s V N) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (pt0 : Fin T'.numVertices → X)
    (att0 : Fin T'.numVertices → RealFourSpace) (vx2 : Fin T'.numVertices → TwoChartConnection r s) (hq : Fin T'.numVertices → ℍ) (u : Fin T'.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) :
    BubbleTree.FramesCorrespond (P := P) (⟨B₂, z₂, T'.numVertices, T'.parent, pt0, T'.chartIndex, fun _ => (1, 1), att0, vx2, fun _ => 1,
      gaugedChartFrame P h T'.baseComponent, gaugedVertexFrame P u hq T'.bubbleComponent⟩ : BubbleTree B N k) T' (Equiv.refl _) h (fun v => ((0 : RealFourSpace), (1 : ℝ), hq v)) u :=
  fun i => ⟨fun a x hx => by simp [gaugedChartFrame, FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx], rfl, fun v y => rfl⟩

end BubbleTreeCover
end MonopoleEquations
