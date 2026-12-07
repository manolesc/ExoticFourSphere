import MonopoleEquations.BubbleTreeModels.TransportedFieldKernel
import MonopoleEquations.BubbleTreeModels.VertexGaugeSetFiniteness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Fact LeftRightMulIsDoubleCover]

theorem potential_eq_gaugeTransform_inv [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] {a b : TwoChartConnection r s} (hb : ContDiff ℝ ∞ b.potential) {w : SimilarityData}
    (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u univ)
    (hA : ∀ y, a.potential y = gaugeTransform Frame.flat u (similarityPullback b.potential w) y) :
    ∀ y, b.potential y = gaugeTransform Frame.flat (fun z => star (u (similarityMap (inv w) z))) (similarityPullback a.potential (inv w)) y := by
  have ha : a.potential = gaugeTransform Frame.flat u (similarityPullback b.potential w) := funext hA
  have hu' : ContDiff ℝ ∞ u := contDiffOn_univ.1 hu.contDiffOn
  have key : gaugeTransform Frame.flat (fun z => star (u (similarityMap (inv w) z))) (similarityPullback a.potential (inv w)) = b.potential := by
    rw [ha, pullbackPotential_gaugeTransform (contDiff_pullbackPotential hb w) hu' (inv w), pullbackPotential_pullbackPotential, similarityMul_inv_cancel hw, pullbackPotential_one]
    exact gaugeTransform_star_gaugeTransform hb (isSmoothUnitaryOn_comp_similarityMap hu (inv w))
  intro y; rw [key]

theorem transportedField_transportedField_inv {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {w : SimilarityData} (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s}
    (hu : IsSmoothUnitaryOn u univ) (φ : RealFourSpace → V) :
    transportedField P w u (transportedField P (inv w) (fun z => star (u (similarityMap (inv w) z))) φ) = φ := by
  funext y
  have hy := hu.mem_unitary y (mem_univ y)
  have hl : w.2.1 ^ 2 * w.2.1⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hw.1.ne', one_pow]
  have h2 : (inv w).2.1 = w.2.1⁻¹ := rfl
  simp only [transportedField, similarityMap_inv_similarityMap hw, h2, map_smul, smul_smul, hl, one_smul]
  rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.mul_star_self_of_mem hy, hP.groupAction_one]
  rfl

theorem transportedField_sum_smul {P : QuaternionicRepresentation r s V} {k : ℕ} (w : SimilarityData) (u : RealFourSpace → GaugeAmbientAlgebra r s) (c : Fin k → ℝ)
    (f : Fin k → RealFourSpace → V) : transportedField P w u (∑ i, c i • f i) = ∑ i, c i • transportedField P w u (f i) := by
  funext y
  simp [transportedField, Finset.sum_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm]

section
variable [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ}

def transportedTree (T : BubbleTree B p.numWords k) (β : Fin T.numVertices ≃ Fin T.numVertices) (w : Fin T.numVertices → SimilarityData) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) :
    BubbleTree B p.numWords k :=
  { T with baseComponent := T.baseComponent, bubbleComponent := fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v)) }

theorem transportedTree_isAdmissible [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact FieldEquationTransitionCovariance] [Fact GaugeConformalChange] [Fact MetricConformalChange]
    (hS : StandingHypotheses 𝒟) {ε₀ : ℝ} (T : BubbleTree B p.numWords k) (hT : T.IsAdmissible 𝒟 ε₀) {β h w u}
    (hI : BubbleTree.IsIsomorphism 𝒟.metric T T β h w u) : (transportedTree T β w u).IsAdmissible 𝒟 ε₀ := by
  have hP := hS.isAdmissible
  have hg : ∀ v, IsSimilarity (w v) := fun v => ⟨(hI.scale_pos_norm_eq_one_unitary v).1, (hI.scale_pos_norm_eq_one_unitary v).2.1⟩
  have hu : ∀ v, IsSmoothUnitaryOn (u v) univ := fun v => (hI.scale_pos_norm_eq_one_unitary v).2.2
  have hA : ∀ v y, (T.bubble v).potential y = gaugeTransform Frame.flat (u v) (similarityPullback (T.bubble (β v)).potential (w v)) y := hI.potential_eq_gaugeTransform_flat
  refine ⟨hT.isSolution, hT.parent_lt_and_basePoint_eq, hT.basePoint_mem_chart_source, hT.norm_spinFrame_eq_one_and_unitary, hT.siblings_separated, hT.bubble_isInstanton, hT.le_energy_or_flat_with_two_children, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hT.component_mem i).1, fun v => transportedField_mem_chiralAdjointL2Kernel hP (hT.bubble_isInstanton (β v)) (hg v) (hu v) (hA v) ((hT.component_mem i).2 (β v))⟩
  · intro i j
    rw [← hT.componentInner_eq_ite i j]
    simp only [BubbleTree.componentInner, transportedTree]
    congr 1
    exact (Finset.sum_congr rfl fun v _ => integral_inner_transportedField hP (hg v) (hu v) _ _).trans
      (Equiv.sum_comp β (fun v => ∫ y, ⟪T.bubbleComponent i v y, T.bubbleComponent j v y⟫))
  · intro ξ hξ ψ hψ
    have hΨ : ∀ x, transportedField P (inv (w (β.symm x))) (fun z => star (u (β.symm x) (similarityMap (inv (w (β.symm x))) z)))
        (ψ (β.symm x)) ∈ (T.bubble x).chiralAdjointL2Kernel P := by
      intro x
      have := transportedField_mem_chiralAdjointL2Kernel hP (hT.bubble_isInstanton (β.symm x)) (isSimilarity_inv (hg _)) (isSmoothUnitaryOn_star (isSmoothUnitaryOn_comp_similarityMap (hu _) _))
        (potential_eq_gaugeTransform_inv (hT.bubble_isInstanton (β (β.symm x))).contDiff_potential (hg _) (hu _) (hA _)) (hψ (β.symm x))
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨c, hc1, hc2⟩ := hT.exists_eq_sum_components ξ hξ _ hΨ
    refine ⟨c, hc1, fun v => ?_⟩
    have e := congrArg (transportedField P (w v) (u v)) (hc2 (β v))
    rw [show β.symm (β v) = v from β.symm_apply_apply v] at e
    rw [transportedField_transportedField_inv hP (hg v) (hu v), transportedField_sum_smul] at e
    exact e

def transportedBubbleFrames (T : BubbleTree B p.numWords k) : Set (Fin k → Fin T.numVertices → RealFourSpace → V) :=
  {F | ∃ β h w u, BubbleTree.IsIsomorphism 𝒟.metric T T β h w u ∧ F = fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v))}

theorem transportedBubbleFrames_finite [Fact SimilaritySymmetriesFinite] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact ConstantCurvatureModels]
    (hS : StandingHypotheses 𝒟) {ε₀ : ℝ} (hε : 0 < ε₀) (T : BubbleTree B p.numWords k) (hT : T.IsAdmissible 𝒟 ε₀)
    (hF : (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration) : (transportedBubbleFrames (𝒟 := 𝒟) T).Finite := by
  have hsub : transportedBubbleFrames (𝒟 := 𝒟) T ⊆ ⋃ β : Fin T.numVertices ≃ Fin T.numVertices,
      (fun f : Fin T.numVertices → SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s) => fun i v => transportedField P (f v).1 (f v).2 (T.bubbleComponent i (β v))) ''
        (Set.pi univ (automorphismDataAt (𝒟 := 𝒟) T β)) := by
    rintro _ ⟨β, h, w, u, hI, rfl⟩
    exact mem_iUnion.2 ⟨β, fun v => (w v, u v), fun v _ => ⟨fun v => (w v, u v), h, hI, rfl⟩, rfl⟩
  exact (finite_iUnion fun β => (Set.Finite.pi fun v => finite_vertexGaugeSet_of_isAdmissible hS hε T hT hF β v).image _).subset hsub

end

theorem exists_finset_unitary_framesCorrespond [Fact SimilaritySymmetriesFinite] [Fact TwoChartConnectionProperties] [Fact MomentFunctionalEquivariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact GaugeConformalChange] [Fact MetricConformalChange]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) {𝒟 : DeformationPath B} (hS : StandingHypotheses 𝒟)
    (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (hε : 0 < ε₀)
    (T : BubbleTree B p.numWords k) (hT : T.IsAdmissible 𝒟 ε₀) (hF : (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration) :
    ∃ Γ : Finset (StandardInnerSpaceEnd k), (∀ g ∈ Γ, g ∈ unitary (StandardInnerSpaceEnd k)) ∧ ∀ β h w u, BubbleTree.IsIsomorphism 𝒟.metric T T β h w u →
      ∃ g ∈ Γ, BubbleTree.FramesCorrespond (P := P) (T.changeFrame g) T β h w u := by
  classical
  have hP := hS.isAdmissible
  have hMom : ∀ F ∈ transportedBubbleFrames (𝒟 := 𝒟) T, ∃ g ∈ unitary (StandardInnerSpaceEnd k), T.changeFrame g = { T with baseComponent := T.baseComponent, bubbleComponent := F } := by
    rintro _ ⟨β, h, w, u, hI, rfl⟩
    exact ((Fact.out : MomentFunctionalEquivariance) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT 1 (one_mem _)).2.2.2 T.baseComponent _
      (transportedTree_isAdmissible hS T hT hI)
  let gsel : (Fin k → Fin T.numVertices → RealFourSpace → V) → StandardInnerSpaceEnd k := fun F =>
    if hex : ∃ g ∈ unitary (StandardInnerSpaceEnd k), T.changeFrame g = { T with baseComponent := T.baseComponent, bubbleComponent := F } then hex.choose else 1
  refine ⟨(transportedBubbleFrames_finite hS hε T hT hF).toFinset.image gsel, ?_, ?_⟩
  · intro g hg
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hg
    simp only [gsel]
    split_ifs with hex
    · exact hex.choose_spec.1
    · exact one_mem _
  · intro β h w u hI
    have hFm : (fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v))) ∈ transportedBubbleFrames (𝒟 := 𝒟) T := ⟨β, h, w, u, hI, rfl⟩
    have hex := hMom _ hFm
    refine ⟨gsel _, Finset.mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 hFm, rfl⟩, ?_⟩
    have hg : T.changeFrame (gsel (fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v)))) =
        { T with baseComponent := T.baseComponent, bubbleComponent := fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v)) } := by
      simp only [gsel, dif_pos hex]; exact hex.choose_spec.2
    have h0 := congrArg BubbleTree.baseComponent hg
    have hχ : (T.changeFrame (gsel (fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v))))).bubbleComponent =
        fun i v => transportedField P (w v) (u v) (T.bubbleComponent i (β v)) := eq_of_heq (congr_arg_heq BubbleTree.bubbleComponent hg)
    intro i
    refine ⟨fun a x hx => ?_, by rw [h0], fun v y => congrFun (congrFun (congrFun hχ i) v) y⟩
    have := (isIsomorphism_gauge_mem_ker_groupAction hP T hF hI a x hx).2
    rw [h0]
    simp [ThickenedTargetSpace.gaugeTransform, this]

end TreeAutomorphismFiniteness

theorem automorphismActionFinite [Fact SimilaritySymmetriesFinite] [Fact TwoChartConnectionProperties] [Fact MomentFunctionalEquivariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact LeftRightMulIsDoubleCover] [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact GaugeConformalChange] [Fact MetricConformalChange] : AutomorphismActionFinite := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT hF
  exact TreeAutomorphismFiniteness.exists_finset_unitary_framesCorrespond hB hS p ε₀ k C H hε T hT hF

instance instFactAutomorphismActionFinite
    [Fact SimilaritySymmetriesFinite] [Fact TwoChartConnectionProperties] [Fact MomentFunctionalEquivariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact LeftRightMulIsDoubleCover] [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact GaugeConformalChange] [Fact MetricConformalChange] : Fact AutomorphismActionFinite :=
  ⟨automorphismActionFinite⟩

end MonopoleEquations
