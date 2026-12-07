import MonopoleEquations.BubbleTreeModels.FrameChangeLocalModel
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FrameChangeLinearity

theorem moments_equivariant [Fact ExistsMomentRepresentation] [Fact SegmentTransportProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    [Fact HasSmoothOperations] : MomentFunctionalEquivariance := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT g hg
  have hP := hS.isAdmissible
  have hst := hS.hasConvexCharts
  refine ⟨isAdmissible_changeFrame hP hT hg, stabilizedSectionCoords_changeFrame hP hT g, fun α => momentFunctional_changeFrame hP hst hT hg C H α,
    fun χ0 χv hT' => ?_⟩
  have hsp : ∀ i, ∃ c : Fin k → ℝ, χ0 i = ∑ j, c j • T.baseComponent j ∧ ∀ v, χv i v = ∑ j, c j • T.bubbleComponent j v :=
    fun i => hT.exists_eq_sum_components (χ0 i) (hT'.component_mem i).1 (χv i) (hT'.component_mem i).2
  choose c hc using hsp
  let gc : StandardInnerSpaceEnd k := Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (Matrix.of c)
  have hrefr : T.changeFrame gc = { T with baseComponent := χ0, bubbleComponent := χv } := by
    simp only [BubbleTree.changeFrame, gc, entry_matrixToCLM, Matrix.of_apply]
    congr 1
    · funext i; exact ((hc i).1).symm
    · funext i v; exact ((hc i).2 v).symm
  refine ⟨gc, matrixToCLM_mem_unitary_of_orthonormal_rows c fun i j => ?_, hrefr⟩
  have h := hT'.componentInner_eq_ite i j
  rw [← hrefr, componentInner_changeFrame hP hT gc 𝒟.metric i j] at h
  simp only [gc, entry_matrixToCLM, Matrix.of_apply, hT.componentInner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

instance instFactMomentEquivariance
    [Fact ExistsMomentRepresentation] [Fact SegmentTransportProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] :
    Fact MomentFunctionalEquivariance := ⟨moments_equivariant⟩

end MonopoleEquations
