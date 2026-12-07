import MonopoleEquations.NeckSplicingLimits.CokernelSpanningSubmodule
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedCokernelSpace
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthogonalSumMk_fst {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (u : W) (v : W') : (orthogonalSumMk u v).fst = u := by simp [orthogonalSumMk]
theorem orthogonalSumMk_snd {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (u : W) (v : W') : (orthogonalSumMk u v).snd = v := by simp [orthogonalSumMk]
theorem orthogonalSumMk_zero {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : (orthogonalSumMk (0 : W) (0 : W')) = 0 := by simp [orthogonalSumMk]

theorem derivCodiff_const_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (x : RealFourSpace) : codiffSelfDualOperator e Γ (fun _ => (0 : CotangentTensor W)) x = 0 := by
  simp [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem integrable_inner_of_continuous_memLp {ψ φ : RealFourSpace → V} (hψ : Continuous ψ ∧ MemLp ψ 2) (hφ : Continuous φ ∧ MemLp φ 2) :
    Integrable fun z => ⟪ψ z, φ z⟫ := by
  refine Integrable.mono' (hψ.2.norm.integrable_mul hφ.2.norm) (hψ.1.inner hφ.1).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  exact norm_inner_le_norm _ _

theorem spinor_mem_l2AdjointKernel (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) {ψ : RealFourSpace → V} (hψ : ψ ∈ v.chiralAdjointL2Kernel P) :
    (fun y => orthogonalSumMk (ψ y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) ∈ v.l2AdjointKernel P := by
  refine ⟨?_, fun y => ?_, ?_⟩
  · have e : (fun y => orthogonalSumMk (ψ y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) =
        fun y => (WithLp.prodContinuousLinearEquiv 2 ℝ V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).symm (ψ y, 0) := rfl
    rw [e]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).symm.contDiff.comp
      (hψ.1.prodMk contDiff_const)
  · simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk_fst, orthogonalSumMk_snd, derivCodiff_const_zero, hψ.2.1 y, orthogonalSumMk_zero]
  · have e : (fun y => ‖orthogonalSumMk (ψ y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))‖ ^ 2) = fun y => ‖ψ y‖ ^ 2 := by
      funext y; rw [WithLp.prod_norm_sq_eq_of_L2, orthogonalSumMk_fst, orthogonalSumMk_snd]; simp
    rw [e]; exact hψ.2.2

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem spinorLift_mem_thickenedAdjointKernel [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (c : Configuration 𝒜 r s V) {ξ : ThickenedTargetSpace 𝒜 V p.numWords} (hξ : ξ ∈ p.chiralAdjointSolutionSet M c) :
    ((fun a x => orthogonalSumMk (ξ.1 a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)), ξ.2.1, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) ∈ p.thickenedAdjointKernel M c := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  refine ⟨⟨?_, fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · refine (hD.2.2.2.2.2.1 _).2 ⟨?_, ?_⟩
    · simp only [orthogonalSumMk_fst]; exact hξ.1.1
    · simp only [orthogonalSumMk_snd]; exact (hc M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle).isSmoothSection_zero
  · show orthogonalSumMk (ξ.1 a x) 0 = 0
    rw [hξ.1.2 a x hx, orthogonalSumMk_zero]
  · have h0 : p.wordCombination M c 0 a x = 0 := by simp [ThickeningChoice.wordCombination]
    simp only [ThickeningChoice.thickenedAdjointOperator, QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk_fst, orthogonalSumMk_snd, derivCodiff_const_zero, h0, hξ.2 a x hx]
    simp [orthogonalSumMk]

theorem spinorProj_mem_chiralAdjointSolutionSet [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (c : Configuration 𝒜 r s V) {ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords} (hϖ : ϖ ∈ p.thickenedAdjointKernel M c) (e : StandardInnerSpace p.numWords) :
    (((fun a x => (ϖ.1 a x).fst), ϖ.2.1, e) : ThickenedTargetSpace 𝒜 V p.numWords) ∈ p.chiralAdjointSolutionSet M c := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  refine ⟨⟨((hD.2.2.2.2.2.1 _).1 hϖ.1.1).1, fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · show (ϖ.1 a x).fst = 0
    rw [hϖ.1.2 a x hx]; simp
  · have h := congrArg (fun w : DeformationDomainFiber r s V => w.fst) (hϖ.2 a x hx)
    simp only [ThickeningChoice.thickenedAdjointOperator, QuaternionicRepresentation.adjointChiralCodiffOperator] at h
    simp only [WithLp.sub_fst, orthogonalSumMk_fst] at h
    exact sub_eq_zero.1 (by simpa using h)

end
end ThickenedCokernelSpace
end MonopoleEquations
