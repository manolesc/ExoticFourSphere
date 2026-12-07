import MonopoleEquations.ProductDecompositionDegree.FirstOrderSymbolOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

def negEvalBasisBilinear : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ((RealFourSpace →L[ℝ] ℝ) →L[ℝ] CotangentTensor ℝ) :=
  -∑ i : Fin 4, ((ContinuousLinearMap.smulRightL ℝ (RealFourSpace →L[ℝ] ℝ) (CotangentTensor ℝ)).flip
    (EuclideanSpace.single i (1 : ℝ))) ∘L (ContinuousLinearMap.apply ℝ ℝ) ∘L
      (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ)))

theorem negEvalBasisBilinear_apply (e : RealFourSpace →L[ℝ] RealFourSpace) (L : RealFourSpace →L[ℝ] ℝ) (j : Fin 4) :
    negEvalBasisBilinear e L j = -L (e (EuclideanSpace.single j 1)) := by
  simp [negEvalBasisBilinear, Pi.single_apply]

theorem neg_covariantDeriv_zero_eq (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) :
    -covariantDeriv e (0 : Connection ℝ) f x = negEvalBasisBilinear (e x) (fderiv ℝ f x) := by
  ext j; rw [negEvalBasisBilinear_apply]; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem trivial_valid {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] : (TransitionCocycle.trivial 𝒜 W).IsOrthogonalCocycle where
  contDiffOn _ _ := contDiffOn_const
  norm_apply_eq _ _ _ _ _ := by simp [TransitionCocycle.trivial]
  apply_self_eq_one _ _ _ := rfl
  mul_comp_eq _ _ _ _ _ := by simp [TransitionCocycle.trivial]

theorem exists_bounded_neg_differential (hMk : LocalOperatorsExist) (hCn : HasMetricConnectionCalculus) (hCA : HasSmoothSectionCalculus) (hCD : CoordinateScaleDifferentialBounds) (G : OrthonormalFrameMetric 𝒜)
    (hTv : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsOrthogonalCocycle) {σ : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections}
    {σ' : InnerProductScale ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') :
    ∃ T : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections →ₗ[ℝ] ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).smoothSections,
      (∀ u, 𝒜.EqOnTargets (T u).1 (fun a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u.1 a) x)) ∧
        ∀ k, σ.IsBoundedLinear σ' (k + 1) k T := by
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := trivial_valid
  have hcon : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection G 0 := (hCn G).2.1
  have hconn := (hCn G).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hcon
  have hsm : ∀ u : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections, ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection
      (fun a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u.1 a) x) := fun u =>
    (hCA G ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G)).isSmoothSection_neg (hconn.isSmoothSection_covariantDeriv u.2.1)
  have hdif : ∀ (u : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections) a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (u.1 a) x := fun u a x hx =>
    ((u.2.1.1 a).differentiableOn (by simp) x hx).differentiableAt ((G.frame_isSmoothOn a).isOpen.mem_nhds hx)
  obtain ⟨T, hT⟩ := (hMk X 𝒜 ℝ (TransitionCocycle.trivial 𝒜 ℝ) htv (CotangentTensor ℝ) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) hTv).2.2.1
    (fun u a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u a) x) hsm
    (fun u v a x hx => by
      simp only [Pi.add_apply, Submodule.coe_add, neg_covariantDeriv_zero_eq]
      rw [fderiv_add (hdif u a x hx) (hdif v a x hx), map_add])
    (fun c u a x hx => by
      simp only [Pi.smul_apply, Submodule.coe_smul, neg_covariantDeriv_zero_eq]
      rw [fderiv_const_smul (hdif u a x hx), map_smul])
  refine ⟨T, hT, fun k => (hCD X 𝒜 ℝ (TransitionCocycle.trivial 𝒜 ℝ) htv (CotangentTensor ℝ) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) hTv σ σ' hσ hσ' T k).1
    ⟨fun a x => negEvalBasisBilinear (G.frame a x), fun _ _ => 0, fun a => negEvalBasisBilinear.contDiff.comp_contDiffOn (G.frame_isSmoothOn a).contDiffOn,
      fun _ => contDiffOn_const, fun u a x hx => ?_⟩⟩
  rw [hT u a hx]; simp only [neg_covariantDeriv_zero_eq, firstOrderOp]; simp
end
end MonopoleEquations.CompatibleDataExistence
