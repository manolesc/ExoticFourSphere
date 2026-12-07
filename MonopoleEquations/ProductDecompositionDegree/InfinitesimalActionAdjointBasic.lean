import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} (u v : κ.smoothSections) (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem ofLocalFamily_congr {α : Type} {f g : 𝒜.LocalFamily α} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    𝒜.globalize f = 𝒜.globalize g := by
  funext p
  exact h _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)

variable [MeasurableSpace X]
theorem integral_congr (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral; rw [ofLocalFamily_congr h]

theorem familyIntegral_neg (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily ℝ) : G.integral (fun a x => -f a x) = -G.integral f := by
  unfold OrthonormalFrameMetric.integral; exact integral_neg _

theorem measure_congr_of_frame_eqOn (G G' : OrthonormalFrameMetric 𝒜) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, G.frame a x = G'.frame a x) : G.frameVolumeMeasure = G'.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.frameVolumeMeasure
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine withDensity_congr_ae ?_
  refine ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left ?_
  refine ae_restrict_of_forall_mem (𝒜.chart a).open_target.measurableSet fun x hx => ?_
  simp only [Frame.volumeDensity, h a x hx]

theorem integral_congr_of_frame_eqOn (G G' : OrthonormalFrameMetric 𝒜) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, G.frame a x = G'.frame a x) (f : 𝒜.LocalFamily ℝ) :
    G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral; rw [measure_congr_of_frame_eqOn G G' h]
end

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [Group G]

theorem transport_deriv_apply (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')
    (t : ℝ) (x : X) (ξ : L) : (𝒢.transport a b l c).infinitesimalAction t (a x) (l ξ) = a (𝒢.infinitesimalAction t x ξ) := by
  have h1 : (fun η : L₂ => (𝒢.transport a b l c).action t ((𝒢.transport a b l c).expMap η) (a x)) =
      (a : X → X₂) ∘ ((fun η : L => 𝒢.action t (𝒢.expMap η) x) ∘ (l.symm : L₂ → L)) := by
    funext η; simp [ParametrizedGaugeSystem.transport]
  unfold ParametrizedGaugeSystem.infinitesimalAction
  rw [h1, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  simp
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem inner_basisVector (η : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : ⟪η, InfinitesimalGaugeAlgebra.basisVector α⟫ = η α := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_right]

theorem unitaryCoord_apply (b : Fin s) (η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.circleFactorCoord b η = η (Sum.inr b) := by
  simp [InfinitesimalGaugeAlgebra.circleFactorCoord, piLpProj]

theorem eq_sum_smul_basisVector (η : InfinitesimalGaugeAlgebra r s) : η = ∑ α, η α • InfinitesimalGaugeAlgebra.basisVector α := by
  have := (EuclideanSpace.basisFun (GaugeAlgebraBasisIndex r s) ℝ).sum_repr η
  simpa [InfinitesimalGaugeAlgebra.basisVector] using this.symm

theorem inner_momentMap (P : QuaternionicRepresentation r s V) (v w : V) (η : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, η⟫ = ⟪P.infinitesimalAction η v, w⟫ := by
  conv_rhs => rw [eq_sum_smul_basisVector η]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sum_inner,
    inner_smul_left, QuaternionicRepresentation.infinitesimalActionDual, PiLp.inner_apply, PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [mul_comm]
end
end InfinitesimalActionAdjoint
end MonopoleEquations
