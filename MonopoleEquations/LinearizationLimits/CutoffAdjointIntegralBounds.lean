import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem finiteAtlas_isAdmissible [Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
theorem orthonormalFrameMetric_hasIntegralProperties [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := (@Fact.out IntegralPropertiesHold _) G

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem abs_integral_le_integral_of_abs_le [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {p q : 𝒜.LocalFamily ℝ} (hp : 𝒜.IsContinuous p) (hq : 𝒜.IsContinuous q)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |p a x| ≤ q a x) : |G.integral p| ≤ G.integral q := by
  refine abs_le.mpr ⟨?_, (orthonormalFrameMetric_hasIntegralProperties G).integral_mono hp hq fun a x hx => (abs_le.mp (h a x hx)).2⟩
  have := (orthonormalFrameMetric_hasIntegralProperties G).integral_mono (isContinuous_mul (isContinuous_const (-1)) hq) hp fun a x hx => by
    simpa using (abs_le.mp (h a x hx)).1
  rw [(orthonormalFrameMetric_hasIntegralProperties G).integral_const_mul] at this
  linarith

theorem differentiableAt_of_contDiffOn_of_isOpen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem l2NormSq_nonneg [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (u : 𝒜.LocalFamily W) : 0 ≤ M.l2NormSq u :=
  (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_nonneg fun _ _ _ => sq_nonneg _

theorem abs_l2Inner_le [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    |M.l2Inner u v| ≤ √(M.l2NormSq u) * √(M.l2NormSq v) := by
  have hC := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry κ κ
  have hi := (hC.isSmooth_inner hκ hu hv).1
  have hnu := (hC.isSmooth_norm_sq hκ hu).1
  have hnv := (hC.isSmooth_norm_sq hκ hv).1
  have h1 : |M.l2Inner u v| ≤ M.frameGeometry.integral (fun a x => ‖u a x‖ * ‖v a x‖) :=
    abs_integral_le_integral_of_abs_le M.frameGeometry hi (isContinuous_mul hnu hnv) (fun a x _ => abs_real_inner_le_norm _ _)
  have h2 := (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_mul_sq_le_mul_integral_sq hnu hnv
  rw [← Real.sqrt_mul (l2NormSq_nonneg M u)]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_isNormBoundedBy_of_isSmoothSection [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : ∃ C, 0 ≤ C ∧ 𝒜.IsNormBoundedBy u C := by
  have hn := ((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmooth_norm_sq hκ hu |>.1
  have hc := (finiteAtlas_isAdmissible 𝒜).continuous_globalize hn
  obtain ⟨C, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a x hx => ?_⟩
  have e := (finiteAtlas_isAdmissible 𝒜).globalize_chart_symm hn.1 a x hx
  have h := hCb ((𝒜.chart a).symm x) (mem_univ _)
  rw [e] at h
  exact (by simpa using h : ‖u a x‖ ≤ C).trans (le_max_left _ _)

theorem l2NormSq_le_sq_mul_integral_one [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) {C : ℝ} (hC : 𝒜.IsNormBoundedBy u C) :
    M.l2NormSq u ≤ C ^ 2 * M.frameGeometry.integral (fun _ _ => 1) := by
  have hn := ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry κ κ).isSmooth_norm_sq hκ hu |>.2.1
  have h := (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_mono hn (isContinuous_const (C ^ 2)) fun a x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (hC a x hx) 2
  have e : M.frameGeometry.integral (fun _ _ => C ^ 2) = C ^ 2 * M.frameGeometry.integral (fun _ _ => 1) := by
    rw [← (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_const_mul]; simp
  unfold CompatibleMetric.l2NormSq; rw [← e]; exact h
end

end CutoffAdjointEstimates
end MonopoleEquations
