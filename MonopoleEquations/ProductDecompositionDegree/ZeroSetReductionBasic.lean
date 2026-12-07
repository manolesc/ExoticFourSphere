import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ZeroSetReduction

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}

theorem measure_congr_frames (G G' : OrthonormalFrameMetric 𝒜) (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a)) : G.frameVolumeMeasure = G'.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.frameVolumeMeasure
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply withDensity_congr_ae
  have hU : MeasurableSet (𝒜.chartTarget a) := (G.frame_isSmoothOn a).isOpen.measurableSet
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem hU)] with x hx
  simp only [Frame.volumeDensity, h a hx]

theorem integral_congr_frames (G G' : OrthonormalFrameMetric 𝒜) (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a)) (f : 𝒜.LocalFamily ℝ) :
    G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral; rw [measure_congr_frames G G' h]

theorem integral_congr_eqOnTargets (G : OrthonormalFrameMetric 𝒜) (f g : 𝒜.LocalFamily ℝ) (h : 𝒜.EqOnTargets f g) : G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral
  congr 1; funext p
  unfold FiniteAtlas.globalize
  exact h _ ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)
end


section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem irreducible_congr (M : CompatibleMetric B) (c c' : Configuration 𝒜 r s V) (hA : 𝒜.EqOnTargets c.potential c'.potential) (hΦ : 𝒜.EqOnTargets c.matterField c'.matterField)
    (h : M.HasTrivialStabilizer c) : M.HasTrivialStabilizer c' := by
  refine ⟨fun ξ hξ h0 => h.1 ξ hξ fun a x hx => ?_,
    fun g hg h1 h2 a x hx => h.2 g hg (fun b y hy => ?_) (fun b y hy => ?_) a x hx⟩
  · have := h0 a x hx
    simpa only [QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, adjointConnection, hA a hx, hΦ a hx] using this
  · rw [hA b hy, h1 b hy]; simp only [CompatibleMetric.applyGauge, gaugeTransform, hA b hy]
  · rw [hΦ b hy, h2 b hy]; simp only [CompatibleMetric.applyGauge, hΦ b hy]

theorem isSol_of_isPerturbedSol_zero (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (N : 𝒜.LocalFamily (V → EquationFibre r s V))
    (cf : Configuration 𝒜 r s V) (hη : 𝒜.EqOnTargets η 0) (hN : 𝒜.EqOnTargets N 0) (h : M.IsPerturbedSolution τ η N cf) :
    M.IsSolution τ 0 cf := by
  refine ⟨h.1, fun a => ⟨h.1.isConnection.smooth a, h.1.isSmoothSection.1 a, fun x hx => ?_, fun x hx => ?_⟩⟩
  all_goals
    have h2 := congrArg WithLp.ofLp (h.2 a x hx)
    simp only [hN a hx, hη a hx, Pi.zero_apply, WithLp.ofLp_zero, sub_zero,
      Prod.mk_eq_zero] at h2
    try simp only [Pi.zero_apply]
  · exact h2.1
  · exact h2.2

theorem isSol_zero_of_eqOn_zero [MeasurableSpace X] (E : BlockWeightedExtension V) (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (c : Configuration 𝒜 r s V) (hη : 𝒜.EqOnTargets η 0) (h : E.IsSolution M τ η c) : E.IsSolution M τ 0 c :=
  ⟨h.isSmoothConfiguration, fun a => (h.curvature_eq a).trans (hη a), h.chiralOperator_eq_zero, h.constraint_eq_zero⟩
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]
theorem mem_zeroSet_action (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) (h : (t, x) ∈ 𝒢.zeroSet) :
    (t, 𝒢.action t g x) ∈ 𝒢.zeroSet := by
  refine ⟨hv.act_mem_domain t x g h.1, ?_⟩
  show 𝒢.fieldEquation t (𝒢.action t g x) = 0
  rw [hv.equation_act t x g h.1, show 𝒢.fieldEquation t x = 0 from h.2, map_zero]
theorem action_inv_action (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) :
    𝒢.action t g⁻¹ (𝒢.action t g x) = x := by
  rw [← hv.act_mul, inv_mul_cancel, hv.act_one]
end

section
variable {V V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V₁]
  [InnerProductSpace ℝ V₁]
theorem apply_apply_eq_add_of_comp_eq_add (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (p0 p1 : V →L[ℝ] V) (hr : ι ∘L ρ = p0 + p1) (v : V) :
    ι (ρ v) = p0 v + p1 v := by
  simpa using congrArg (fun T : V →L[ℝ] V => T v) hr
theorem apply_eq_of_projections_eq (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (p0 p1 : V →L[ℝ] V) (hl : ∀ v, ρ (ι v) = v)
    (hr : ι ∘L ρ = p0 + p1) (v v' : V) (h0 : p0 v = p0 v') (h1 : p1 v = p1 v') : ρ v = ρ v' := by
  calc ρ v = ρ (ι (ρ v)) := (hl _).symm
    _ = ρ (ι (ρ v')) := by rw [apply_apply_eq_add_of_comp_eq_add ι ρ p0 p1 hr, apply_apply_eq_add_of_comp_eq_add ι ρ p0 p1 hr, h0, h1]
    _ = ρ v' := hl _
theorem norm_apply_proj_apply_eq_norm_proj (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (p0 p1 : V →L[ℝ] V)
    (hadj : ∀ v w, ⟪ι v, w⟫ = ⟪v, ρ w⟫) (hl : ∀ v, ρ (ι v) = v) (hr : ι ∘L ρ = p0 + p1)
    (h10 : p1 * p0 = 0) (h01 : p0 * p1 = 0) (h11 : p1 * p1 = p1) (v : V) :
    ‖ρ (p1 (ι (ρ v)))‖ = ‖p1 v‖ := by
  have iso : ∀ w, ‖ι w‖ = ‖w‖ := fun w => by
    have : ‖ι w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hadj, hl]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have e2 : p1 (ι (ρ v)) = p1 v := by
    rw [apply_apply_eq_add_of_comp_eq_add ι ρ p0 p1 hr, map_add, ← ContinuousLinearMap.mul_apply, h10,
      ← ContinuousLinearMap.mul_apply, h11]
    simp
  have e3 : ι (ρ (p1 v)) = p1 v := by
    rw [apply_apply_eq_add_of_comp_eq_add ι ρ p0 p1 hr, ← ContinuousLinearMap.mul_apply, h01, ← ContinuousLinearMap.mul_apply, h11]
    simp
  rw [e2, ← iso, e3]
end

section
variable {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₁']
  [InnerProductSpace ℝ W₁']
theorem orthogonalSumMap_fst (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (z : OrthogonalSum W W₁) : (orthogonalSumMap f g z).fst = f z.fst := rfl
theorem orthogonalSumMap_snd (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (z : OrthogonalSum W W₁) : (orthogonalSumMap f g z).snd = g z.snd := rfl
theorem inner_self_orthogonalSumMap_zero_left (g : W₁ →L[ℝ] W₁') (z : OrthogonalSum W W₁) :
    ⟪orthogonalSumMap (0 : W →L[ℝ] W') g z, orthogonalSumMap (0 : W →L[ℝ] W') g z⟫ = ‖g z.snd‖ ^ 2 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0 : W →L[ℝ] W') z.fst, (0 : W →L[ℝ] W') z.fst⟫ + ⟪g z.snd, g z.snd⟫ = _
  simp [real_inner_self_eq_norm_sq]
end

end ZeroSetReduction
end MonopoleEquations
