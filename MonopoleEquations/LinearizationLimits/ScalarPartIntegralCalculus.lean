import MonopoleEquations.LinearizationLimits.DeformationScalarBlock
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem finiteAtlas_isAdmissible [Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
theorem frameMetric_integralProperties [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := (@Fact.out IntegralPropertiesHold _) G
omit [MeasurableSpace X] [BorelSpace X] in
theorem smoothSectionCalculus_self [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) : TransitionCocycle.SmoothSectionCalculus G κ κ := (@Fact.out HasSmoothSectionCalculus _) G κ κ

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

theorem abs_integral_le [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {p q : 𝒜.LocalFamily ℝ} (hp : 𝒜.IsContinuous p) (hq : 𝒜.IsContinuous q)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |p a x| ≤ q a x) : |G.integral p| ≤ G.integral q := by
  refine abs_le.mpr ⟨?_, (frameMetric_integralProperties G).integral_mono hp hq fun a x hx => (abs_le.mp (h a x hx)).2⟩
  have := (frameMetric_integralProperties G).integral_mono (isContinuous_mul (isContinuous_const (-1)) hq) hp fun a x hx => by
    simpa using (abs_le.mp (h a x hx)).1
  rw [(frameMetric_integralProperties G).integral_const_mul] at this
  linarith

theorem geometryIntegral_zero [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.integral (fun _ _ => (0 : ℝ)) = 0 := by
  have := (frameMetric_integralProperties G).integral_const_mul 0 (fun _ _ => (0 : ℝ))
  simpa using this

theorem sq_integral_inner_le_mul [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    (G.integral fun a x => ⟪u a x, v a x⟫) ^ 2 ≤
      (G.integral fun a x => ‖u a x‖ ^ 2) * G.integral fun a x => ‖v a x‖ ^ 2 := by
  have h1 := ((smoothSectionCalculus_self G κ).isSmooth_norm_sq hκ hu).1
  have h2 := ((smoothSectionCalculus_self G κ).isSmooth_norm_sq hκ hv).1
  have hi := ((smoothSectionCalculus_self G κ).isSmooth_inner hκ hu hv).1
  have hab := abs_integral_le G hi (isContinuous_mul h1 h2) fun a x _ => abs_real_inner_le_norm _ _
  have hcs := (frameMetric_integralProperties G).integral_mul_sq_le_mul_integral_sq h1 h2
  calc (G.integral fun a x => ⟪u a x, v a x⟫) ^ 2 = |G.integral fun a x => ⟪u a x, v a x⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (G.integral fun a x => ‖u a x‖ * ‖v a x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ ≤ _ := hcs

theorem integral_norm_sq_pos_of_ne_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : u ∈ κ.smoothSections) (h0 : u ≠ 0) : 0 < G.integral fun a x => ‖u a x‖ ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  have := (frameMetric_integralProperties G).eq_zero_of_integral_nonpos ((smoothSectionCalculus_self G κ).isSmooth_norm_sq hκ hu.1).2.1 (fun _ _ _ => sq_nonneg _) hle
  apply h0
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have h := this a x hx
    simpa using h
  · exact hu.2 a x hx

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_isNormBoundedBy_of_isSmoothSection [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : ∃ C, 𝒜.IsNormBoundedBy u C := by
  have hc := ((smoothSectionCalculus_self G κ).isSmooth_norm_sq hκ hu).1
  by_cases h : ∃ a, ∃ x ∈ 𝒜.chartTarget a, True
  · obtain ⟨a, x, hx, -⟩ := h
    obtain ⟨b, y, -, hmax⟩ := (finiteAtlas_isAdmissible 𝒜).exists_forall_le hc a x hx
    exact ⟨_, fun c z hz => hmax c z hz⟩
  · exact ⟨0, fun a x hx => absurd ⟨a, x, hx, trivial⟩ h⟩

end DeformationScalarPartLimit
end MonopoleEquations
