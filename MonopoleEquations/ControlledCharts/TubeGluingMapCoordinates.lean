import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [← h1, ← h2]; exact this

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.apply_symm_apply x
  rw [← h1, ← h2]; exact this

theorem continuous_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.continuous

theorem realMapOfComplexPairMap_apply [Fact OrthogonalComplexStructureFacts] (Φ : ComplexTwoSpace → ComplexTwoSpace) (z : ComplexTwoSpace) : realMapOfComplexPairMap Φ (complexPairToRealFourSpace z) = complexPairToRealFourSpace (Φ z) := by
  simp [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem realMapOfComplexPairMap_comp [Fact OrthogonalComplexStructureFacts] (Φ Ψ : ComplexTwoSpace → ComplexTwoSpace) : realMapOfComplexPairMap Φ ∘ realMapOfComplexPairMap Ψ = realMapOfComplexPairMap (Φ ∘ Ψ) := by
  funext x; simp [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem isSmoothNear_comp_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ComplexTwoSpace → A} {z : ComplexTwoSpace}
    (h : IsSmoothNear f z) : IsSmoothNear (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace z) := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have hc : Continuous realFourSpaceToComplexPair := continuous_realFourSpaceToComplexPair
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace z)) (𝓝 z) := by
    have := hc.tendsto (complexPairToRealFourSpace z); rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  filter_upwards [ht.eventually h] with y hy
  have hL : ContDiffAt ℝ ∞ realFourSpaceToComplexPair y := by rw [← h2]; exact L.symm.contDiff.contDiffAt
  exact hy.comp y hL

theorem isSmoothNear_realMapOfComplexPairMap [Fact OrthogonalComplexStructureFacts] {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : IsSmoothNear Φ z) : IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace z) := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have h' := isSmoothNear_comp_realFourSpaceToComplexPair h
  filter_upwards [h'] with y hy
  have hL : ContDiffAt ℝ ∞ complexPairToRealFourSpace ((Φ ∘ realFourSpaceToComplexPair) y) := by rw [← h1]; exact L.contDiff.contDiffAt
  exact hL.comp y hy

theorem exists_local_inverse_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f p) : ∃ g : ComplexTwoSpace → ComplexTwoSpace, g (f p) = p ∧
    (∀ᶠ y in 𝓝 p, g (f y) = y) ∧ (∀ᶠ u in 𝓝 (f p), f (g u) = u) ∧ IsSmoothNear g (f p) := by
  obtain ⟨Φ, hp, hEq⟩ := h
  have hfp : f p = Φ p := hEq hp
  have htp : Φ p ∈ Φ.target := Φ.map_source hp
  refine ⟨Φ.symm, ?_, ?_, ?_, ?_⟩
  · rw [hfp]; exact Φ.left_inv hp
  · filter_upwards [Φ.open_source.mem_nhds hp] with y hy
    rw [hEq hy]; exact Φ.left_inv hy
  · rw [hfp]
    filter_upwards [Φ.open_target.mem_nhds htp] with u hu
    have hs : Φ.symm u ∈ Φ.source := Φ.map_target hu
    rw [hEq hs]; exact Φ.right_inv hu
  · rw [hfp]
    have hc : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
      have := Φ.contMDiffOn_invFun
      exact contMDiffOn_iff_contDiffOn.mp this
    filter_upwards [Φ.open_target.mem_nhds htp] with u hu
    exact hc.contDiffAt (Φ.open_target.mem_nhds hu)

theorem isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

theorem eventually_isInvertible_potentialFrame [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] {u : RealFourSpace → ℝ} {x : RealFourSpace} (hs : IsSmoothNear u x) (hp : complexSecondDeriv u x ∈ posDefComplexLinearOperators) :
    ∀ᶠ y in 𝓝 x, (potentialFrame u y).IsInvertible := by
  filter_upwards [(((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff u x hs).2 hp).1] with y hy
  rw [(Fact.out : FrameOfMetricCalculus).potentialFrame_eq_frameOfMetric]
  exact ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric isInvertible_one hy.1).1

end MonopoleEquations.TubeGluingMaps
