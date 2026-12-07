import MonopoleEquations.GeometricFamilyAssembly.BoundedChartCriteria
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace AssemblyChartBounds
open BubbleGluing

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem isAdaptedLocalIsometry_of_chartMap_comp [Fact FrameCarryingLaws] (𝔞 : AssemblyData c C₁ C₀ C R η) (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (hS : 𝔞.IsChartFrameSystem F) (i : ChartKind) (s : ℝ)
    (φ : RealFourSpace → RealFourSpace) (e' : Frame) (hφs : ContDiffOn ℝ ∞ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (𝔞.chartDomain i))
    (he' : e'.IsSmoothOn (ball 0 1))
    (hlin : ∀ x ∈ ball (0 : RealFourSpace) 1, ∃ q : Prop, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (𝔞.chartFrame i s) φ x) q ∧ (𝔞.chartMap i (φ x) ∈ 𝔞.complementImageClosedBall → q)) :
    F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall s (ball 0 1) (𝔞.chartMap i ∘ φ) e' := by
  obtain ⟨hU, hπ, he⟩ := hS
  refine ⟨he', fun x hx => ⟨i, φ x, by rw [hU]; exact hmaps hx, φ, rfl, isSmoothNear_of_contDiffOn_ball hφs hx, ?_, fun _ => ?_⟩⟩
  · rw [hπ]
  · rw [he]; obtain ⟨q, hq, hq'⟩ := hlin x hx; exact (Fact.out : FrameCarryingLaws).linearCondition_of_imp hq hq'

theorem weight_mul_mul_sixteen_le_one {W C₀ C₁ A L P : ℝ} {n : ℕ} (hW0 : 0 < W) (hW : W * (C₀ * L ^ 2) ≤ 1) (hn : (n : ℝ) ≤ C₁ * P)
    (hP : P ≤ 100 * A ^ 6 * L ^ 2) (hC₁ : 1 ≤ C₁) (hC₀ : 1600 * C₁ * A ^ 6 ≤ C₀) :
    W * ((n * 16 : ℕ) : ℝ) ≤ 1 := by
  push_cast
  have h1 : (n : ℝ) * 16 ≤ C₀ * L ^ 2 := by
    calc (n : ℝ) * 16 ≤ 16 * (C₁ * (100 * A ^ 6 * L ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ C₁); linarith
      _ = (1600 * C₁ * A ^ 6) * L ^ 2 := by ring
      _ ≤ C₀ * L ^ 2 := mul_le_mul_of_nonneg_right hC₀ (sq_nonneg L)
  exact (mul_le_mul_of_nonneg_left h1 hW0.le).trans hW

theorem multiplicityLe_sixteen_piecePoint [Fact SameImageCriteria] (𝔞 : AssemblyData c C₁ C₀ C R η) (hUM : ModelFrameRegionProperties c 𝔞.gluingData) (p : GluingPiece) (Sset : Set ComplexTwoSpace)
    (hS1 : ∀ v ∈ Sset, v ∈ 𝔞.gluingData.pieceDomain (p, true)) (hS2 : p = .middle → ∀ v ∈ Sset, v ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) :
    MultiplicityLe (𝔞.piecePoint p ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' Sset) 16 := by
  intro y
  have key := fun x (hx : x ∈ realFourSpaceToComplexPair ⁻¹' Sset) =>
    ((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hUM).1 ((p, true), realFourSpaceToComplexPair x) (hS1 _ hx) (fun h => hS2 h _ hx)
  rcases (realFourSpaceToComplexPair ⁻¹' Sset ∩ (𝔞.piecePoint p ∘ realFourSpaceToComplexPair) ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x0, hx0, hy0⟩
  · rw [h]; simp
  · obtain ⟨-, -, -, hcard, -⟩ := key x0 hx0
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun x => (p, realFourSpaceToComplexPair x)) ?_ ?_) hcard
    · rintro x ⟨hx, hy⟩
      exact ⟨hS1 _ hx, (Set.mem_singleton_iff.1 hy).trans (Set.mem_singleton_iff.1 hy0).symm, (key x hx).1⟩
    · intro x _ x' _ h
      have := congrArg (fun z : GluingPiece × ComplexTwoSpace => complexPairToRealFourSpace z.2) h
      simpa [complexPairToRealFourSpace_realFourSpaceToComplexPair] using this

theorem hasBoundedChartAt_of_const_cutoffs [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact MultiplicityCalculus] (𝔞 : AssemblyData c C₁ C₀ C R η)
    (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hS : 𝔞.IsChartFrameSystem F) (hF : 𝔞.IsGluedFunctions f τ ζ ρ)
    (i : ChartKind) (s R' W ε K t : ℝ) (φ : RealFourSpace → RealFourSpace) (e' : Frame) (g0 : RealFourSpace → ℝ) (n : ℕ)
    (hφs : ContDiffOn ℝ ∞ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (𝔞.chartDomain i)) (he' : e'.IsSmoothOn (ball 0 1))
    (hlin : ∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (𝔞.chartFrame i s) φ x) True) (hfb : FrameBoundedOn e' (ball 0 1) 12 K)
    (hfub : IteratedFDerivBoundedOn (g0 ∘ φ) (ball 0 1) 12 K) (hkv : e'.IsApproxParallelComplexStructureAt (g0 ∘ φ) ε 0) (hK : 1 ≤ K)
    (hf : ∀ x ∈ 𝔞.chartDomain i, 𝔞.chartPotential s i x = g0 x) (hρ : ∀ x ∈ 𝔞.chartDomain i, AssemblyData.chartWeight i x = 1)
    (hζ : ∀ x ∈ 𝔞.chartDomain i, 𝔞.chartCutoff s i x = 1) (hτ : ∀ x ∈ 𝔞.chartDomain i, 𝔞.chartLevel s i x = t)
    (hmul : MultiplicityLe φ (ball 0 1) n) (hm16 : MultiplicityLe (𝔞.chartMap i) (𝔞.chartDomain i) 16)
    (hW : -2 ≤ t → W * ((n * 16 : ℕ) : ℝ) ≤ 1) :
    HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) K R' W ε (𝔞.chartMap i (φ 0)) ∧ F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall s (ball 0 1) (𝔞.chartMap i ∘ φ) e' ∧
      MultiplicityLe (𝔞.chartMap i ∘ φ) (ball 0 1) (n * 16) := by
  have hv : ∀ x ∈ ball (0 : RealFourSpace) 1, f s (𝔞.chartMap i (φ x)) = g0 (φ x) ∧ ρ (𝔞.chartMap i (φ x)) = 1 ∧
      ζ s (𝔞.chartMap i (φ x)) = 1 ∧ τ s (𝔞.chartMap i (φ x)) = t := by
    intro x hx
    obtain ⟨h1, h2⟩ := hF.comp_chartMap_eq i (φ x) (hmaps hx)
    obtain ⟨h3, h4, h5⟩ := h2 s
    exact ⟨h3.trans (hf _ (hmaps hx)), h1.trans (hρ _ (hmaps hx)), h5.trans (hζ _ (hmaps hx)),
      h4.trans (hτ _ (hmaps hx))⟩
  have hAd := isAdaptedLocalIsometry_of_chartMap_comp 𝔞 F hS i s φ e' hφs hmaps he' (fun x hx => ⟨True, hlin x hx, fun _ => trivial⟩)
  have hM : MultiplicityLe (𝔞.chartMap i ∘ φ) (ball 0 1) (n * 16) :=
    (Fact.out : MultiplicityCalculus).multiplicityLe_comp _ _ _ _ n 16 hmaps hmul hm16
  refine ⟨⟨𝔞.chartMap i ∘ φ, e', hAd, rfl, hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩, hAd, hM⟩
  · exact iteratedFDerivBoundedOn_congr_ball (fun x hx => (hv x hx).1) hfub
  · exact iteratedFDerivBoundedOn_of_eq_const (g := ρ ∘ (𝔞.chartMap i ∘ φ)) (fun x hx => (hv x hx).2.1) (by rw [abs_one]; exact hK)
  · rw [fderiv_zero_eq_zero_of_const_on_ball (g := ζ s ∘ (𝔞.chartMap i ∘ φ)) (fun x hx => (hv x hx).2.2.1)]; simp; linarith
  · intro _
    have he : (f s ∘ (𝔞.chartMap i ∘ φ)) =ᶠ[𝓝 0] g0 ∘ φ := eventuallyEq_nhds_zero_of_eqOn_ball fun x hx => (hv x hx).1
    exact ((@Fact.out CurvatureConditionIsLocal _) ε EventuallyEq.rfl he).2 hkv
  · intro _ _; rw [covariantDeriv_zero_eq_zero_of_const_on_ball e' (g := τ s ∘ (𝔞.chartMap i ∘ φ)) (fun x hx => (hv x hx).2.2.2)]; simp
  · intro h2
    have ht : τ s (𝔞.chartMap i (φ 0)) = t := (hv 0 zero_mem_ball_one).2.2.2
    rw [ht] at h2
    refine ⟨⟨n * 16, hM, hW h2⟩, fun x hx => ?_⟩
    simp only [Function.comp, (hv x hx).2.2.2, ht, sub_self, abs_zero]; norm_num

end AssemblyChartBounds
end MonopoleEquations
