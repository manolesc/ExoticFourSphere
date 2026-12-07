import MonopoleEquations.ControlledCharts.FoldPotentialPullback
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isInvertible_of_injective {H : RealFourSpace →L[ℝ] RealFourSpace} (h : Function.Injective H) : H.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (H : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, by
    ext v; simp [LinearEquiv.coe_ofInjectiveEndo]⟩

lemma eventually_isInvertible_of_carriesFrameFunctionAt {e e' : Frame} {f f' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {σ : ℝ} {x : RealFourSpace}
    (h : CarriesFrameFunctionAt e e' f f' φ σ x) : ∀ᶠ y in 𝓝 x, (e y).IsInvertible := by
  filter_upwards [h.2] with y hy
  apply isInvertible_of_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := hy.1.1 v
  have h0 : frameChangeDerivative e e' φ y v = 0 := by
    simp [frameChangeDerivative, hv]
  rw [h0, norm_zero] at h1
  exact norm_eq_zero.mp h1.symm

lemma carriesFrameFunctionAt_tubeChart_comp_tubeChartInv [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] {k : Parameters} {e0' e1 : Frame} {f0 f1 : RealFourSpace → ℝ} {W : ComplexTwoSpace → ComplexTwoSpace}
    {P P' : ComplexTwoSpace} (hinj : InjOn (tubeChart k .horizontalNeg) (tubeDomain k .horizontalNeg)) (hopen : IsOpen (tubeDomain k .horizontalNeg))
    (hP : P ∈ tubeDomain k .horizontalNeg) (hloc : IsSmoothLocalDiffeomorphAt (tubeChart k .horizontalNeg) P)
    (hM1 : CarriesFrameFunctionAt e1 e0' f1 f0 (realMapOfComplexPairMap (tubeChart k .horizontalNeg)) 1 (complexPairToRealFourSpace P))
    (hcarry₂ : CarriesFrameFunctionAt e1 e0' f1 f0 (realMapOfComplexPairMap (tubeChart k .horizontalNeg)) 1 (complexPairToRealFourSpace P'))
    (hWP : W P = P') (hW : CarriesFrameFunctionAt e1 e1 f1 f1 (realMapOfComplexPairMap W) (-1) (complexPairToRealFourSpace P))
    (he : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace (tubeChart k .horizontalNeg P)), (e0' y).IsInvertible) :
    CarriesFrameFunctionAt e0' e0' f0 f0 (realMapOfComplexPairMap (tubeChart k .horizontalNeg ∘ W ∘ tubeChartInv k .horizontalNeg)) (-1) (complexPairToRealFourSpace (tubeChart k .horizontalNeg P)) := by
  have hCA := (Fact.out : CarriesFrameFunctionProperties)
  obtain ⟨hev, hsm⟩ := eventually_tubeChart_tubeChartInv_and_isSmoothNear hinj hopen hP hloc
  have hx : realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P) = complexPairToRealFourSpace (tubeChart k .horizontalNeg P) := realMapOfComplexPairMap_apply _ _
  have hpt : realMapOfComplexPairMap (tubeChartInv k .horizontalNeg) (realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P)) = complexPairToRealFourSpace P := by
    rw [hx, realMapOfComplexPairMap_apply, tubeChartInv_tubeChart hinj hP]
  have hback : ∀ᶠ y in 𝓝 (realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P)),
      realMapOfComplexPairMap (tubeChart k .horizontalNeg) (realMapOfComplexPairMap (tubeChartInv k .horizontalNeg) y) = y := by
    rw [hx]
    have := (tendsto_realFourSpaceToComplexPair (tubeChart k .horizontalNeg P)).eventually hev
    filter_upwards [this] with y hy
    simp only [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace, hy.2, complexPairToRealFourSpace_realFourSpaceToComplexPair]
  have s1 := hCA.symm hM1 (ψ := realMapOfComplexPairMap (tubeChartInv k .horizontalNeg)) (by rw [hx]; exact hsm) hpt hback
    (eventually_isInvertible_of_carriesFrameFunctionAt hM1) (by rw [hx]; exact he)
  have hW' : CarriesFrameFunctionAt e1 e1 f1 f1 (realMapOfComplexPairMap W) (-1) (realMapOfComplexPairMap (tubeChartInv k .horizontalNeg) (realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P))) := by
    rw [hpt]; exact hW
  have s2 := hCA.trans s1 hW' (by rw [hpt]; exact eventually_isInvertible_of_carriesFrameFunctionAt hM1)
  have hpt2 : (realMapOfComplexPairMap W ∘ realMapOfComplexPairMap (tubeChartInv k .horizontalNeg)) (realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P)) = complexPairToRealFourSpace P' := by
    simp only [Function.comp]; rw [hpt, realMapOfComplexPairMap_apply, hWP]
  have hcarriesNeg : CarriesFrameFunctionAt e1 e0' f1 f0 (realMapOfComplexPairMap (tubeChart k .horizontalNeg)) 1
      ((realMapOfComplexPairMap W ∘ realMapOfComplexPairMap (tubeChartInv k .horizontalNeg)) (realMapOfComplexPairMap (tubeChart k .horizontalNeg) (complexPairToRealFourSpace P))) := by
    rw [hpt2]; exact hcarry₂
  have s3 := hCA.trans s2 hcarriesNeg (by rw [hpt2]; exact eventually_isInvertible_of_carriesFrameFunctionAt hcarry₂)
  have hfun : realMapOfComplexPairMap (tubeChart k .horizontalNeg) ∘ (realMapOfComplexPairMap W ∘ realMapOfComplexPairMap (tubeChartInv k .horizontalNeg)) =
      realMapOfComplexPairMap (tubeChart k .horizontalNeg ∘ W ∘ tubeChartInv k .horizontalNeg) := by
    funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  rw [hfun, hx] at s3
  have hs : (1 : ℝ) * -1 * 1 = -1 := by norm_num
  rw [hs] at s3
  exact s3

end MonopoleEquations.FoldChartGluing
