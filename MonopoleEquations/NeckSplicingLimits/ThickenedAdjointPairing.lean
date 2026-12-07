import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedAdjointPairing

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
lemma isContinuous_sub {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x - g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩
lemma isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩
lemma isContinuous_sum {ι : Type} (s : Finset ι) {f : ι → 𝒜.LocalFamily ℝ} (hf : ∀ i ∈ s, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous fun a x => ∑ i ∈ s, f i a x :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (hf i hi).1 a b x hx,
    fun a => continuousOn_finsetSum s fun i hi => (hf i hi).2 a⟩
end

lemma fst_sum {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (s : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := map_sum (orthogonalSumFst W W') f s
lemma snd_sum {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (s : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := map_sum (orthogonalSumSnd W W') f s

lemma hasSmoothSectionCalculus [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
lemma integralPropertiesHold [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
lemma isContinuous_inner_of_isSmoothSection [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u)
    (hv : κ.IsSmoothSection v) : 𝒜.IsContinuous fun a x => ⟪u a x, v a x⟫ :=
  ((hasSmoothSectionCalculus G κ κ).isSmooth_inner hκ hu hv).1
lemma isSmoothSection_fst_of_orthogonalSum [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {u : 𝒜.LocalFamily (OrthogonalSum W W')}
    (hu : (κ.orthogonalSum κ').IsSmoothSection u) : κ.IsSmoothSection fun a x => (u a x).fst :=
  (hasSmoothSectionCalculus G (κ.orthogonalSum κ') κ).isSmoothSection_map (hasSmoothSectionCalculus G κ κ').hom_orthogonalSumFst hu
lemma isSmoothSection_snd [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {u : 𝒜.LocalFamily (OrthogonalSum W W')}
    (hu : (κ.orthogonalSum κ').IsSmoothSection u) : κ'.IsSmoothSection fun a x => (u a x).snd :=
  (hasSmoothSectionCalculus G (κ.orthogonalSum κ') κ').isSmoothSection_map (hasSmoothSectionCalculus G κ κ').hom_orthogonalSumSnd hu
lemma isOrthogonalCocycle_orthogonalSum [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (h : κ.IsOrthogonalCocycle) (h' : κ'.IsOrthogonalCocycle) :
    (κ.orthogonalSum κ').IsOrthogonalCocycle := (hasSmoothSectionCalculus G κ κ').orthogonalSum_isOrthogonalCocycle h h'
end

end ThickenedAdjointPairing
end MonopoleEquations
