import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GeometricFamilyAssembly
open BubbleGluing

theorem realFourSpaceToComplexPair_ofComplexPair (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

theorem parameterFilter_nontrivial : smallRadiusThenLargeLength.NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : (∅ : Set Parameters) ∈ smallRadiusThenLargeLength := by rw [h]; exact Filter.mem_bot
  rw [smallRadiusThenLargeLength, Filter.mem_bind'] at h1
  have : ∀ᶠ c in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [h1] with c hc
    have hc' : ∀ᶠ T in (Filter.atTop : Filter ℝ), False := by
      simpa [Filter.mem_map] using hc
    exact hc'.exists.elim fun _ h => h
  exact this.exists.elim fun _ h => h

theorem constantChoiceFilter_nontrivial : constantChoiceFilter.NeBot := by
  have := parameterFilter_nontrivial
  refine ⟨fun h => ?_⟩
  have h1 : ∀ᶠ c in constantChoiceFilter, False := by rw [h]; exact Filter.eventually_bot
  rw [eventually_constantChoiceFilter_iff] at h1
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  obtain ⟨_, h1⟩ := h1.exists
  exact h1

def admissibilityConstant [Fact QuantitativeControlForAllTimes] : ℝ := Classical.choose (Fact.out : QuantitativeControlForAllTimes)

def volumeLowerBound [Fact VolumeLowerBoundOfMultiplicity] (C m : ℝ) : ℝ := Classical.choose ((Fact.out : VolumeLowerBoundOfMultiplicity) C m)

theorem totalVolumeGe_of_le {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} (F : LocalFrameSystem X ι)
    (Ω : Set X) (s v v' : ℝ) (h : F.TotalVolumeGe Ω s v) (hv : v' ≤ v) : F.TotalVolumeGe Ω s v' := by
  obtain ⟨W, D, ψ, e, h1, h2, h3, h4, h5⟩ := h
  exact ⟨W, D, ψ, e, h1, h2, h3, h4, (ENNReal.ofReal_le_ofReal hv).trans h5⟩

theorem chartPoint_middle_eq_iff [Fact SameImageCriteria] {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η) (hUM : ModelFrameRegionProperties c 𝔞.gluingData)
    {u u' : ComplexTwoSpace} (hu : u ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) (hu' : u' ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) :
    𝔞.piecePoint .middle u = 𝔞.piecePoint .middle u' ↔ ∃ b, 𝔞.gluingData.RelAfterSectors ((.middle, true), u) ((.middle, b), u') := by
  have hP := ((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hUM).1
  have hm : ∀ (b : Bool) {w : ComplexTwoSpace}, w ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5) → w ∈ 𝔞.gluingData.pieceDomain (.middle, b) := fun b w hw => hw.1
  have hP' : ∀ (b : Bool) {w : ComplexTwoSpace}, w ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5) →
      𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, b) w) ≠ 𝔞.quotientModel.pieceMap (.middle, b) w ∧ 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, b) w) = 𝔞.piecePoint .middle w :=
    fun b w hw => let h := hP ((.middle, b), w) (hm b hw) (fun _ => hw); ⟨h.1, h.2.1⟩
  constructor
  · intro h
    have h' : 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, true) u) = 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, true) u') := h
    rcases (𝔞.quotientFilling.quotientMap_eq_iff _ _ (hP' true hu).1 (hP' true hu').1).1 h' with h2 | h2
    · exact ⟨true, (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, true) u (hm true hu) u' (hm true hu')).1 h2.symm⟩
    · have t1 : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, true) u) = 𝔞.quotientModel.pieceMap (.middle, false) u := 𝔞.quotientModel.involution_pieceMap (.middle, true) u (hm true hu)
      have t2 : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, false) u) = 𝔞.quotientModel.pieceMap (.middle, true) u := 𝔞.quotientModel.involution_pieceMap (.middle, false) u (hm false hu)
      have t3 : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, true) u') = 𝔞.quotientModel.pieceMap (.middle, false) u' :=
        𝔞.quotientModel.involution_pieceMap (.middle, true) u' (hm true hu')
      refine ⟨false, (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, false) u (hm true hu) u' (hm false hu')).1 ?_⟩
      rw [t1] at h2
      rw [← t2, ← h2, t3]
  · rintro ⟨b, hb⟩
    have h2 := (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, b) u (hm true hu) u' (hm b hu')).2 hb
    have h3 := (hP' b hu').2
    show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, true) u) = 𝔞.piecePoint .middle u'
    rw [h2, h3]

end GeometricFamilyAssembly
end MonopoleEquations
