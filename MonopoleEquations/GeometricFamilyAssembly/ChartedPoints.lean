import MonopoleEquations.GeometricFamilyAssembly.LinkedWithEqualValuesEquivalence
open scoped Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluingRelationLinking
open BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨⟨a, b⟩, ⟨d, e⟩⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  have h : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = Complex.equivRealProdCLM.symm (a, b) := by
    intro a b; apply Complex.ext <;> simp
  have : realFourSpaceToComplexPair = fun x : RealFourSpace => (Complex.equivRealProdCLM.symm (x 0, x 1),
      Complex.equivRealProdCLM.symm (x 2, x 3)) := by
    funext x; simp only [realFourSpaceToComplexPair, ← h]
  rw [this]; fun_prop

theorem realMapOfComplexPairMap_complexPairToRealFourSpace (Φ : ComplexTwoSpace → ComplexTwoSpace) (w : ComplexTwoSpace) : realMapOfComplexPairMap Φ (complexPairToRealFourSpace w) = complexPairToRealFourSpace (Φ w) := by
  simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem eventually_nhds_complexPairToRealFourSpace {P : RealFourSpace → Prop} {Q : ComplexTwoSpace → Prop} (w : ComplexTwoSpace) (hQ : ∀ᶠ z in 𝓝 w, Q z)
    (h : ∀ x, Q (realFourSpaceToComplexPair x) → P x) : ∀ᶠ x in 𝓝 (complexPairToRealFourSpace w), P x := by
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace w)) (𝓝 w) := by
    have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace w); rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  exact (ht.eventually hQ).mono h

def chartKindOfPiece : GluingPiece → ChartKind
  | .middle => .centralPiece
  | .firstEnd => .firstSidePiece
  | .secondEnd => .secondSidePiece

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η)

theorem chartMap_chartKindOfPiece (i : GluingPiece) (x : RealFourSpace) : 𝔞.chartMap (chartKindOfPiece i) x = 𝔞.piecePoint i (realFourSpaceToComplexPair x) := by cases i <;> rfl
theorem chartWeight_chartKindOfPiece (i : GluingPiece) (x : RealFourSpace) : AssemblyData.chartWeight (chartKindOfPiece i) x = 1 := by cases i <;> rfl
theorem chartLevel_chartKindOfPiece (s : ℝ) (i : GluingPiece) (x : RealFourSpace) : 𝔞.chartLevel s (chartKindOfPiece i) x = 𝔞.collarGeometry.modelChartLevel s := by cases i <;> rfl
theorem chartCutoff_chartKindOfPiece (s : ℝ) (i : GluingPiece) (x : RealFourSpace) : 𝔞.chartCutoff s (chartKindOfPiece i) x = 1 := by cases i <;> rfl
theorem chartFrame_and_chartPotential_of_ne_middle (i : GluingPiece) (hi : i ≠ .middle) (s : ℝ) : 𝔞.chartFrame (chartKindOfPiece i) s = potentialFrame (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair) ∧
    𝔞.chartPotential s (chartKindOfPiece i) = potentialLogVolume (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair) := by
  cases i
  · exact absurd rfl hi
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

def IsChartedPoint (a : LabeledPiece × ComplexTwoSpace) : Prop := a.2 ∈ 𝔞.gluingData.pieceDomain a.1 ∧ (a.1.1 = .middle → a.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5))

theorem mem_chartDomain_of_isChartedPoint {a : LabeledPiece × ComplexTwoSpace} (h : IsChartedPoint 𝔞 a) : complexPairToRealFourSpace a.2 ∈ 𝔞.chartDomain (chartKindOfPiece a.1.1) := by
  rcases a with ⟨⟨i, b⟩, w⟩
  cases i
  · simp only [AssemblyData.chartDomain, chartKindOfPiece, Set.mem_preimage, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h.2 rfl
  · simp only [AssemblyData.chartDomain, chartKindOfPiece, Set.mem_preimage, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h.1
  · simp only [AssemblyData.chartDomain, chartKindOfPiece, Set.mem_preimage, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h.1

theorem isChartedPoint_of_mem_chartDomain {i : GluingPiece} (b : Bool) {x : RealFourSpace} (h : x ∈ 𝔞.chartDomain (chartKindOfPiece i)) : IsChartedPoint 𝔞 ((i, b), realFourSpaceToComplexPair x) := by
  cases i
  · have h' : realFourSpaceToComplexPair x ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5) := h
    exact ⟨h'.1, fun _ => h'⟩
  · exact ⟨h, fun h => by cases h⟩
  · exact ⟨h, fun h => by cases h⟩

theorem eventually_isChartedPoint_nhds (hU : ModelFrameRegionProperties c 𝔞.gluingData) {a : LabeledPiece × ComplexTwoSpace} (hg : IsChartedPoint 𝔞 a) : ∀ᶠ w in 𝓝 a.2, IsChartedPoint 𝔞 (a.1, w) := by
  have h1 := (𝔞.quotientModel.isEtaleEquivalence.isOpen a.1).mem_nhds hg.1
  by_cases hM : a.1.1 = .middle
  · filter_upwards [h1, hU.isOpen.mem_nhds (hg.2 hM)] with w hw1 hw2 using ⟨hw1, fun _ => hw2⟩
  · filter_upwards [h1] with w hw1 using ⟨hw1, fun h => absurd h hM⟩

section
variable [Fact SameImageCriteria] (hU : ModelFrameRegionProperties c 𝔞.gluingData)
include hU

theorem quotientMap_pieceMap_eq_piecePoint {a : LabeledPiece × ComplexTwoSpace} (hg : IsChartedPoint 𝔞 a) : 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap a.1 a.2) = 𝔞.piecePoint a.1.1 a.2 :=
  (((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU).1 a hg.1 hg.2).2.1

theorem isChartedPoint_of_relAfterSectors {a b : LabeledPiece × ComplexTwoSpace} (hg : IsChartedPoint 𝔞 a) (h : 𝔞.gluingData.RelAfterSectors a b) : IsChartedPoint 𝔞 b :=
  ⟨(𝔞.quotientModel.isEtaleEquivalence.mem_of_rel a b h).2, (((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU).1 a hg.1 hg.2).2.2.1 b h⟩

theorem pieceMap_eq_of_relAfterSectors {a b : LabeledPiece × ComplexTwoSpace} (h : 𝔞.gluingData.RelAfterSectors a b) : 𝔞.quotientModel.pieceMap a.1 a.2 = 𝔞.quotientModel.pieceMap b.1 b.2 :=
  (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel a.1 b.1 a.2 (𝔞.quotientModel.isEtaleEquivalence.mem_of_rel a b h).1 b.2 (𝔞.quotientModel.isEtaleEquivalence.mem_of_rel a b h).2).2 h

theorem linkedWithEqualValues_of_carriesFrameFunctionAt [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a)
    (Φ : ComplexTwoSpace → ComplexTwoSpace) (hΦ : Φ a.2 = b.2) (hR : ∀ᶠ w in 𝓝 a.2, 𝔞.gluingData.RelAfterSectors (a.1, w) (b.1, Φ w))
    (hC : ∀ s, ∃ sg, CarriesFrameFunctionAt (𝔞.chartFrame (chartKindOfPiece a.1.1) s) (𝔞.chartFrame (chartKindOfPiece b.1.1) s) (𝔞.chartPotential s (chartKindOfPiece a.1.1))
      (𝔞.chartPotential s (chartKindOfPiece b.1.1)) (realMapOfComplexPairMap Φ) sg (complexPairToRealFourSpace a.2)) :
    𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  have hloc : ∀ᶠ w in 𝓝 a.2, 𝔞.piecePoint b.1.1 (Φ w) = 𝔞.piecePoint a.1.1 w := by
    filter_upwards [hR, eventually_isChartedPoint_nhds 𝔞 hU ha] with w hw hg
    have hg' := isChartedPoint_of_relAfterSectors 𝔞 hU hg hw
    rw [← quotientMap_pieceMap_eq_piecePoint 𝔞 hU hg', ← pieceMap_eq_of_relAfterSectors 𝔞 hU hw, quotientMap_pieceMap_eq_piecePoint 𝔞 hU hg]
  have heq : 𝔞.chartMap (chartKindOfPiece b.1.1) ∘ realMapOfComplexPairMap Φ =ᶠ[𝓝 (complexPairToRealFourSpace a.2)] 𝔞.chartMap (chartKindOfPiece a.1.1) :=
    eventually_nhds_complexPairToRealFourSpace a.2 hloc fun x hx => by
      simp only [Function.comp_apply, chartMap_chartKindOfPiece, realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hx
  obtain ⟨hl, hf⟩ := (Fact.out : FrameCarryingLaws).link_of_carries 𝔞.complementImageClosedBall hC heq
  rw [realMapOfComplexPairMap_complexPairToRealFourSpace, hΦ] at hl hf
  refine ⟨hl, by rw [chartWeight_chartKindOfPiece, chartWeight_chartKindOfPiece], fun s => ⟨hf s, by rw [chartLevel_chartKindOfPiece, chartLevel_chartKindOfPiece],
    by rw [chartCutoff_chartKindOfPiece, chartCutoff_chartKindOfPiece]⟩⟩
end
end

end GluingRelationLinking
end MonopoleEquations
